import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25317 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 55674452) (lf 3589) (lf 3589)) (node (lf 45438605) (lf 17475986551838) (lf 45438605) (lf 45438605)) (node (lf 54893197) (lf 6909074462504968) (lf 54893197) (lf 54893197)) (lf 17624595026128)) (node (node (lf 27015844485) (lf 39875608) (lf 27015844485) (lf 27015844485)) (node (lf 15719492117) (lf 13217518616622) (lf 15719492117) (lf 15719492117)) (node (lf 60951) (lf 17617730436132) (lf 60951) (lf 60951)) (lf 66448093)) (node (node (lf 27955370120) (lf 50419776) (lf 27955370120) (lf 27955370120)) (node (lf 16794286645) (lf 15972885909516) (lf 16794286645) (lf 16794286645)) (node (lf 130783) (lf 8598068753628220) (lf 130783) (lf 130783)) (lf 197927)) (node (node (lf 25440785) (lf 34141699136) (lf 25440785) (lf 25440785)) (node (lf 100933) (lf 15349722937394) (lf 100933) (lf 100933)) (lf 32273452232) (lf 220075))) (node (node (node (lf 83595) (lf 45172282) (lf 83595) (lf 83595)) (node (lf 8468059687) (lf 24174422056) (lf 8468059687) (lf 8468059687)) (node (lf 10892384841) (lf 12941289080846) (lf 10892384841) (lf 10892384841)) (lf 34021435093)) (node (node (lf 53302923) (lf 23125356568) (lf 53302923) (lf 53302923)) (node (lf 25414683285) (lf 28479367226) (lf 25414683285) (lf 25414683285)) (node (lf 25473621) (lf 17616120341542) (lf 25473621) (lf 25473621)) (lf 34291441343)) (node (node (lf 28635900563) (lf 27694505006) (lf 28635900563) (lf 28635900563)) (node (lf 17062723131) (lf 15346762271764) (lf 17062723131) (lf 17062723131)) (node (lf 124647) (lf 17623375990852) (lf 124647) (lf 124647)) (lf 202035)) (node (node (lf 10280715587439138) (lf 28508203086) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 52792967) (lf 34409063996) (lf 52792967) (lf 52792967)) (lf 61708973) (lf 214393))) (node (node (node (lf 39129733) (lf 25807585296) (lf 39129733) (lf 39129733)) (node (lf 31989781670) (lf 12530343767086) (lf 31989781670) (lf 31989781670)) (node (lf 32401365705) (lf 8174064210298900) (lf 32401365705) (lf 32401365705)) (lf 33353271)) (node (node (lf 7189451020506244) (lf 24200636446) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 50163367) (lf 62976096) (lf 50163367) (lf 50163367)) (node (lf 42523) (lf 17617463572522) (lf 42523) (lf 42523)) (lf 197891)) (node (node (lf 41758343) (lf 47247412) (lf 41758343) (lf 41758343)) (node (lf 17062190623) (lf 34418280484) (lf 17062190623) (lf 17062190623)) (lf 64344805) (lf 209815)) (node (node (lf 31052357287) (lf 66183292) (lf 31052357287) (lf 31052357287)) (node (lf 31325523593) (lf 16386432490600) (lf 31325523593) (lf 31325523593)) (lf 17074789935) (lf 215423))) (node (node (node (lf 43848327) (lf 19352539152) (lf 43848327) (lf 43848327)) (node (lf 5516420680164066322) (lf 34136456250) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6128983214411523140) (lf 6626366291203108) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66976507)) (node (node (lf 4464137) (lf 47737896) (lf 4464137) (lf 4464137)) (node (lf 50423960) (lf 16385201724424) (lf 50423960) (lf 50423960)) (node (lf 8811378329097370) (lf 34411153456) (lf 8811378329097370) (lf 8811378329097370)) (lf 198933)) (node (node (lf 21247108234) (lf 53516346) (lf 21247108234) (lf 21247108234)) (node (lf 8950050333482142) (lf 16385210637354) (lf 8950050333482142) (lf 8950050333482142)) (lf 61198023) (lf 221519)) (node (node (lf 14105727497) (lf 11978410581022) (lf 14105727497) (lf 14105727497)) (node (lf 20748875) (lf 6625950216243208) (lf 20748875) (lf 20748875)) (lf 34288279215) (lf 51207214)))) (node (node (node (node (lf 9739) (lf 123043) (lf 9739) (lf 9739)) (node (lf 12942525941900) (lf 16520096290846) (lf 12942525941900) (lf 12942525941900)) (node (lf 106063) (lf 7331424369671176) (lf 106063) (lf 106063)) (lf 65923827)) (node (node (lf 13763258682500) (lf 27688737816) (lf 13763258682500) (lf 13763258682500)) (node (lf 47539877) (lf 12531129150516) (lf 47539877) (lf 47539877)) (node (lf 126681) (lf 11704603792422) (lf 126681) (lf 126681)) (lf 9024618900863164)) (node (node (lf 27955370120) (lf 55662676) (lf 27955370120) (lf 27955370120)) (node (lf 34007775925) (lf 29973563406) (lf 34007775925) (lf 34007775925)) (node (lf 54885) (lf 17618542037052) (lf 54885) (lf 54885)) (lf 216361)) (node (node (lf 18979) (lf 52478024) (lf 18979) (lf 18979)) (node (lf 28642218693) (lf 16385212734514) (lf 28642218693) (lf 28642218693)) (lf 32298539) (lf 207209))) (node (node (node (lf 6836920372497540) (lf 34136475262) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14910510607) (lf 17479207775272) (lf 14910510607) (lf 14910510607)) (node (lf 10892382737) (lf 25517645838) (lf 10892382737) (lf 10892382737)) (lf 34021427893)) (node (node (lf 9434636550935556) (lf 12527361092632) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 93751) (lf 7473268886903872) (lf 93751) (lf 93751)) (node (lf 31769177) (lf 17617462523942) (lf 31769177) (lf 31769177)) (lf 9024756338244798)) (node (node (lf 28635900549) (lf 45674542) (lf 28635900549) (lf 28635900549)) (node (lf 8740691487) (lf 15350788818964) (lf 8740691487) (lf 8740691487)) (lf 120515) (lf 214327)) (node (node (lf 24338844293) (lf 33876932686) (lf 24338844293) (lf 24338844293)) (node (lf 8106588688450694) (lf 15350799829054) (lf 8106588688450694) (lf 8106588688450694)) (lf 66445997) (lf 221561))) (node (node (node (lf 43326085) (lf 28491950096) (lf 43326085) (lf 43326085)) (node (lf 6589010449) (lf 12531149073460) (lf 6589010449) (lf 6589010449)) (node (lf 16520780028104) (lf 34398560276) (lf 16520780028104) (lf 16520780028104)) (lf 66973367)) (node (node (lf 6316368399) (lf 26885001246) (lf 6316368399) (lf 6316368399)) (node (lf 64843431) (lf 15346490689544) (lf 64843431) (lf 64843431)) (node (lf 113363) (lf 16379155080240) (lf 113363) (lf 113363)) (lf 205711)) (node (node (lf 6564361) (lf 25817546806) (lf 6564361) (lf 6564361)) (node (lf 34276212407) (lf 15349719791654) (lf 34276212407) (lf 34276212407)) (lf 117445) (lf 219457)) (node (node (lf 15828877395078) (lf 34157427836) (lf 15828877395078) (lf 15828877395078)) (node (lf 29178038921) (lf 34423809652) (lf 29178038921) (lf 29178038921)) (lf 12886153763527726) (lf 42803216))) (node (node (node (lf 13628775927943) (lf 19352548368) (lf 13628775927943) (lf 13628775927943)) (node (lf 8527149196461202) (lf 26888695880) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32939281045) (lf 15964957597732) (lf 32939281045) (lf 32939281045)) (lf 66975467)) (node (node (lf 10884489743) (lf 53516328) (lf 10884489743) (lf 10884489743)) (node (lf 8202769947) (lf 15344344246284) (lf 8202769947) (lf 8202769947)) (node (lf 24422989) (lf 34423760944) (lf 24422989) (lf 24422989)) (lf 214297)) (node (node (lf 29838095510) (lf 122938) (lf 29838095510) (lf 29838095510)) (node (lf 17071677) (lf 29979867184) (lf 17071677) (lf 17071677)) (lf 64868007) (lf 218453)) (node (node (lf 10492234943714850) (lf 8948808938970142) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 54367883) (lf 11425699351560) (lf 54367883) (lf 54367883)) (lf 8953355324464302) (lf 51211318)))) (node (node (node (node (lf 75397) (lf 66143868) (lf 75397) (lf 75397)) (node (lf 6589011471) (lf 32253734942) (lf 6589011471) (lf 6589011471)) (node (lf 6020121941324106766) (lf 8388192490790920) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 8813030826419378)) (node (node (lf 11278859) (lf 39907352) (lf 11278859) (lf 11278859)) (node (lf 32930883237) (lf 17341499883572) (lf 32930883237) (lf 32930883237)) (node (lf 108183) (lf 17615046595622) (lf 108183) (lf 108183)) (lf 13449173914926142)) (node (node (lf 47001235) (lf 66148476) (lf 47001235) (lf 47001235)) (node (lf 33873296052) (lf 29979867150) (lf 33873296052) (lf 33873296052)) (node (lf 58983) (lf 8389848737566780) (lf 58983) (lf 58983)) (lf 207147)) (node (node (lf 84643) (lf 34143796296) (lf 84643) (lf 84643)) (node (lf 8036632798268098) (lf 13081955302460) (lf 8036632798268098) (lf 8036632798268098)) (lf 120523) (lf 207215))) (node (node (node (lf 18092549) (lf 10464703033360) (lf 18092549) (lf 18092549)) (node (lf 14914706959) (lf 32262619176) (lf 14914706959) (lf 14914706959)) (node (lf 13040392721) (lf 15968178829326) (lf 13040392721) (lf 13040392721)) (lf 17350255036596)) (node (node (lf 18427024513540) (lf 13214572118040) (lf 18427024513540) (lf 18427024513540)) (node (lf 10911423350197270) (lf 14183080959048) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 31765017) (lf 12254897004586) (lf 31765017) (lf 31765017)) (lf 34560932545)) (node (node (lf 8139287) (lf 47215668) (lf 8139287) (lf 8139287)) (node (lf 8471211551) (lf 29973569572) (lf 8471211551) (lf 8471211551)) (lf 8530729332999330) (lf 212283)) (node (node (lf 15691169481860) (lf 55636052) (lf 15691169481860) (lf 15691169481860)) (node (lf 10890807817) (lf 16797532743742) (lf 10890807817) (lf 10890807817)) (lf 60136109) (lf 212349))) (node (node (node (lf 51726981) (lf 33860679696) (lf 51726981) (lf 51726981)) (node (lf 20899323730984) (lf 14592733390900) (lf 20899323730984) (lf 20899323730984)) (node (lf 43603) (lf 8175713477752852) (lf 43603) (lf 43603)) (lf 25854794590312)) (node (node (lf 4866635141830415366) (lf 41467934) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 48065177) (lf 15348369744904) (lf 48065177) (lf 48065177)) (node (lf 114379) (lf 14318905096240) (lf 114379) (lf 114379)) (lf 206089)) (node (node (lf 40184457) (lf 28501911606) (lf 40184457) (lf 40184457)) (node (lf 25683648159) (lf 34403296806) (lf 25683648159) (lf 25683648159)) (lf 60132005) (lf 206149)) (node (node (lf 5513169417) (lf 32253693982) (lf 5513169417) (lf 5513169417)) (node (lf 31329718921) (lf 7327988395808776) (lf 31329718921) (lf 31329718921)) (lf 34288819943) (lf 23128256536))) (node (node (node (lf 4757210232804084740) (lf 16520361057296) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8201201189) (lf 34136456312) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 8597240898675748) (lf 8599858840176788) (lf 8599858840176788)) (lf 13378667733366844)) (node (node (lf 12853773) (lf 122920) (lf 12853773) (lf 12853773)) (node (lf 5658706694147429402) (lf 18812264460) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 66435797) (lf 8175854943239218) (lf 66435797) (lf 66435797)) (lf 220447)) (node (node (lf 15281266963606) (lf 26893914176) (lf 15281266963606) (lf 15281266963606)) (node (lf 50691773) (lf 28371355696) (lf 50691773) (lf 50691773)) (lf 16267907625) (lf 212315)) (node (node (lf 16103756617378) (lf 8878852511131678) (lf 16103756617378) (lf 16103756617378)) (node (lf 10354461197) (lf 7330049980126216) (lf 10354461197) (lf 10354461197)) (lf 67494639) (lf 51216448)))) (node (node (node (node (lf 75399) (lf 24201947176) (lf 75399) (lf 75399)) (node (lf 14911036967) (lf 12530312829992) (lf 14911036967) (lf 14911036967)) (node (lf 16385086430922) (lf 18803072012) (lf 16385086430922) (lf 16385086430922)) (lf 16271059509)) (node (node (lf 40704651) (lf 23125324824) (lf 40704651) (lf 40704651)) (node (lf 64322229) (lf 7472305472045110) (lf 64322229) (lf 64322229)) (node (lf 126663) (lf 15965226033190) (lf 126663) (lf 126663)) (lf 34560931519)) (node (node (lf 9714463336047620) (lf 45642798) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 97855) (lf 31197024270) (lf 97855) (lf 97855)) (node (lf 124645) (lf 17624984512572) (lf 124645) (lf 124645)) (lf 201009)) (node (node (lf 84517) (lf 63019084) (lf 84517) (lf 84517)) (node (lf 101959) (lf 15352409923644) (lf 101959) (lf 101959)) (lf 66446059) (lf 207221))) (node (node (node (lf 9710085) (lf 23391656976) (lf 9710085) (lf 9710085)) (node (lf 32128196267) (lf 32266296360) (lf 32128196267) (lf 32128196267)) (node (lf 28105874065) (lf 34409577486) (lf 28105874065) (lf 28105874065)) (lf 17350251358388)) (node (node (lf 27552717445) (lf 17486999256088) (lf 27552717445) (lf 27552717445)) (node (lf 50163379) (lf 16520376785996) (lf 50163379) (lf 50163379)) (node (lf 47691) (lf 6697285597029418) (lf 47691) (lf 47691)) (lf 17695063007424)) (node (node (lf 41759383) (lf 27696077876) (lf 41759383) (lf 41759383)) (node (lf 17062196767) (lf 15972892200996) (lf 17062196767) (lf 17062196767)) (lf 30722629) (lf 198973)) (node (node (lf 7394316839) (lf 61536) (lf 7394316839) (lf 7394316839)) (node (lf 5911824443228325896) (lf 34418296900) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 16524141238444) (lf 221565))) (node (node (node (lf 10228231) (lf 16513918581776) (lf 10228231) (lf 10228231)) (node (lf 91699) (lf 17478951435316) (lf 91699) (lf 91699)) (node (lf 108179) (lf 17624974026772) (lf 108179) (lf 108179)) (lf 128635)) (node (node (lf 2285640201) (lf 34132786206) (lf 2285640201) (lf 2285640201)) (node (lf 50425012) (lf 14527762571272) (lf 50425012) (lf 50425012)) (node (lf 108187) (lf 34409052208) (lf 108187) (lf 108187)) (lf 204045)) (node (node (lf 79387) (lf 33870641206) (lf 79387) (lf 79387)) (node (lf 13219822918814) (lf 15349989276714) (lf 13219822918814) (lf 13219822918814)) (lf 29150791) (lf 212301)) (node (node (lf 14103629321) (lf 14591655979038) (lf 14103629321) (lf 14103629321)) (node (lf 8177644761352328) (lf 34395397128) (lf 8177644761352328) (lf 8177644761352328)) (lf 32409231023) (lf 99880))) (node (node (node (lf 20573393543) (lf 45166616) (lf 20573393543) (lf 20573393543)) (node (lf 15717393957) (lf 13217510224942) (lf 15717393957) (lf 15717393957)) (node (lf 61017) (lf 8175715625236516) (lf 61017) (lf 61017)) (lf 66451133)) (node (node (lf 10884489737) (lf 45701166) (lf 10884489737) (lf 10884489737)) (node (lf 96829) (lf 14525347691532) (lf 96829) (lf 96829)) (node (lf 48719) (lf 17624981891122) (lf 48719) (lf 48719)) (lf 202021)) (node (node (lf 17055249) (lf 50380864) (lf 17055249) (lf 17055249)) (node (lf 35395) (lf 32002333744) (lf 35395) (lf 35395)) (lf 16524007557320) (lf 213345)) (node (node (lf 23264578189) (lf 16517143489566) (lf 23264578189) (lf 23264578189)) (node (lf 53843653) (lf 15961199501320) (lf 53843653) (lf 53843653)) (lf 67494633) (lf 53577292))))) (node (node (node (node (node (lf 5637) (lf 83552) (lf 5637) (lf 5637)) (node (lf 49633957) (lf 16518485671966) (lf 49633957) (lf 49633957)) (node (lf 58038981) (lf 7331286930716680) (lf 58038981) (lf 58038981)) (lf 124531)) (node (node (lf 27017941637) (lf 25809682456) (lf 27017941637) (lf 27017941637)) (node (lf 15717386773) (lf 8950048037044270) (lf 15717386773) (lf 15717386773)) (node (lf 6165082517612825622) (lf 17620146364452) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66448061)) (node (node (lf 27955370120) (lf 52516936) (lf 27955370120) (lf 27955370120)) (node (lf 21723960603700) (lf 16385202773004) (lf 21723960603700) (lf 21723960603700)) (node (lf 114335) (lf 17617736727612) (lf 114335) (lf 114335)) (lf 200999)) (node (node (lf 25461273) (lf 27432884296) (lf 25461273) (lf 25461273)) (node (lf 11428729413) (lf 13080613125170) (lf 11428729413) (lf 11428729413)) (lf 32273451208) (lf 221537))) (node (node (node (lf 99979) (lf 51206202) (lf 99979) (lf 99979)) (node (lf 6319525391) (lf 24184383528) (lf 6319525391) (lf 6319525391)) (node (lf 13040393805) (lf 13078996995086) (lf 13040393805) (lf 13040393805)) (lf 34021435061)) (node (node (lf 13904191756427) (lf 11977605274648) (lf 13904191756427) (lf 13904191756427)) (node (lf 32932981397) (lf 17488603052090) (lf 32932981397) (lf 32932981397)) (node (lf 31765077) (lf 6697972254930982) (lf 31765077) (lf 31765077)) (lf 34290392767)) (node (node (lf 24333593221) (lf 28499814446) (lf 24333593221) (lf 24333593221)) (node (lf 8740695599) (lf 15347299144724) (lf 8740695599) (lf 8740695599)) (node (lf 118467) (lf 17624989755472) (lf 118467) (lf 118467)) (lf 214325)) (node (node (lf 10280713976038404) (lf 54050894) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 60661447) (lf 34415147068) (lf 60661447) (lf 60661447)) (lf 66446053) (lf 215971))) (node (node (node (lf 43324037) (lf 26881331216) (lf 43324037) (lf 43324037)) (node (lf 31993716394) (lf 23399003182) (lf 31993716394) (lf 31993716394)) (node (lf 28105347729) (lf 8596276678510612) (lf 28105347729) (lf 28105347729)) (lf 66973427)) (node (node (lf 14041896524426) (lf 24469072926) (lf 14041896524426) (lf 14041896524426)) (node (lf 50163351) (lf 15343269451784) (lf 50163351) (lf 50163351)) (node (lf 63051) (lf 17617732009002) (lf 63051) (lf 63051)) (lf 199555)) (node (node (lf 48053911) (lf 33870116916) (lf 48053911) (lf 48053911)) (node (lf 5730834862954798110) (lf 15347303863334) (lf 5730834862954798110) (lf 5730834862954798110)) (lf 61196997) (lf 211265)) (node (node (lf 31050256007) (lf 66707582) (lf 31050256007) (lf 31050256007)) (node (lf 31327621829) (lf 16798749354088) (lf 31327621829) (lf 31327621829)) (lf 12886153764588590) (lf 217471))) (node (node (node (lf 52236935) (lf 32250023952) (lf 52236935) (lf 52236935)) (node (lf 5516420955041973266) (lf 14595417745480) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6128983214411523092) (lf 17615046071332) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 66451187)) (node (node (lf 6581132809) (lf 29736) (lf 6581132809) (lf 6581132809)) (node (lf 8471737907) (lf 16797518587912) (lf 8471737907) (lf 8471737907)) (node (lf 25475669) (lf 34414305328) (lf 25475669) (lf 25475669)) (lf 202005)) (node (node (lf 81439) (lf 54041658) (lf 81439) (lf 81439)) (node (lf 17480430476446) (lf 16797527500842) (lf 17480430476446) (lf 17480430476446)) (lf 61197991) (lf 211285)) (node (node (lf 10421727417093128) (lf 6767377853209630) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 54368971) (lf 7329637663262728) (lf 54368971) (lf 54368971)) (lf 8953355324476622) (lf 47269428)))) (node (node (node (node (lf 4650039322884967428) (lf 123075) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 89647) (lf 16520364727326) (lf 89647) (lf 89647)) (node (lf 14919441935) (lf 17617723096072) (lf 14919441935) (lf 14919441935)) (lf 64349875)) (node (node (lf 13764332424324) (lf 28494047256) (lf 13764332424324) (lf 13764332424324)) (node (lf 47539861) (lf 8949361647578164) (lf 47539861) (lf 47539861)) (node (lf 111255) (lf 6274522836128806) (lf 111255) (lf 111255)) (lf 130687)) (node (node (lf 75283) (lf 88160) (lf 75283) (lf 75283)) (node (lf 34007775917) (lf 29974088718) (lf 34007775917) (lf 34007775917)) (node (lf 58981) (lf 8177093236006972) (lf 58981) (lf 58981)) (lf 197931)) (node (node (lf 20003) (lf 63017032) (lf 20003) (lf 20003)) (node (lf 30791799493) (lf 16797529598002) (lf 30791799493) (lf 30791799493)) (lf 28087851) (lf 209257))) (node (node (node (lf 68101) (lf 12531146714164) (lf 68101) (lf 68101)) (node (lf 8468057615) (lf 25786610728) (lf 8468057615) (lf 8468057615)) (node (lf 13040393745) (lf 27938283534) (lf 13040393745) (lf 13040393745)) (lf 34021419701)) (node (node (lf 9434636550935556) (lf 6767926803721240) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8470160935) (lf 16520373640256) (lf 8470160935) (lf 8470160935)) (node (lf 25473561) (lf 8175853332626470) (lf 25473561) (lf 25473561)) (lf 9024755801373886)) (node (node (lf 12389946041476) (lf 33868544046) (lf 12389946041476) (lf 12389946041476)) (node (lf 17062723119) (lf 15972888006676) (lf 17062723119) (lf 17062723119)) (lf 120483) (lf 219447)) (node (node (lf 30783396517) (lf 34145369166) (lf 30783396517) (lf 30783396517)) (node (lf 102985) (lf 15352410447934) (lf 102985) (lf 102985)) (lf 63281837) (lf 199555))) (node (node (node (lf 51714693) (lf 37797904) (lf 51714693) (lf 51714693)) (node (lf 8737021457) (lf 24204309556) (lf 8737021457) (lf 8737021457)) (node (lf 14390073069712) (lf 6626913899537428) (lf 14390073069712) (lf 14390073069712)) (lf 64868023)) (node (node (lf 10615529999) (lf 27421874206) (lf 10615529999) (lf 10615529999)) (node (lf 25683650215) (lf 15346759126024) (lf 25683650215) (lf 25683650215)) (node (lf 113355) (lf 34406425648) (lf 113355) (lf 113355)) (lf 207763)) (node (node (lf 9857674860046344) (lf 26891292726) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25954180767) (lf 15349988228134) (lf 25954180767) (lf 25954180767)) (lf 117413) (lf 220481)) (node (node (lf 15829951136902) (lf 21221625886) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325522569) (lf 34423815796) (lf 31325522569) (lf 31325522569)) (lf 34288819947) (lf 51191824))) (node (node (node (lf 70153) (lf 16518482001936) (lf 70153) (lf 70153)) (node (lf 16654319568018) (lf 27425566796) (lf 16654319568018) (lf 16654319568018)) (node (lf 8600134121530564) (lf 34402754596) (lf 8600134121530564) (lf 8600134121530564)) (lf 129661)) (node (node (lf 4463113) (lf 54041640) (lf 4463113) (lf 4463113)) (node (lf 16524801579) (lf 15346491738124) (lf 16524801579) (lf 16524801579)) (node (lf 32815701) (lf 6697973865543730) (lf 32815701) (lf 32815701)) (lf 215327)) (node (node (lf 15281266963606) (lf 61498) (lf 15281266963606) (lf 15281266963606)) (node (lf 17071665) (lf 25523158064) (lf 17071665) (lf 17071665)) (lf 60657319) (lf 214359)) (node (node (lf 10492233332311050) (lf 7471477617092638) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8247326714725514) (lf 7329775102217224) (lf 8247326714725514) (lf 8247326714725514)) (lf 8953355323415726) (lf 83514)))) (node (node (node (node (lf 83589) (lf 66160252) (lf 83589) (lf 83589)) (node (lf 14911036971) (lf 17349561874462) (lf 14911036971) (lf 14911036971)) (node (lf 6020685853485732878) (lf 8599298724896776) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 125557)) (node (node (lf 11279883) (lf 33862776856) (lf 11279883) (lf 11279883)) (node (lf 32930883221) (lf 13218583966774) (lf 32930883221) (lf 32930883221)) (node (lf 114375) (lf 12254360133670) (lf 114375) (lf 114375)) (lf 13449173378055230)) (node (node (lf 47003283) (lf 66672766) (lf 47003283) (lf 47003283)) (node (lf 33873296044) (lf 29980392462) (lf 33873296044) (lf 33873296044)) (node (lf 58987) (lf 17623373893692) (lf 58987) (lf 58987)) (lf 208171)) (node (node (lf 85667) (lf 27702369356) (lf 85667) (lf 85667)) (node (lf 8036082504795268) (lf 15349993995324) (lf 8036082504795268) (lf 8036082504795268)) (lf 120491) (lf 209263))) (node (node (node (lf 5511685) (lf 21244165136) (lf 5511685) (lf 5511685)) (node (lf 5444222897855679502) (lf 17480549957672) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 13040390673) (lf 16380497262606) (lf 13040390673) (lf 13040390673)) (lf 17350255028404)) (node (node (lf 23257750155) (lf 14588955371544) (lf 23257750155) (lf 23257750155)) (node (lf 10915272581735462) (lf 16520375737416) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 56994505) (lf 12942094393386) (lf 56994505) (lf 56994505)) (lf 34560926401)) (node (node (lf 14430743) (lf 25817022516) (lf 14430743) (lf 14430743)) (node (lf 17062196791) (lf 15348377084964) (lf 17062196791) (lf 17062196791)) (lf 117349) (lf 215355)) (node (node (lf 15692243223684) (lf 33878505556) (lf 15692243223684) (lf 15692243223684)) (node (lf 14112033289) (lf 34415148094) (lf 14112033289) (lf 14112033289)) (lf 66427565) (lf 213919))) (node (node (node (lf 6907426824589445) (lf 34129116176) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 20897309675536) (lf 24204329012) (lf 20897309675536) (lf 20897309675536)) (node (lf 109267) (lf 8597925945964564) (lf 109267) (lf 109267)) (lf 25854794590296)) (node (node (lf 4866635143709728266) (lf 62995486) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 50687641) (lf 15349711927304) (lf 50687641) (lf 50687641)) (node (lf 128735) (lf 15968178829360) (lf 128735) (lf 128735)) (lf 198925)) (node (node (lf 56963733) (lf 47759414) (lf 56963733) (lf 56963733)) (node (lf 34275684015) (lf 34418281510) (lf 34275684015) (lf 34275684015)) (lf 118375) (lf 209221)) (node (node (lf 14103629349) (lf 17475986542622) (lf 14103629349) (lf 14103629349)) (node (lf 8177645701663940) (lf 18266201096) (lf 8177645701663940) (lf 8177645701663940)) (lf 32409243311) (lf 42810398))) (node (node (node (lf 4758337232222555140) (lf 32250052624) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8201201173) (lf 6767792317556782) (lf 8201201173) (lf 8201201173)) (node (lf 8600133718083732) (lf 17616119817252) (lf 8600133718083732) (lf 8600133718083732)) (lf 26130210404412)) (node (node (lf 10884489741) (lf 61480) (lf 10884489741) (lf 10884489741)) (node (lf 5660817894048293914) (lf 29967278092) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 66435789) (lf 8386961177345074) (lf 66435789) (lf 66435789)) (lf 198945)) (node (node (lf 8139281) (lf 27430787136) (lf 8139281) (lf 8139281)) (node (lf 67470015) (lf 29981968432) (lf 67470015) (lf 67470015)) (lf 12673603213496360) (lf 218459)) (node (node (lf 8245123388097674) (lf 12528166399006) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 10891856397) (lf 12937530990600) (lf 10891856397) (lf 10891856397)) (lf 63299281) (lf 52512328)))) (node (node (node (node (lf 83591) (lf 25812566056) (lf 83591) (lf 83591)) (node (lf 8468585999) (lf 23369112616) (lf 8468585999) (lf 8468585999)) (node (lf 16385086430918) (lf 14312462621708) (lf 16385086430918) (lf 16385086430918)) (lf 16807930421)) (node (node (lf 44898955) (lf 13767020679192) (lf 44898955) (lf 44898955)) (node (lf 47532693) (lf 8950049110786102) (lf 47532693) (lf 47532693)) (node (lf 102039) (lf 16789862899750) (lf 102039) (lf 102039)) (lf 34560929471)) (node (node (lf 9716666117399556) (lf 25815449646) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8740697655) (lf 32002333710) (lf 8740697655) (lf 8740697655)) (node (lf 117443) (lf 17623374417982) (lf 117443) (lf 117443)) (lf 203057)) (node (node (lf 13569905189) (lf 53538892) (lf 13569905189) (lf 13569905189)) (node (lf 20746823) (lf 15972898492476) (lf 20746823) (lf 20746823)) (lf 63297197) (lf 203659))) (node (node (node (lf 18098693) (lf 24196966416) (lf 18098693) (lf 18098693)) (node (lf 32128196263) (lf 33855422504) (lf 32128196263) (lf 32128196263)) (node (lf 32401366729) (lf 34414305294) (lf 32401366729) (lf 32401366729)) (lf 126583)) (node (node (lf 27560059533) (lf 41439262) (lf 27560059533) (lf 27560059533)) (node (lf 48064167) (lf 32265781324) (lf 48064167) (lf 48064167)) (node (lf 63069) (lf 17616121390122) (lf 63069) (lf 63069)) (lf 34560669888)) (node (node (lf 40185479) (lf 28501387316) (lf 40185479) (lf 40185479)) (node (lf 8470158879) (lf 16385209064484) (lf 8470158879) (lf 8470158879)) (lf 30722597) (lf 203069)) (node (node (lf 5298136284355380230) (lf 66123872) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5912387943877872648) (lf 15972903735376) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 17348774959276) (lf 210303))) (node (node (node (lf 10231303) (lf 23123218448) (lf 10231303) (lf 10231303)) (node (lf 7933291059) (lf 24472776758) (lf 7933291059) (lf 7933291059)) (node (lf 109141) (lf 11429457447972) (lf 109141) (lf 109141)) (lf 33356411)) (node (node (lf 4464141) (lf 88104) (lf 4464141) (lf 4464141)) (node (lf 25817606296) (lf 14311929716744) (lf 25817606296) (lf 25817606296)) (node (lf 128715) (lf 16380765699120) (lf 128715) (lf 128715)) (lf 206093)) (node (node (lf 15482395) (lf 34139077686) (lf 15482395) (lf 15482395)) (node (lf 17480567057582) (lf 15350794586154) (lf 17480567057582) (lf 17480567057582)) (lf 29150759) (lf 210255)) (node (node (lf 6587435529) (lf 23126929438) (lf 6587435529) (lf 6587435529)) (node (lf 8177645701663880) (lf 7328538151626760) (lf 8177645701663880) (lf 8177645701663880)) (lf 34288293551) (lf 88227))) (node (node (node (lf 27015844487) (lf 23393754136) (lf 27015844487) (lf 27015844487)) (node (lf 15717393941) (lf 17478134035502) (lf 15717393941) (lf 15717393941)) (node (lf 45591) (lf 8386821859342372) (lf 45591) (lf 45591)) (lf 67500789)) (node (node (lf 21258769) (lf 47274036) (lf 21258769) (lf 21258769)) (node (lf 8740173365) (lf 15349981412364) (lf 8740173365) (lf 8740173365)) (node (lf 65119) (lf 7331431348993084) (lf 65119) (lf 65119)) (lf 204069)) (node (node (lf 25443857) (lf 63012928) (lf 25443857) (lf 25443857)) (node (lf 101059) (lf 32807643184) (lf 101059) (lf 101059)) (lf 32273452260) (lf 215393)) (node (node (lf 45438629) (lf 8949358694788126) (lf 45438629) (lf 45438629)) (node (lf 27567950477) (lf 34395414536) (lf 27567950477) (lf 27567950477)) (lf 63296209) (lf 54085198))))) (node (node (node (node (node (lf 9733) (lf 49219) (lf 9733) (lf 9733)) (node (lf 45435533) (lf 8950045889560606) (lf 45435533) (lf 45435533)) (node (lf 53840525) (lf 8175711867140104) (lf 53840525) (lf 53840525)) (lf 30729779)) (node (node (lf 27017945737) (lf 26883428376) (lf 27017945737) (lf 27017945737)) (node (lf 10844766129637396) (lf 32257916974) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 114393) (lf 17623367602212) (lf 114393) (lf 114393)) (lf 34021423805)) (node (node (lf 54600332) (lf 53565516) (lf 54600332) (lf 54600332)) (node (lf 21732014455348) (lf 16797519636492) (lf 21732014455348) (lf 21732014455348)) (node (lf 12391577405141072) (lf 7331843665856572) (lf 12391577405141072) (lf 12391577405141072)) (lf 202023)) (node (node (lf 25461265) (lf 27701320776) (lf 25461265) (lf 25461265)) (node (lf 5840188786643076100) (lf 15349991373874) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 120427) (lf 201065))) (node (node (node (lf 83603) (lf 27431622732) (lf 83603) (lf 83603)) (node (lf 8468059663) (lf 24442858536) (lf 8468059663) (lf 8468059663)) (node (lf 10892384785) (lf 12942094390286) (lf 10892384785) (lf 10892384785)) (lf 32947153589)) (node (node (lf 72205) (lf 6767377047903256) (lf 72205) (lf 72205)) (node (lf 32930876053) (lf 7261750335934528) (lf 32930876053) (lf 32930876053)) (node (lf 23374361) (lf 8175715893671974) (lf 23374361) (lf 23374361)) (lf 9024756340350174)) (node (node (lf 28628560517) (lf 45662254) (lf 28628560517) (lf 28628560517)) (node (lf 8740695583) (lf 29969375252) (lf 8740695583) (lf 8740695583)) (node (lf 118435) (lf 17624996046952) (lf 118435) (lf 118435)) (lf 210231)) (node (node (lf 5263726380768838660) (lf 63020110) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54365831) (lf 34409070140) (lf 54365831) (lf 54365831)) (lf 63294125) (lf 217465))) (node (node (node (lf 51712645) (lf 27418204176) (lf 51712645) (lf 51712645)) (node (lf 31993716390) (lf 23399022638) (lf 31993716390) (lf 31993716390)) (node (lf 32401365649) (lf 17614236567572) (lf 32401365649) (lf 32401365649)) (lf 64874167)) (node (node (lf 14041895736452) (lf 41448478) (lf 14041895736452) (lf 14041895736452)) (node (lf 64847543) (lf 29966212104) (lf 64847543) (lf 64847543)) (node (lf 6237280849675981850) (lf 17624979793962) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 199939)) (node (node (lf 48049799) (lf 34138553396) (lf 48049799) (lf 48049799)) (node (lf 25954184879) (lf 29974093862) (lf 25954184879) (lf 25954184879)) (lf 61196965) (lf 213313)) (node (node (lf 12530342511750) (lf 66123896) (lf 12530342511750) (lf 12530342511750)) (node (lf 28104297097) (lf 34420670056) (lf 28104297097) (lf 28104297097)) (lf 12885122300288046) (lf 219519))) (node (node (node (lf 43855495) (lf 14179335445520) (lf 43855495) (lf 43855495)) (node (lf 12531150963858) (lf 26888683592) (lf 12531150963858) (lf 12531150963858)) (node (lf 32940337861) (lf 12941289087012) (lf 32940337861) (lf 32940337861)) (lf 66451179)) (node (node (lf 12853775) (lf 50364456) (lf 12853775) (lf 12853775)) (node (lf 8471737899) (lf 34418266120) (lf 8471737899) (lf 8471737899)) (node (lf 25475661) (lf 34420609072) (lf 25475661) (lf 25475661)) (lf 205077)) (node (node (lf 16530959) (lf 55617594) (lf 16530959) (lf 16530959)) (node (lf 98881) (lf 34418283562) (lf 98881) (lf 98881)) (lf 62770887) (lf 212309)) (node (node (lf 87595) (lf 16516069743646) (lf 87595) (lf 87595)) (node (lf 53843595) (lf 8174062599686152) (lf 53843595) (lf 53843595)) (lf 8953355324476590) (lf 51210292)))) (node (node (node (node (lf 69253) (lf 83576) (lf 69253) (lf 69253)) (node (lf 6589011495) (lf 14589766969374) (lf 6589011495) (lf 6589011495)) (node (lf 14918915599) (lf 7331836686534664) (lf 14918915599) (lf 14918915599)) (lf 64874163)) (node (node (lf 71179) (lf 39895064) (lf 71179) (lf 71179)) (node (lf 64318131) (lf 14592713467956) (lf 64318131) (lf 64318131)) (node (lf 108231) (lf 6696735304340518) (lf 108231) (lf 108231)) (lf 13449173917031518)) (node (node (lf 13380115) (lf 123052) (lf 13380115) (lf 13380115)) (node (lf 34006723245) (lf 29975139342) (lf 34006723245) (lf 34006723245)) (node (lf 51779) (lf 8388199470112828) (lf 51779) (lf 51779)) (lf 199979)) (node (node (lf 22051) (lf 52490312) (lf 22051) (lf 22051)) (node (lf 28641168005) (lf 34415141938) (lf 28641168005) (lf 28641168005)) (lf 122603) (lf 197999))) (node (node (node (lf 3412485) (lf 24201950260) (lf 3412485) (lf 3412485)) (node (lf 14914706983) (lf 25195560) (lf 14914706983) (lf 14914706983)) (node (lf 13040392777) (lf 67133454) (lf 13040392777) (lf 13040392777)) (lf 32943483573)) (node (node (lf 18427024513546) (lf 13214557434904) (lf 18427024513546) (lf 18427024513546)) (node (lf 8470160919) (lf 32262635584) (lf 8470160919) (lf 8470160919)) (node (lf 31765065) (lf 17617730960422) (lf 31765065) (lf 31765065)) (lf 8989227831901374)) (node (node (lf 14592727393412) (lf 34136980526) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062723103) (lf 34418272276) (lf 17062723103) (lf 17062723103)) (lf 124611) (lf 220471)) (node (node (lf 12392634598532) (lf 55623764) (lf 12392634598532) (lf 12392634598532)) (node (lf 10890808901) (lf 15972899016766) (lf 10890808901) (lf 10890808901)) (lf 66439885) (lf 201607))) (node (node (node (lf 43330181) (lf 62988304) (lf 43330181) (lf 43330181)) (node (lf 8737018385) (lf 13768099663924) (lf 8737018385) (lf 8737018385)) (node (lf 16520780028048) (lf 8597238751192084) (lf 16520780028048) (lf 16520780028048)) (lf 17487962426550)) (node (node (lf 10615537167) (lf 27690310686) (lf 10615537167) (lf 10615537167)) (node (lf 8668436843023510) (lf 15347295998984) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128733) (lf 13081949796400) (lf 128733) (lf 128733)) (lf 200969)) (node (node (lf 40185493) (lf 27428165686) (lf 40185493) (lf 40185493)) (node (lf 34276212399) (lf 15972892725286) (lf 34276212399) (lf 34276212399)) (lf 64342725) (lf 222127)) (node (node (lf 8104935922943110) (lf 13215362732062) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 29180138121) (lf 9638984030216) (lf 29180138121) (lf 29180138121)) (lf 32409245391) (lf 42807320))) (node (node (node (lf 9808650761) (lf 16519555747856) (lf 9808650761) (lf 9808650761)) (node (lf 16654588003474) (lf 45150304) (lf 16654588003474) (lf 16654588003474)) (node (lf 7755433910044820) (lf 6626916047021092) (lf 7755433910044820) (lf 7755433910044820)) (lf 26130210416732)) (node (node (lf 6581131785) (lf 55617576) (lf 6581131785) (lf 6581131785)) (node (lf 8471209515) (lf 15346760174604) (lf 8471209515) (lf 8471209515)) (node (lf 32815693) (lf 8597929972496434) (lf 32815693) (lf 32815693)) (lf 217375)) (node (node (lf 29846224538) (lf 66123834) (lf 29846224538) (lf 29846224538)) (node (lf 17070641) (lf 28369779760) (lf 17070641) (lf 17070641)) (lf 8671741968485542) (lf 218455)) (node (node (lf 23533541003) (lf 16516875053086) (lf 23533541003) (lf 23533541003)) (node (lf 105037) (lf 8174200038640648) (lf 105037) (lf 105037)) (lf 8953285932850350) (lf 99898)))) (node (node (node (node (lf 99973) (lf 66668158) (lf 99973) (lf 99973)) (node (lf 8468586023) (lf 17338547105822) (lf 8468586023) (lf 8468586023)) (node (lf 8389164252632262) (lf 17620139024392) (lf 8389164252632262) (lf 8389164252632262)) (lf 16808995413)) (node (node (lf 11286027) (lf 34131213336) (lf 11286027) (lf 11286027)) (node (lf 49638053) (lf 24452822070) (lf 49638053) (lf 49638053)) (node (lf 126687) (lf 12941557522470) (lf 126687) (lf 126687)) (lf 34560931575)) (node (node (lf 7400970914441363) (lf 24204830766) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 33872505004) (lf 29981968398) (lf 33872505004) (lf 33872505004)) (node (lf 118501) (lf 8601367288536124) (lf 118501) (lf 118501)) (lf 216367)) (node (node (lf 87715) (lf 28507678796) (lf 87715) (lf 87715)) (node (lf 8036632260609156) (lf 15350799304764) (lf 8036632260609156) (lf 8036632260609156)) (lf 62772907) (lf 218023))) (node (node (node (lf 9705989) (lf 37769232) (lf 9705989) (lf 9705989)) (node (lf 25681548967) (lf 27405621288) (lf 25681548967) (lf 25681548967)) (node (lf 28105874121) (lf 34409052174) (lf 28105874121) (lf 28105874121)) (lf 16868812368052)) (node (node (lf 27552717451) (lf 14588961663000) (lf 27552717451) (lf 27552717451)) (node (lf 10915272581735446) (lf 32264732744) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 56994457) (lf 13079533871146) (lf 56994457) (lf 56994457)) (lf 34560402113)) (node (node (lf 14433815) (lf 26890768436) (lf 14433815) (lf 14433815)) (node (lf 8471207455) (lf 15349719267364) (lf 8471207455) (lf 8471207455)) (lf 27576901) (lf 219451)) (node (node (lf 8034429470852228) (lf 34146942036) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132489) (lf 34418293822) (lf 14114132489) (lf 14114132489)) (lf 17349581850828) (lf 215421))) (node (node (node (lf 69127) (lf 11840994163728) (lf 69127) (lf 69127)) (node (lf 20899323730960) (lf 32259528756) (lf 20899323730960) (lf 20899323730960)) (node (lf 108227) (lf 17617457805332) (lf 108227) (lf 108227)) (lf 25854794584152)) (node (node (lf 4866635143709728262) (lf 41480222) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 50686617) (lf 15349980363784) (lf 50686617) (lf 50686617)) (node (lf 114331) (lf 16380497262640) (lf 114331) (lf 114331)) (lf 199949)) (node (node (lf 56963721) (lf 63007798) (lf 56963721) (lf 56963721)) (node (lf 34275683999) (lf 29975142442) (lf 34275683999) (lf 34275683999)) (lf 29151847) (lf 214345)) (node (node (lf 6587436553) (lf 12392632707102) (lf 6587436553) (lf 6587436553)) (node (lf 7614145052117128) (lf 12937530973192) (lf 7614145052117128) (lf 7614145052117128)) (lf 34288819919) (lf 51199006))) (node (node (node (lf 4758337233298133510) (lf 21246262296) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 15719492147) (lf 12530313882670) (lf 15719492147) (lf 15719492147)) (node (lf 45651) (lf 6697971986495524) (lf 45651) (lf 45651)) (lf 26130208831548)) (node (node (lf 12853769) (lf 66123816) (lf 12853769) (lf 12853769)) (node (lf 5660817894048289818) (lf 12938073896972) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114271) (lf 17617734106162) (lf 114271) (lf 114271)) (lf 198949)) (node (node (lf 17055257) (lf 27699223616) (lf 17055257) (lf 17055257)) (node (lf 67470013) (lf 27939086384) (lf 67470013) (lf 67470013)) (lf 32407670473) (lf 207763)) (node (node (lf 16103487915146) (lf 6767927609027614) (lf 16103487915146) (lf 16103487915146)) (node (lf 5984022775292528652) (lf 13074970468360) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 34557255401) (lf 52528712)))) (node (node (node (node (lf 99975) (lf 23399056942) (lf 99975) (lf 99975)) (node (lf 14914708015) (lf 32257891368) (lf 14914708015) (lf 14914708015)) (node (lf 16385086166214) (lf 14312462639116) (lf 16385086166214) (lf 16385086166214)) (lf 6705727369736931380)) (node (node (lf 53287563) (lf 14591654406168) (lf 53287563) (lf 53287563)) (node (lf 64318117) (lf 17479207796790) (lf 64318117) (lf 64318117)) (node (lf 126615) (lf 34403278886) (lf 126615) (lf 126615)) (lf 34560925375)) (node (node (lf 24333593235) (lf 26889195566) (lf 24333593235) (lf 24333593235)) (node (lf 8740697647) (lf 67223054) (lf 8740697647) (lf 8740697647)) (node (lf 117411) (lf 17624179727422) (lf 117411) (lf 117411)) (lf 207153)) (node (node (lf 13566757381) (lf 33876408396) (lf 13566757381) (lf 13566757381)) (node (lf 54366919) (lf 16385215355964) (lf 54366919) (lf 54366919)) (lf 66442957) (lf 211321))) (node (node (node (lf 18106885) (lf 24465402896) (lf 18106885) (lf 18106885)) (node (lf 25547330726) (lf 34154282024) (lf 25547330726) (lf 25547330726)) (node (lf 28105872017) (lf 6274108103346196) (lf 28105872017) (lf 28105872017)) (lf 33354359)) (node (node (lf 11839114384516) (lf 45169694) (lf 11839114384516) (lf 11839114384516)) (node (lf 48064151) (lf 32266305614) (lf 48064151) (lf 48064151)) (node (lf 47643) (lf 8175716430542890) (lf 47643) (lf 47643)) (lf 34560663744)) (node (node (lf 48050839) (lf 47235124) (lf 48050839) (lf 48050839)) (node (lf 17062194735) (lf 16797525927972) (lf 17062194735) (lf 17062194735)) (lf 26511909) (lf 205117)) (node (node (lf 5299825684777029154) (lf 66649184) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31325523653) (lf 16385220598864) (lf 31325523653) (lf 31325523653)) (lf 122479) (lf 211867))) (node (node (node (lf 10235399) (lf 14038120550416) (lf 10235399) (lf 10235399)) (node (lf 7932765715) (lf 26888671290) (lf 7932765715) (lf 7932765715)) (node (lf 15727897109) (lf 8174203796737060) (lf 15727897109) (lf 15727897109)) (lf 32831035)) (node (node (lf 6581132813) (lf 45636648) (lf 6581132813) (lf 6581132813)) (node (lf 47802520) (lf 15352396292104) (lf 47802520) (lf 47802520)) (node (lf 104091) (lf 34409577520) (lf 104091) (lf 104091)) (lf 197903)) (node (node (lf 41760403) (lf 50364474) (lf 41760403) (lf 41760403)) (node (lf 17480567057566) (lf 15352405205034) (lf 17480567057566) (lf 17480567057566)) (lf 62771943) (lf 215375)) (node (node (lf 14105727525) (lf 17477874023454) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701662856) (lf 5851894024521736) (lf 8177645701662856) (lf 8177645701662856)) (lf 34288291503) (lf 100012))) (node (node (node (lf 27017941639) (lf 24199063576) (lf 27017941639) (lf 27017941639)) (node (lf 8201194005) (lf 7050091930091566) (lf 8201194005) (lf 8201194005)) (node (lf 60999) (lf 8597928093448228) (lf 60999) (lf 60999)) (lf 34560404157)) (node (node (lf 28089588361) (lf 47798326) (lf 28089588361) (lf 28089588361)) (node (lf 16794286651) (lf 15350786721804) (lf 16794286651) (lf 16794286651)) (node (lf 48671) (lf 8175856285416508) (lf 48671) (lf 48671)) (lf 207141)) (node (node (lf 25461279) (lf 50393152) (lf 25461279) (lf 25461279)) (node (lf 102083) (lf 67151408) (lf 102083) (lf 102083)) (lf 16524007557320) (lf 217441)) (node (node (lf 25412589197) (lf 13215362741278) (lf 25412589197) (lf 25412589197)) (node (lf 54893253) (lf 7330599735944200) (lf 54893253) (lf 54893253)) (lf 67494609) (lf 54101582))))) (node (node (node (node (node (lf 5639) (lf 99936) (lf 5639) (lf 5639)) (node (lf 49633933) (lf 16519559417886) (lf 49633933) (lf 49633933)) (node (lf 7754883078391948) (lf 17617454659592) (lf 7754883078391948) (lf 7754883078391948)) (lf 64875251)) (node (node (lf 10464723799172) (lf 27420301336) (lf 10464723799172) (lf 10464723799172)) (node (lf 49638067) (lf 17340694577198) (lf 49638067) (lf 49638067)) (node (lf 111303) (lf 17624978221092) (lf 111303) (lf 111303)) (lf 66435773)) (node (node (lf 54600328) (lf 54089806) (lf 54600328) (lf 54600328)) (node (lf 25953659565) (lf 34418268172) (lf 25953659565) (lf 25953659565)) (node (lf 52837) (lf 8176268602279996) (lf 52837) (lf 52837)) (lf 207143)) (node (node (lf 19804102078480) (lf 28506630216) (lf 19804102078480) (lf 19804102078480)) (node (lf 5840189336398889988) (lf 15350796683314) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 29152811) (lf 202089))) (node (node (node (lf 99987) (lf 45172344) (lf 99987) (lf 99987)) (node (lf 14914706987) (lf 24452820008) (lf 14914706987) (lf 14914706987)) (node (lf 13040393801) (lf 25248686094) (lf 13040393801) (lf 13040393801)) (lf 34021427925)) (node (node (lf 18418970661892) (lf 8878439388961816) (lf 18418970661892) (lf 18418970661892)) (node (lf 8597930391455892) (lf 16519568330816) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 25473609) (lf 8597928361883686) (lf 25473609) (lf 25473609)) (lf 9024756340341950)) (node (node (lf 28635902613) (lf 63003694) (lf 28635902613) (lf 28635902613)) (node (lf 17062723127) (lf 15349983509524) (lf 17062723127) (lf 17062723127)) (lf 124651) (lf 213303)) (node (node (lf 10280715586651140) (lf 54063182) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 60657287) (lf 34418292796) (lf 60657287) (lf 60657287)) (lf 66446029) (lf 219513))) (node (node (node (lf 39131781) (lf 27686640656) (lf 39131781) (lf 39131781)) (node (lf 8737021481) (lf 23399034926) (lf 8737021481) (lf 8737021481)) (node (lf 32401363601) (lf 17615041877012) (lf 32401363601) (lf 32401363601)) (lf 66973415)) (node (node (lf 14041896524420) (lf 25811255326) (lf 14041896524420) (lf 14041896524420)) (node (lf 48058007) (lf 15344343197704) (lf 48058007) (lf 48058007)) (node (lf 114397) (lf 13080607614000) (lf 114397) (lf 114397)) (lf 203659)) (node (node (lf 78361) (lf 47739958) (lf 78361) (lf 78361)) (node (lf 25954184863) (lf 15348377609254) (lf 25954184863) (lf 25954184863)) (lf 125669) (lf 215361)) (node (node (lf 15829952974498) (lf 66649208) (lf 15829952974498) (lf 15829952974498)) (node (lf 31329718981) (lf 34422242926) (lf 31329718981) (lf 31329718981)) (lf 12886153764576302) (lf 221567))) (node (node (node (lf 52252295) (lf 23123247120) (lf 52252295) (lf 52252295)) (node (lf 16654588274338) (lf 32264771656) (lf 16654588274338) (lf 16654588274338)) (node (lf 29718055573) (lf 13078728564772) (lf 29718055573) (lf 29718055573)) (lf 66975475)) (node (node (lf 21242383) (lf 52465704) (lf 21242383) (lf 21242383)) (node (lf 8202774059) (lf 29967260684) (lf 8202774059) (lf 8202774059)) (node (lf 32817757) (lf 34422185008) (lf 32817757) (lf 32817757)) (lf 206101)) (node (node (lf 5155429569463331854) (lf 49210) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740698673) (lf 29977240624) (lf 8740698673) (lf 8740698673)) (lf 62770855) (lf 214357)) (node (node (lf 10488934797427722) (lf 8878440194268190) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 61710027) (lf 17614233421832) (lf 61710027) (lf 61710027)) (lf 8460704723606702) (lf 47793718)))) (node (node (node (node (lf 71301) (lf 99960) (lf 71301) (lf 71301)) (node (lf 8468586027) (lf 8881051534403614) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853485732934) (lf 8177086256685064) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 65922739)) (node (node (lf 3938827) (lf 62992408) (lf 3938827) (lf 3938827)) (node (lf 32932981427) (lf 24190697524) (lf 32932981427) (lf 32932981427)) (node (lf 126675) (lf 8174478943081510) (lf 126675) (lf 126675)) (lf 13449173917023294)) (node (node (lf 47000211) (lf 88184) (lf 47000211) (lf 47000211)) (node (lf 25819441324) (lf 58482702) (lf 25819441324) (lf 25819441324)) (node (lf 54887) (lf 17620152655932) (lf 54887) (lf 54887)) (lf 203051)) (node (node (lf 26147) (lf 33875359816) (lf 26147) (lf 26147)) (node (lf 28642216581) (lf 34418287666) (lf 28642216581) (lf 28642216581)) (lf 128747) (lf 205711))) (node (node (node (lf 9703941) (lf 20438855696) (lf 9703941) (lf 9703941)) (node (lf 14910508559) (lf 34124362792) (lf 14910508559) (lf 14910508559)) (node (lf 10891858449) (lf 13081949796366) (lf 10891858449) (lf 10891858449)) (lf 17350255036628)) (node (node (lf 18427023725572) (lf 20426290200) (lf 18427023725572) (lf 18427023725572)) (node (lf 8470154775) (lf 16520107300936) (lf 8470154775) (lf 8470154775)) (node (lf 23368217) (lf 17623368126502) (lf 23368217) (lf 23368217)) (lf 34560932593)) (node (node (lf 77335) (lf 24474840116) (lf 77335) (lf 77335)) (node (lf 8471211567) (lf 15346766466084) (lf 8471211567) (lf 8471211567)) (lf 124579) (lf 210235)) (node (node (lf 15692245060258) (lf 63023188) (lf 15692245060258) (lf 15692245060258)) (node (lf 14114132549) (lf 16385215880254) (lf 14114132549) (lf 14114132549)) (lf 66439853) (lf 211325))) (node (node (node (lf 51718789) (lf 37810192) (lf 51718789) (lf 51718789)) (node (lf 10700453750263824) (lf 14042977572916) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 16520779501712) (lf 17616115622932) (lf 16520779501712) (lf 16520779501712)) (lf 13237654830239832)) (node (node (lf 4865508142411944966) (lf 28495620126) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 50687669) (lf 29966229512) (lf 50687669) (lf 50687669)) (node (lf 113307) (lf 13494268229680) (lf 113307) (lf 113307)) (lf 201993)) (node (node (lf 40185481) (lf 27696602166) (lf 40185481) (lf 40185481)) (node (lf 34276212383) (lf 16385209588774) (lf 34276212383) (lf 34276212383)) (lf 64342693) (lf 202053)) (node (node (lf 6587436581) (lf 21231587358) (lf 6587436581) (lf 6587436581)) (node (lf 31327621769) (lf 9638992943112) (lf 31327621769) (lf 31327621769)) (lf 32409245359) (lf 51195928))) (node (node (node (lf 9808654857) (lf 16520092620816) (lf 9808654857) (lf 9808654857)) (node (lf 92725) (lf 63002744) (lf 92725) (lf 92725)) (node (lf 8600134121530516) (lf 6697284791723044) (lf 8600134121530516) (lf 8600134121530516)) (lf 26130210416700)) (node (node (lf 10876099081) (lf 49192) (lf 10876099081) (lf 10876099081)) (node (lf 8471205403) (lf 15347297047564) (lf 8471205403) (lf 8471205403)) (node (lf 58043085) (lf 17617465669682) (lf 58043085) (lf 58043085)) (lf 218399)) (node (node (lf 29846224534) (lf 66649146) (lf 29846224534) (lf 29846224534)) (node (lf 21998972991536) (lf 29980392496) (lf 21998972991536) (lf 21998972991536)) (lf 119401) (lf 210267)) (node (node (lf 31587130027) (lf 12390743697438) (lf 31587130027) (lf 31587130027)) (node (lf 10891859525) (lf 17614501858312) (lf 10891859525) (lf 10891859525)) (lf 63299305) (lf 50415168)))) (node (node (node (node (lf 71303) (lf 66684542) (lf 71303) (lf 71303)) (node (lf 6589009423) (lf 12392873352232) (lf 6589009423) (lf 6589009423)) (node (lf 15283695490246) (lf 17623360262152) (lf 15283695490246) (lf 15283695490246)) (lf 16808995381)) (node (node (lf 19682827) (lf 10878093638680) (lf 19682827) (lf 19682827)) (node (lf 49638037) (lf 17479207777334) (lf 49638037) (lf 49638037)) (node (lf 114327) (lf 13078997000230) (lf 114327) (lf 114327)) (lf 34560931567)) (node (node (lf 76309) (lf 24473267246) (lf 76309) (lf 76309)) (node (lf 17343127578796) (lf 29985120270) (lf 17343127578796) (lf 17343127578796)) (node (lf 120549) (lf 17624179203132) (lf 120549) (lf 120549)) (lf 198961)) (node (node (lf 91811) (lf 53526604) (lf 91811) (lf 91811)) (node (lf 8036632797480068) (lf 14318905892924) (lf 8036632797480068) (lf 8036632797480068)) (lf 61707947) (lf 205173))) (node (node (node (lf 18094597) (lf 45162512) (lf 18094597) (lf 18094597)) (node (lf 32123999911) (lf 27674057768) (lf 32123999911) (lf 32123999911)) (node (lf 32401366733) (lf 16793084132366) (lf 32401366733) (lf 32401366733)) (lf 8883330578753716)) (node (node (lf 23257750149) (lf 20432601112) (lf 23257750149) (lf 23257750149)) (node (lf 10915272581729302) (lf 14183617829964) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 56988313) (lf 34404327466) (lf 56988313) (lf 56988313)) (lf 34560669936)) (node (node (lf 40185491) (lf 27427641396) (lf 40185491) (lf 40185491)) (node (lf 17062196783) (lf 15349987703844) (lf 17062196783) (lf 17062196783)) (lf 27576869) (lf 220475)) (node (node (lf 85543) (lf 122976) (lf 85543) (lf 85543)) (node (lf 5912387943877872708) (lf 16797534316612) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 17349581850796) (lf 219517))) (node (node (node (lf 3936775) (lf 10877019896848) (lf 3936775) (lf 3936775)) (node (lf 20899323727888) (lf 24204341300) (lf 20899323727888) (lf 20899323727888)) (node (lf 124627) (lf 17617726241812) (lf 124627) (lf 124627)) (lf 25854794059864)) (node (node (lf 74257) (lf 33864349726) (lf 74257) (lf 74257)) (node (lf 25817606296) (lf 14311926571016) (lf 25817606296) (lf 25817606296)) (node (lf 128723) (lf 16792815695920) (lf 128723) (lf 128723)) (lf 203021)) (node (node (lf 14863981684872) (lf 47771702) (lf 14863981684872) (lf 14863981684872)) (node (lf 34275679903) (lf 15349720840234) (lf 34275679903) (lf 34275679903)) (lf 27577895) (lf 211277)) (node (node (lf 14105727527) (lf 23126897694) (lf 14105727527) (lf 14105727527)) (node (lf 8177095005538440) (lf 14311925750792) (lf 8177095005538440) (lf 8177095005538440)) (lf 34288819887) (lf 83496))) (node (node (node (lf 4758337233298133508) (lf 39866392) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 7126927893) (lf 8949360842271790) (lf 7126927893) (lf 7126927893)) (node (lf 45639) (lf 7331290688813092) (lf 45639) (lf 45639)) (lf 66451189)) (node (node (lf 21242377) (lf 66649128) (lf 21242377) (lf 21242377)) (node (lf 5660817893911712794) (lf 15349712975884) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 49759) (lf 17620150034482) (lf 49759) (lf 49759)) (lf 199973)) (node (node (lf 25443865) (lf 28504533056) (lf 25443865) (lf 25443865)) (node (lf 34410429628) (lf 31197024304) (lf 34410429628) (lf 34410429628)) (lf 32407669449) (lf 211297)) (node (node (lf 16103756350602) (lf 12528176360478) (lf 16103756350602) (lf 16103756350602)) (node (lf 11687544482993164) (lf 14311925768200) (lf 11687544482993164) (lf 11687544482993164)) (lf 32409244369) (lf 53560908)))) (node (node (node (node (lf 75403) (lf 24472798774) (lf 75403) (lf 75403)) (node (lf 14911036943) (lf 17478134029352) (lf 14911036943) (lf 14911036943)) (node (lf 107089) (lf 17617455708172) (lf 107089) (lf 107089)) (lf 6705727163172169780)) (node (node (lf 44906123) (lf 23125344280) (lf 44906123) (lf 44906123)) (node (lf 64318101) (lf 17480549957690) (lf 64318101) (lf 64318101)) (node (lf 8670640303869078) (lf 6697285060158502) (lf 8670640303869078) (lf 8670640303869078)) (lf 34291445439)) (node (node (lf 28628560531) (lf 27426068526) (lf 28628560531) (lf 28628560531)) (node (lf 8740697631) (lf 15346493835284) (lf 8740697631) (lf 8740697631)) (node (lf 120551) (lf 17624985036862) (lf 120551) (lf 120551)) (lf 197939)) (node (node (lf 10277415441155076) (lf 34144844876) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 60658375) (lf 16797532219452) (lf 60658375) (lf 60658375)) (lf 66442925) (lf 213369))) (node (node (node (lf 37032581) (lf 37778448) (lf 37032581) (lf 37032581)) (node (lf 16380782793894) (lf 12392904812590) (lf 16380782793894) (lf 16380782793894)) (node (lf 32401366673) (lf 6625951826855956) (lf 32401366673) (lf 32401366673)) (lf 31780407)) (node (node (lf 14038137640068) (lf 23395327006) (lf 14038137640068) (lf 14038137640068)) (node (lf 64843443) (lf 28485664852) (lf 64843443) (lf 64843443)) (node (lf 42571) (lf 8386822664648746) (lf 42571) (lf 42571)) (lf 34560139456)) (node (node (lf 41758355) (lf 63006772) (lf 41758355) (lf 41758355)) (node (lf 17062194719) (lf 34415134756) (lf 17062194719) (lf 17062194719)) (lf 119525) (lf 197951)) (node (node (lf 5299825134215644166) (lf 123000) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 27030030985) (lf 34418303056) (lf 27030030985) (lf 27030030985)) (lf 17074802255) (lf 213375))) (node (node (node (lf 39654023) (lf 14175560028176) (lf 39654023) (lf 39654023)) (node (lf 7933290003) (lf 27693980730) (lf 7933290003) (lf 7933290003)) (node (lf 15725791765) (lf 17614509198372) (lf 15725791765) (lf 15725791765)) (lf 33355323)) (node (node (lf 10876100109) (lf 47212584) (lf 10876100109) (lf 10876100109)) (node (lf 50424984) (lf 15972884860936) (lf 50424984) (lf 50424984)) (node (lf 128667) (lf 15969252575280) (lf 128667) (lf 128667)) (lf 206095)) (node (node (lf 41760395) (lf 52465722) (lf 41760395) (lf 41760395)) (node (lf 17480567053470) (lf 15972893773866) (lf 17480567053470) (lf 17480567053470)) (lf 64869095) (lf 216399)) (node (node (lf 14103628297) (lf 6415534129699870) (lf 14103628297) (lf 14103628297)) (node (lf 104011) (lf 11288260397064) (lf 104011) (lf 104011)) (lf 32138698415) (lf 45696558))) (node (node (node (lf 20573393541) (lf 24467500056) (lf 20573393541) (lf 20573393541)) (node (lf 15719492133) (lf 7472304398303278) (lf 15719492133) (lf 15719492133)) (node (lf 36375) (lf 17617461999652) (lf 36375) (lf 36375)) (lf 67500733)) (node (node (lf 38082696) (lf 88122) (lf 38082696) (lf 38082696)) (node (lf 16793237045) (lf 15352397340684) (lf 16793237045) (lf 16793237045)) (node (lf 114383) (lf 8386962519522364) (lf 114383) (lf 114383)) (lf 208165)) (node (node (lf 17052177) (lf 33873262656) (lf 17052177) (lf 17052177)) (node (lf 104131) (lf 67223088) (lf 104131) (lf 104131)) (lf 31333140680) (lf 218465)) (node (node (lf 49633963) (lf 21231596574) (lf 49633963) (lf 49633963)) (node (lf 28105345677) (lf 6697968228399112) (lf 28105345677) (lf 28105345677)) (lf 34557252305) (lf 55658068))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x601839a01c85d237a8df23d58f363858dae17597e204d9b4d175c0125f183120f59b462c385ca6c89821095c32e105825600b803e0e68a421364257105832e095839a00c84da5eb8a4e1089b41095c41628f8ace0fb982210997e102ed7ee5f580ba10b97ad02ec32e00497c60c495b256e80ba3d58dea174980614385d60d1805601e807201a981a5ed97a21bd821e095825a0a9829a233872e28c8c1e306813224f80521d087261fd89c20b084ca15c82dd1cbc21e135c32e13545d714380125f18a766098c162998d0631845d300497c617c834a609832e3059b3e14680125f1831256c95ba2a385220cf83466a78a7a29b9a56606981e15f86f602788d26a38729148ca8e00497c6015807a01c806a60697b65e886f623488050d2c31229d84fe0d040bb5f584b20cb80125f183123808e161cb834a1378516143851a5ed98066099b525f8852217585ca174981202e8cd660a88ba6088ab62c39ad522ec6e66bb8d3a35c40bb00497c60c480720cf8df63c78f2e29d95b656b8a220f58a1e2898b160de837e30e8c3e02e8c7e22e856a2628e4e3d98ee1288c0125f18a760c4800e048837e5e88a222ab8c3e60788be29f981a0258d8d6d4cb2600497c60c497ee01c833e37c8f3636b9b4a6d3d7a238f97ad6d2c13610083e938fc11e06e814d1cbce0200497c60c4855238f83750d2c32e0d284c9148ce1638083d20f38a1e003837d0d2c32e00497c60c480220138216089821e5ed80721338a323078c166098a76141834a37d8f1e37280125f1850601c95b256e823622d88be60685221cb5b470c483cd6d0c3ee5f85b3f146857a08884d16cec96624f5b3729f8af56cccbde2be5b2f3418c716c9c0ce0e55b1b0279a7d6c5c4de0c980125f198066a784e213f97fa60985763059a553c3cf363c35b0760186ea60a5adb0c685ca1b39ac56b5c31a3808e160df800e0f54dab3d68da96a8cf7a3ce4e773878e0a6a84d833608015371cdc63cd8e75510c6ca16d4f330c584160df8e3f02d97ad370cd0e33c8131364c1ca5eb4d8f22d88be6068d871bd8807202872d1fccdc63cd8dad148c8061fc89c1004ca9614898266b580220c880123018c0a5fe851213540136b5809a5ed852260980a260688be1019806015801e6b680120d485125fe831e08682363708d8638f84c61739b065f84013101980614898266b5802201580925e880a2606809a5ed801260a8cd622f9ada5fb83220d783f65f894420c69b16364981236397fa08685ce08d84c63708db33d58e3d364c6ce1728605363d82a1b9857216c401322f8a726b697ee0c8801218286ce6048d8e365821a5fe851215c84c9363c3223018c0a5fe851215c84d1004c8be39d8e7a3638d923718db208d80126c64d9730f82363658f316b5db265ed840660185226099ada0c88a960d883660fd85125f894425fe831a1738c0a08684c66b58e423cd8e1d6cac2be0b45b270c885362a583656c8c4766045b1f2b18af56c6c1e20535b17048831a39c8e7a3618d923858db20f5815e2c28b0e1f698222f88b696c4c6f61cb5b0f033893d101c52a2a58322101835d6c2cf5a38c53a30e2838e00b8a3e0fb452314883f62a783224e85b070c88b260fa45232a7832214893a314e835d148d7e22a7832210198064e885ce5fe85226a980220d953a314e93a1510d7e25fb84225eb53a35f88a9e6b683220d9801a4e89b0651053a35f897ee0c884164e884260e48ace6085b0710297a2101980601581220c69ada5fb9ad66b18e161268d866c0cda60535aff0c88a960d75afb3d58e016bdc3222a583f60d75adb13783222a5835e0d9840602698065ed850213998266b697f96bcc3220288aa20d95aef2f89829382cd8e3825aeb1b684a16b9cb1e2c889c16b8c4a26b7ce023d58e2d6b6cc163188cf660a5ad76b4840a5e85ad304883cd6b3ce066b2cf5a3865ac704886060f39abe39c5ac36af8da5373c6f60288aa21c94d973658dcd6afcf563855abb3ba8db56adcdae3a7cf363a75ab30c880a22a883616abcf3637c5aab2cb81420fa5aa730584d56a8c31a02d84460df5a9f5f1980613e97b5628da9e62890de21090e16a7d0da557884a55958a3217885255c5883628988214098f1628c4fe14198a16a6c0b22ab837d42ac2ca42a5a972b38b1a2f654233d08f463a34b072c1940d4e8d7d65fb841a5f84b074e88ae25084b032c18a2a2c057cb0eb839e5f25a9327f9a716a2c46e6a25a8f1e3877a24f5a8b2ca8bcd5b8d6e65b8893d57cd5f257d893d6a1ca021b0966d6a0da660b887bb0af80511ebc7ba24387ad69fc6f62348a9a1cb5a7b3bc8ecb3d98ec91fac7c21fa4d3f280893e34f89c169dc9fe1ce87c621a882d69cc73a20d4bd72ca83ed2f4cbd628f8bd169bc13e0fa5a6b2aa8b0e2e25a6709f82ba0b84b3b2ce9a632d68a61697cb3e2d78a61696c4b615a413b2588ca504cc13204e89c1113c31a11385ca0f45a5708784d1694c3120d15a4f023817d) (ReplayFast.packedGroup 6 0x145b5f2eb8d7d6d6cf663cf5b5732e8c2e6d4c5fe3385b4f3249ad72808d626b55b4b2288c2a2315b473b28f3d6d0c0fe03c80516cfcc323295b3331e8d916cbc56a6c9c5e63938e633d98e616c8ccb639e4e4b3de8e492edcbb66c15b173299aa36a88e496c2cea23ce5b073218c8e29848df25a88dd3a5ce9a3a55aef3e18ebf3ca8ebd6b5ccc23535a9f31589e23445a7f30b8ca5696cc7e6965a5709388dd60ac132014582721f8835608c8fa1dd435f2a2835d607ca061a382dd378ce9a378581b26f8d11604c4fe63957fb15a8e533d18e51374cf463744a1b2868f755fbcbaa20a4523280869e1488d4d5f8ccd23338a615f5c8ae3338c215f1c45266a57af22997ad5edc73224f57af27788dd5e8c8a623755bb1c488d556dc8a62354eff3c08efd087c21e13255b328086ae2eb8d5556bcaba29f9b312eecbb62ee8a6142dccba17e8ce142ac4b66754f332e58ba22984e5b3a68e593cbcb260f94ecf3bb8ea33de8f7539fc9f6320864e3474e7b27d8c8219f8d1d386c73a1ed4e033d98f6137ccece3388f463da4ddf12d85e536dcf463b34d9327d8cb61a18d1e362cf623d98f7d33ecaba3524c3f3c08ddd288cefe3c08f4d286cf7a3a1468732d8ce10b5c2be0b5434701e834512ec9de1c488d911ccad62b4893d0cecc9235341570c98ad66c940bb0c985b2164893e2b58a21004c01236497ed004d7ee05598121b58011005cdb237a40135eb97ee055981210580ba5fe80125f1831200597d6155839e02d849e6b78375005c33a5fb815602e97fa00497c60c495ba60a84723cd8df200584de13b84f26c597b66098cfa18b981a29e807a0d183ba16c981e0e084b918bca9a2348c7112eca8216c8af631885922fa8c123568d7511cd7ee1058e3612a401700597ee02e97fa00497c60c48df23908e7a0ee981e2b184722a08bf22bd44736098a76302834e00284c50ced7ee00497c60ce847238d8e2e3cd8f5637c8e7e39e839e0ee97d66078ac60c98016055981210595ba08382ca1a185520e580ca0b790ad11cd7ee10584a90cec0ba5fe80125f184e26c1401705580160ce82065fb80125f197a25eb81ba11c83ba6078ac612e45d72a19a8e2bf452326f82e112ed7ae60480ba5fe85da5f8832a171980656e8b260ff9a6e0fa802e0e5858e0b890a911cd7ee055981202e97fa17697e25eb833a5e881ba08185c660183fe42d43fb38c84a50cec15660480ba5fe85da5f883370ca8e19005d7ae5fb80125f197d60e780ba5fe81566048556171980617697e2105831202d848a0dd8b2a3808e063d58f5a37a8d8a39e84ba0cd97a201a811e0d18a1a00543370ca81360fe83e9055c33605597e10cdc47200497c611a97ee0e797d5055c47200497c60c481563cd8e1e5fb839e5f5847630f41570558e4237c847200497c65fb839e5f580ba5fe80125f1831256c95ba0cd982613c8c0a0d3800a01e807201a84c660697b65e885ce20298061b8852e103862d0cdc58200497c60c485220d384de6c586e216c4157390847202e97fa00497c60c48a1629d833660981565ed821a13084c615485ce60186e214c85b1055c0125f18a766098a7a60684720ce8a1210583120279a7e1f6880a5e881220f58e223ba8db605597ee06e97ad11cc0ba5fe80125f1831211c97d611a84765f898225eb88ba3878f3637c8e7a13784ee13c84e25ed982660185d62998a7a60688d26cb45d702e97fa00497c639e84f26098312148834511cc472175980511cc0ba5fe80125f184e211c45d702e97fa00497c611c84de13c982634186e2188447311c97e200497c611197ad11cc4726088ab63cc8e023d58dea02e97fa00497c639e84de13c84e260998061b883fe1754e7b00497c60c4833e0d0805601e807201a8a7660697b65e898262029a7d386cb266d24e176c28ded370cd062a38b75063c13e2704187061801e0634d8f2a68c6130fd8225eb88bb2c3845204983d5111c0b6111831230f837e2838a1e0d088ba2894c3f0c48e023818f563d68dea38683422848a2530ecf1e39e4a2704984460f54a23033839118bc08e0628dc218b48bb6af8de9201ceea3a847f76be8de91cbca3e2bd45d7341862d174cabe29844db1d0805102ec32e00497c60c495b256e97ee02e839e0ee97d660785762b1839600c80ca13284da13785161468a3230697b6609807229d834e37e8afe3ba87566a38ea260686f222f870d095c4220499b4502ec0ba15d832e09585d2290838d174c32e15d84da00c8389095d7ee02e8576095832e1cb880600c84ca5eb850e60185d237a8f5638585d65f8846a1fd98111cbd7ee02e8576095832e00497c60c48a422b184ce607872e137850e29b97e20d0980637a8f5638597ae175c126175480702e85760cb8395113cb0e113472f5fb80ba1cb8576095846a60488061fd9805201c32e14384ce29383fe0fa47f717486ce37b9b0a128472f15d82560cb80125f1802e00f811a13284da145850e29097b6)) (q (ReplayFast.packedGroup 6 0xd158137319ce260499dd738c4ea13c98fd731d90e7319a314ffcc823ddcf76282515f2a59ce1434d3fe45782e64345ce31028369737ca0628086c5736c94630c89d27105cd725189d230c8c7e7105cd330b9bf332d9bf2347573f3298a232888a0954ecc7a31f95395c5c12610883cd5c0d7165cf966a13c97015c5dcd25c584fe5995cd313a84e259e5ccf1008f2d732d6825d384e25c75cc713899f1396ce5a3e35cc32518c2a2759c4104ec13a6c2db0a6eb5b5b6d69b5572fdbae199826612d9cbb32097f972dcc7e6eb866612d97fb5fe8f816b2daca38c5cb31ce88761ed5caf2eb8d5572acbae3544f773dd8eed729cc2a32943e72ca846e0f95ca332f866e347486f21b8831727cbaa20a5c9b30d9b51725ca8e2c68a616d4ccba6d45c936ad86f1723c6925f88d4d3a9cea637f5c8b5e895b60929c872a48725720c75224f5c7f32e8edd71eceda3d35c772908c6139bc5e639b8f71304cc123185c732d38b461c95c6f1ce88296f7cb466f75c6b1f08edd719c91224e82ad718c7366075c5f2b89ba1700cc827005c5b2a89b113becebe3be5c57211981d714cb1a2dc5c4f1c08c2656d5c4b24c8839711c6aa0b85c436d188c570fc0961c95c2b70a8f856bbc81e6bb8d1970ec93a0b85c1b21d9c1970dcc921aa8d5970cc9023295c2f29887ce2e6882970acebe2095c276c18d49708ccbe707cc7a3475c1b1ce882d705c7ca2035c131cd882169eda7a2304cf333c89c1703ce4a6965bc72718c326f15c0b09f8051701cc7a700ccb63474c732a68725319cc7228c8c65385da5238584ad6f3c7c22085bc72829a7a2315b8b09f8229005c0160c75adb3248d4d6b4ca861c95ac72ca83e96a6c0a22a883696a1ccc23535a833308d49609dbe2352581f1f0881d5fbc09e1c957cb37e9aba05853a31ce87a53dec08202288d90a2c28a3d9c0c624f4f5b2739bc53d5c2866074f470c69ac53d0ca066a04f3725b9bcd3cacc826e24f271079ad93c7ca066a14f1b21d97ed3c5c9fe609434729e83453c0c32a4e84a270c58a253a6c3aa5f2470b0ec9a99130c31a6b443770c583750c7c31e13044c70c784c50dfc3160df437b0c583790f5c31a0f543cf0c683cd0f4c31a0f446f31bc87091c3c6f21c343430c483410d3c3120d3482327c8821231c8a223148c322888c1282c9ee2824d1f27d8d1d0b3c9fa0b34d2327d8d21346c9f6346481f27c881d209c9f2209433f0c4833d39bce9a39b498b3c089893b6cf023b64d9f3cd8d9d37bcf5a37b4e133ca8e11241cf462414eeb3d18f41391cf463914ed73d98ed53accf663ac4edf3de8edd397cf7a3974e833a08f253b9ce823c54ea73a08ea536fceea36f4da33ba8da1372cf1e3724d833d58d813b8cf563c64dbb3d58db9262cee62624edf3b789893b5cee226249073b589053b6ceda241457b1468c16088857a13455bb25989de56e5bff09c82e1349c9f6349413b31f8139235c9e22354cfb2808cf96eec96e6ee5a7321d9a716dfccc26df42d728182d5087c32e08748bb0c688b96a9c32e6a95a8b2b39a892f5c32a2f5436b0c883690d9c3220d947231bd87211cac6f61ca4c2322b8c2169bc32a69b422b22c82290d8c3220d8435b0c883590e5c3260e5439b0c983990e4c3260e4438f0c9838d0e2c3260e248e722988e5236c8a623648e322988e11f5c6fe1f547271bd872520bc9fe20b47531be87510fbc32a0fb43e30ca83e10fac32a0fa43e70ca83e520cc9fe20c482b27f882920dc9fe20d483b27f8839356ca023564d4b2808d49354ca0235444d30cb84d1132c32e13244cf0cb84cd0b7ca060b742d328182d1353ca023534d572808d556d3c6926d357d732197d56aac32a6aa5a672819a656fec26e0ab42e328182e16fdc73e24f42db28182d96fcdb0a3295bef2908af56fac9ce32d8c7a6f15be7099856d235c8a631388d533ecc8e33e5be33138c423cc5bdf2cc9b056f6cabe2bf5b2b2819b296f5ca8a2be5bd304287a96f3c88e04282ae24d87b56f1c9526f15bcb31f8ca56f1db5a338542350886dd0d7c3220d75bc33a586dd286ca1a1b75bbf2568ae232a4ccb3328cc62984eab3d18ea96eec27204282ad69ccbb269c5bb733086ae6df5bb332a8f3a3ddcf7a27d8f763474e433cd8e416ebccbe27d86663208d1d6eac272281820e0b480f203f82ba1ee5b9f2809b9d6e9ca061ce887a20b5ba331f8ca9695c96a695433b28186aa0ce5b9f2ea8d4a24c982569cca0669c54cf2b894cd037c0de1ddc7361dd5a573159a55237c8a627888dd6e6c10a223820d6e5c2ae09e85b15fbc73a5fb5b931ea9b8f24d82ad3b4cf023b44eb73de8eb53cbc32a3cb5b8b19e9b716dfca026df5b8715b8e4a3a15b8323d88f215b55bb22995b912ec8a612e5b7f3578bae35448d71c588d56deca460145b77123837264b5a5722989e26955b730dc856d6dbc8766a44e2b3ca8e296dac8a66955b5b3298f636d68f616d1db463295b671f189c16d8c23e) (ReplayFast.packedGroup 6 0x5ae81f21294a1706b817d149d6b622e9629015d59a1e596bd002ca7629b8a7a2858a1229984de0158006002805e01c964610983d63878e42563972a594976e149970e17384c5563c80a1c9958e6c6978664595c5563d58e1e596555b1c31238d8e2e6ab9abe0d1833e0d0800601c8a662848a76100964610983d5591d6b659196c620288d273955ef0d29dee13795ee57e9aea38d9aae574c33e5748341582c6ca35e55fb10f95cd574ca765828a6e5808a7a57e805e01c958678395d1515ca0235b444f2808a061af434b1139dee13795e65b496de51596aa0d28dea6af9e267889e1e5bc5e2327f8a026a59e21789de1e5bc8476788d68a111961d787c8ba5875e1b2808a061af9e171679cdd784d5da57380b60dd56e319894f5113c44e515c402579444f77b84de27f8a0257996d25aa85ca0d28dea6af844e5bc94562f48be25bf545710583ce049961d0d2c312249892a24b890a0d1833e0d296e201c96f62029b1a59253975159396196945d783c8d276c5e0b6ab8341781caba27f8a022c68bde2f15e032808d765a05dff2ad837d73cca022819cf177bddf677b5dfb2d08a6177bc3f2280968277acd7651bcb5235e546b1689ded2cac9fe2808b2a2b38bd9431c9fe2808b2a2ae8bd9430c9fe51b884a51a50bb42e8b5643150bf0398d9e38d50bb27f90c242f884642e43f377b9dea0fc9dfa1b685aa47243f35aa83f25795dfb77a852a57b83f25ab5deb77a852a10295ed77bddfa77b91dd77eca0645d5deb47185ce77a86da4729df728191de45d82ee77cc5aa43b5def0bb90ed77ac5125b35acb6b2849d779c06a0cf5de310d96354ebc66e1a093ad240d17a159d0f20bb9215158c5662408561054c06e1bc9ab60545ddf0179a51776c06a6945dd71e28dcd774cb0e10984a66b2daca0f543e72b386f60ca83e6332801e04f81425ee89c1773c0b62ab9adf10b84a66b7837d772c12210683d5771c6960b65dc32e08d2176fc7362138821559d566557884e55c5567211885a5595dbb2c68b6976cc7962a1808a1ca5ad7253884e2825a6325399732738a0923bcf863e28ebe3bf881e23b8a09658c96a03f824a0ab59170228a861e587255f4cb262a583f62dc4d0b4dc8d0a46a57bf2b891b55eec9e22799b11537c32a0c9832e6989972645842a65853b34ec83ba0eb83c25ee53b34ec83be0e997d14ecd3b25ef54cf46d94ce53742cb0b2917d69bc3a60eb98c9633cbde6cd58b72a58361434c3a60eb98cd42bc2f645e506343490620c082ee42b45e31788d621bb417b009817962cc4f262c4a232888ca94ead07e0bd9189178c61647f85e218586126d393aa47e53b30ec98b54eac4b647d4d0b0bb91212d6d2ae4b584b64a045e36b59b4e1848d62761861617c891e24e8cc23548a022d683ca6aa8b2a0fa9a6e0b589c22788d0a48785e24ea9492525866267a45e34ec91fe47e82b674386621785a63698841e1109925698d98e106993d678c13275c8179637d5b60964b5b3589ad63238c863308d522d680420119a626f798dd2d6cd0e3588cc23548b1a6b5891e2808b5a6378baa2d187d676d89c276c82c1637c6163588cc23548b1a2dc8a7e1849afe6d39d8646d98de52a8d063439ad624486163588cc23548b1a2dc8a9256d9b4e1849d8676c921e4ec91fe19891f94ecd3b230c99f1637d98e63783ba6784b5b3438d623308d522c69ad63238c862478a022d38b5a76d9db20b089c21bf87c66988bce0c9847976dc04a0139b0576cdad676bc93a0b7408f0238259178ce4e39885e176add066945da728e8725768c9ca2825d9f1a787b9766c9ca2168a0925fc97e2415d9702680a22365d932ea887e3005d6f75b8d11763c2de26e893620e5d8b2a38c61761c4ce3078c1a3534f4369982820b88f4226e9d490a0c9360a0882e760c7d20145d7f20d883224d89ba0b844bb25984b975ec9661ed5d77359869e1bb5d7302380962365d6f3309bde60947bb69982de0b682821ee5a3b2e09a3975adb06355515f024915d759ccba3385d635f88bb73538bb63545d5f21d8baa3005d5b2b98ee637f5d5732f8f75754c91624d87b1753c8861eb5d4b1d2882d44bc2ee460506344b82f64185d470bd905d750c26a72d5d3f32085693a9cea61bc5d3b22382116e2c2ba6e25d370ad85fe32e9d2574cc66209a9d0e0ad8e5630f82cd74bcca63d88ce9698cb1a69848271f0882574ac9b63545c0b0a09c09749c4b61989b267435d2331f8c7a4ad5d1f24489161485c7b71e8ca9746c69e3535d171a582dd743c26a7435d131f589c1743c6626965d0b2739b59691cc7e730590769199ee13c9905741daae36b5d031f08eb62095b5b30b9b5973fcc2e73ec5fe6fa5cf72908c690daca9e0da5cf373b93bf4ef94eb1a0866e4f953bf4ef867253a5cef73a866619f93c173ac676197867a50051672549165739c09e6c45ce33948f826eb516725189624595cc72b08abe24f557f27188c545ad16a255957d0c6c31a))) (q (q (ReplayFast.packedGroup 6 0x56296322b1859e0e3558b0f0958a1678e1d540d5aa0f097591b3c6ce10a84a153dca0253bcd765bf444b53b812b04a844953bca0228184a24fe868254f53d34f0968a56783a259853c34f0839e0ea95914f0d5960ed965d451c2563358a0235d9639115c2fa492444b2808a0611294f619693c1112ca02281863e19093d1095de1a095844a11591465b7445778682561128456451d46a3358a021678d76451546b2808a0673c93d25b894ed115de1a335800a11596960eb975a5da8bf2515445778682565ac844a33584565d788ba3898e825da94562fc8bfa5d697562cac81669a445727f8a026a5444b112843610896b1112d6de11296a9095de1a51a82562ca84565a584365a24457115842e5b7546b51a8cd62808d7616a95010b2ca060b25503281924a53cd0f60bb917d51ade1a00283f64e5825651a914716785a24518a0653c93c74f195020bb914953cc5fa5d3514728194f24f082ea451556f5a996fe558c39e5a0550759a96d20e7969151ec0c20e454730e3838a2b180c256f546b5bf94675a0839e0ed96a65728e1f0308389111ce1e111543b1738f454e9c0c22b183914e5c9fe2809e066a590c3430939659783ba5a653970eb839e59c50c359896ee0e9968942ed65e10c96753b9c9fe280947a50e8b8251c400b77d80090d2c6d21b596d1095cee6095843a0d2425709596dd3b9d6365d784365bc400b00291c93abca064634aab468830a41945970bc82fa425400b002859651a8aa92f6ca061949175165c5962e1d6de1b697252acc65a19386424f94aab2808a061ae4a6700e8a611c2daba05346530be91dd165ca0228193962808a06165939a19c9465165ca02281863e19093a5149c67e19993f9128ca0228194f24f18672541400b14a800a186860e78043f302c9dfd0f4c66254f434b118961d095c43e589405719a866e502400b002805609581221379de637e9aba01a814e06d961d095c3fe5aa4057137800a7798dee38c860e0158a0228183fe07882565b084a6105843a1af96b1095c4a627f8a0228184161af9a965ac842a5a14057137800a7798dee38c82560d2841e015434b0489de637b8e320789dd227f8a025d784a6105841a6a59695095c00a1379de637b8e321838a0228186be105805707884a5002c4de77b800a183840e57995d237a8dee6be8e320d295de0f495f609595fa01596050f4ca0228186be1ae841611a8552784434b579892624a8a0224b8a06242834a57c86be10584a212982f20c291a10d2c41e095c6d6128412b2808a06195865218e9401015ca0228184162ca86be576842a57d400b77b84de27f8a020d2800a015805e0cf8dea37f8dee6be9abe3b98e3204a83d25818b26781960229b85261058bd22f68be62a9825657f43d30d2800a01584de77b805e0cf8dea6be8dee38c9abe1008129095c76a2b9412f2808d7904ac3122aa812e095812a78184a607196321c2961504aca02281973a5a780b20dd837e1548a1e0f485ca04a975d095ca0228183f25ce9636071825612785ce17286ca5c4975e16586b90fcc9fe2808b1a2b38bc62f98a6504bc9fe28096ae5b09e065af870a5a19a9611d96b258686ce071849d015c00a0d29dee0fc84de04b84120158aab10589fe28084466a58aaa586841a5854aab108842e5a144475b0842258d405701596c25ce95c258d812611181ae1b6849e6b28e362849e09111d636111969e01f8a022818aaa5e08a6e0d08dea37b9abe38c825617385ca5c4975e16581292aac0c2044879e5de81d242e405778180565af9632781973627f8a02111969a6a584762aa975a38b85ca6af8255015c9fe2808a6e0d08dea6af805656695a6562844609595961729a9611d95a9015cab229b834237b8e3201584a12acc9fe2008be607e8899015ca6e0d08dee38c80552aacb1a27f8a022b38bc62f984a2015c056129412f002834a77b84de1009606781960229b834237a9afa04b852714995da214c46e2ca45272ab837e02d95cd04bc9fe28084166a595da10b95cd002d5ee100800904ac6ba1b284a1015c6da58881d25cc400b1379dee0d295ee5b18e1e0028dea37e9abe3b888063688056149807a04a812e3878852299c4a607181f258b49eb2c383d5214ca662ac412f03589fe249890a1d587aa1ec88022fd889a06b849e03980ae1b6962104ac52601e8a7a5b1812e1d58aaa04a412f04b86f204b8e1e27f84a606b8ab227a8852219957a2d5956d2acc9fe200889504bce1e27f87da12981ae225812e27ad6ba22e962d04bc9fe218884a217956104ac5261d5870e1bc88a227487da38795c62c388ba0f483d604b812a27a84a643087ee3ab8eb63b78cbe2e38b862ac8821571d59a5af879e5ae84a6430c862430405700284de025880a2a487261d58aaa015400b137833e0028341015ce1e2a4809620287260158b0e37a9abe0f5811a05f8a6706b84a5015d6be29980552aaca6e2aa9d5a0d0558f2aa8ae5387c42610f9619299c786) (ReplayFast.packedGroup 6 0x8c859e005800a020833217283f6365434f3e78faa0bb900d0ccc3323358232167808200586e62e194550ccc23216a834e0cc845735a93950d3c072095898e2698d120ccc23216a8f1d020c00a08c80821b9834e16780c20e583321728536051c32600589aa268892e0d48512102822a05193c50d3c00a5e283ae5a94333005800a11a83f643040830cc8232167801600289aa24b834e0eb852a020966e115969514ac232167825600589aa24b966a5a484570c883521448536030822a0e584560f693c5020c232167801602084021158479085cace0e5408300280720cc834e0eb823216786ca0958016105852a0ca83da0fd90c257580c20e5961229181ba12a8e3638c8e4236a80821458bea0198e3d020d67a137854e599808230285c60148216131452b08c859e00584de11595da3c99685115c0c20e58ace121434f09584de59c97365d683f610285290ccc07208c859e005800a13784560cc90c203083962b383ba5e18a7617286e6182960201a96320d39d0638f460b1008485115c00a08c859e0cc84561b985c9115c232167825600585aa1bb8b864e5407308c859e095800a14e80725b4950659a812a115407314e80721b086092fad63e0e783ba590812a59546c314f892e26a851a08a853a08c85aa1678256005800a263890a1b986c235a8b86430832603090c60e5841228a8a4229183da3178f7a0144b8704a8bea12246c333d9455182c232167800a172d6820e783ba5a9812a5e2407314f851a14e823216a859e1b284de5b3964a5658a06171807204a968a15591524f982ee54a407359880725bb8a6e0d38df630e860514ad6be3c99601128c2ee417434b2fc9b350b2c5ca3d1840a57942330d282560028dca08c853614f8a0214a8d762808a065da96821ae85820b24233372834a0958a02281823214a8d765da86ba16886c2128423314e8dca0d28256002940a335823216f84a21b68b86160950508cc51a14e82561378a02281828e16886ba5c9964e59b970a08680721b682323718609502cdca0d2800a2808a0635d940a16886ba5da540b2808d7616f940a1609769502ca0235d95622808d765a94dcb0d282560028a0228196d25b786ba16085725a296ce502853a14f90c2598964a0e8821a56794ee01c84de2818cd63159db25b98a7a0d38df63728c3a08c860a0c182ea468540b14a94f54fed2f24f3c2ee44153c72918386014514f598959e0ef96ed431c07e030810e0e581666de4d977818d961208ac60e54eaf249890a2b18bf61ea8afd365c0c212046c31b6974d115c3ba5cd434b095834a115452b2698a02263844f51b8d11095c60e186825611384572808eae4c086724ae444f28086d653b43d30f494090c7c6725494257095852a2818a0218386ba186800a160831d112cdea10edabe22e431f2808d7655b42cb0e796a5095c25614a966d095c00a137852e1438532593970a5d88072302821a29d834e37a8db20c785525b783ba0e783b65d6969656a812b2b180770308395005c076183800a137852a14b850e14c801648d8a06115917d005ca0628086be095855204a966e5d8964e5c28a7601c8c0a08680160d3412b281812a0b2868219b93f90b2ca02281940a19a953d095ca0628086be0959cea73c812a54d425759b9762593970a29d8072302821a0d38dea36c831e0dc96961168f025d796b2114962501dc00a0b2844e01d82560e3838a10e8ac60309cde5404257112853a144807611382ca095800a2698a02281898e36586c21b985aa3448f1d365cd965a583ae10c841a5d6975e43196b1365ca02281842a73a9cf25a4968e171952d10ec43a1169de122fc2ee4474077113844a0b2825600293c6137898e242851214e85365e8914e51a96965d8964e5c283aa0eb8c0a08695aa5d69db25d4807622f8a72365514f2808a0645353c72808a060e3838a2b180c214e93c6453c6c2269898e16a86e6344914d4f1d46a540444f167844d453ca0654393ce0bb914d4e5ca0646990bb44782ee4db4f1f28186cf44991ae0bb9375113c6ce11385820158b851b3c5a2128ca06441918e0bb92f1113c44a24a892e144844e166444b0b2800a4e5844a54184a216785a21b3839e42e86da28193c51b3c00a0b284a2167844a2808a061af80565a544a300282ca11293962808a061b3839e5a784a21b08f1d128c2ca002844a1b3839e4e5969e1288f1f5a5843a51a46cf00282ca11295064e590ba59786ce128946a59b46cf1b38f1d128c6e6519444b112838e0e28ac603084a259c93a70f09591128c3ba0ed9471112c59e160805659b83ba0ed975a4e995a90b2c2ca2809dea5bf40572808a0604a844a01584a10b2c2ca5b4859e095800a27f8a025bc8bd24e585125b396fe1b98d6a5b785c673c9545116cace0e342cb002859e0b2958a5a296fe1b996de11694690b2d6fe1b996de11882c9565d6de451c6e65bf4257095800a451958a56596161679e16589842a51a5597095961d562d61e)) (q (ReplayFast.packedGroup 6 0x5accd123109a5d585cbaa58556af2978c615aaca2a71d55932918a5a32695915a7dcc62bc4bcb29186fa29486fe2f241930649d315a6ca2a73956972519c41573ccba57356930429d395a3d68259684ee5c7568b0289c595a1cb260fb567b2b896751c8ca921c8567731e8cbe19c9bb128bccfa6cd472f28b872d59cc53659ac09a0d956673258c8a69756637319b35597c38a0e380ca11c565735b86ed594c1420fb564f0c8832a104564b1e19ad1591c9466d256432a58365201c07a29e870e2018dfa0c4563f58a9d8958dc6926b6563331f8c7a514562f3248d5558aca322938b69502c9fa502545b74d9459589c7c22118b8223b8d25588c84676855ff35995fd04dc136060561f2a78365586cc7a734561721f883157fcbaa57f56132ec88313a6c9fe1ce8e99581c692580cd661bb55ff0d19d5e26d87ce2bb9c2557ec9522728c3257155ab56a8f5d57dc66e3dd55f32cd8a6157bcc2a57155e719c9c21577c8623dd55db1a782d9575ccb63dd55d31ce8be9573ce022768c2a33655c7216870669e8a09570ca9e31855bf20c883a1ce889d56acea270155a72168f75568c86276850db21690d9567c69a178559b19c9d5554bcf7a0ab54033d88ca14e8c64a18f952d2accab24e89401565c60230b8ce1564c6fa22a893d562d5262119309561cf960c2900d55bd3162b891e1558cfaa0be900d551c16605b805154fc96a08f9bf9549c8422169345543d0060be8fa52aac5962aa55072fe8bf6672422b09b8229540d9be1b69a0d53dc27603454ef21f820d51cc7062b89a412e7daaa1218bb22e787d537cc90e6e347431d080d1371c10a37c8dc54e8c63e4e8546f3308bae3578d4951acece32f85f612d94673df8e62179545722889d23b540ef3ff900201440eb3f48fce014400303a800203b4ca332888f232b543b3ce8ea23b3540b0ad9c7d4fdcc7e6c59d0d4f9c27603e82ad390c95a274870630c8e414f1cc9232184d14f0c9da1c18e714efc64218d92b54eec2864ecc6a20b753a726e82d14e8c63619093f50bfc2fe4e5c306425516b0eb9dcd454c2b6749514f2549bc5451c3264f145271938525431c27e0b450630ed9ddd3d1d16645a4f274ef8d1673b4ba72718ba539fccb639f4f1f2ae98cd3c6c28671143472808f190c4c3120d148d725988d53b3ccbe1909c1d1d2c83620c874a7604eaf3238c865f88f323544e9b2299b3939ccc2a390db462304753213873620740c7031877e1d44df32918a362bf8cea2bd48c725089d630a8df22314df71bd8a5a28d896a23695b60938c61372cc7a7554bcb2f2883933ac88e33a4c3b4ec8c3a3a698ba0ed97d9371c6f61be896e1ec4db340382f63e54d972d38189361ca0222a86fa302cc923024ceb1bd86fa042896e1ea4cdf21f86fe1be9c9d30ed3b25fc98d20e89931302c27a24f4c076a89d0d2fac7d220b4b1f76e8b6a2c78d492e9c9422824b8721d93a1299ccde25d8ce926aca0a3b38d21268c9626c29ba1111c4465aa96f2114961d24ac0962a48d85242cba62e78a611fdc66a4ee46c30bb9d45182c136733460702d9add090c24245345cb0098189024c09262d452b2a280920d844c7281917a115c2fa48543772b1838d0d5d0c246d42cb0ee91b5095c7f60dd42332a280860d841473688df9020cdba06840730ba9179005c2f64bc400b095800a08c85aa01c808214e851a05193c20908ac62a08af6005835609086ee0b28bfe083435756983b659a42cb28183560ed966e0b296650d5ca0656895aa0b2c5c64184017002808214e807205193c208c859e0908ac60e5802e0068a822bd8256005846a1048b562fd820e05f4147020853e24b89aa146822a14e807208c859e1b28256005800a137959e598914e5b3964a0e88a825a291462b18396006832608696d25b785c6051851630184c636c8e7218141477818485020c07208c825600586ca105800a13781465b480820d596de0fd82ca5aa435708c81464514083567966245383a25a280825bf414701c82320958016002845605184124f0824211a80821bb4147115807208c859e095801600289a624a898e24283220d48356144853630897a205195a60ea83c25a497362b185c9051c9aa263845614d890a5e8892e144822a24a89a630883560d4832201c82321678016105800a137852a1458146172c9fe249890a0e5803a2988b362d09b366c487b207f889262880120f09775145c3de0f693c6145452b1b283f614a83aa561959a50e95a114ad686576943a5a345172998395115c07208c859e00289a624a898e242840a4f083260908ac629f83962bd801a00e8eae2cd8b562989b1230885165e8424309095be0ed9671090c3ba4e940832b1834901cc23216a825601c8082269898e3c78456344408301c80825bd825608c85aa16780160028a02281898e2428cd65bf86e651596de2fc8be21828d0a30a83323de95b65e886f614d824243084120c980c20f680510ccd2a24b286664da4083) (ReplayFast.packedGroup 6 0x14286524fd82c6695946e24489324b8810a22387b61ea9c662bb9ce551bc5a251b573b69592ed5c4c14a07f56af3309711591c1320624eaf3308d5e2d18ead239d7a223989663734eaf3ab8d4d57bce6217a55572139555502ca926c453f719493f936dd2a21c1929933edd424de4c732368c725e846531948cfa36d8ae225682fa4de96764b353c331e9bb133ec2fa4db82fa1428db62b8875635793c24b3863e33e9a3616c86a6492848e6724cfb3578cc233e8b462bf53c314297f20b1956254385a26f7946d4e8c61a48540a725b824a0294ed30cb83261664db75fc8c5a0be9739336c94630c93f5327c65a4e84c5b0be93110fcc3aa0fc4c4b22197811f7cbb23c5450b14292fe14292f61f793c2312850a31692e23b292ba2518c2a2758cda3cf8ef23279ad64ba87c631e96164c04cdb32e89d6328ce023364c5b3b493c21428c4a2518c2a275810a25b8c5a4a4827a16882ae499822e6d28db63da9761316cc2a3164c4b1428ed24bb9a7a1f7888a312940a14293c24a492e2328926674d92b9328c9ce25496463ce8f4e3a88efe3289ad65e192e9312c4ba092824e56e98ba3128a825ab540b09e996216887de222850a4f08fde49991ca2738c2e31292e22999aa23cf4c4b25a89de22984ba1c4810a5de823e1ea892613681321f28c49328d2926c893011dcc73621087711f7d3c2328850a3b487de4b992ee502929230a810a316cc7e31647df3b48ca214292e614285a249992ee1f792b9502c9ce25492ee57b92e13b4d40a1429105328d3c25d5850a3b492e64998ca24bd5aa338097636d492b9328cc2e2738952328929231f9bca5cf8f3a21688463a892e24ba9b225d89301328c9ce2548ca23d38efe282885a6e692e1328c96a472827a6588c2e3f88fde2298ca23298a662b78c7a4b89302223810a3cd8a021ed87ae54f873e136871623397e204c96915d5d75669ec50a4bd467709a86766dc5757502850a4f091064b9895227385a259192923ce8f4e3a88efe6c88a0a4c0885a21192e25d892e95d4ca922a395b55bccc2e6f25647168824e47292926e89a962b78f364b855cf05d9201502c2ee4f053cf2588c7e71e453f12e853e56e53c314292f13b4c50a4f34ecb2b891c9316c96e27389527308e725cf822e1c0883e6e447df2288c2e27389521f748c36d58ae250047df6d595ce3d78f6e3bc940a3b48a0a1f788c1312c8861c4880d142d75608ac59608a96f23df8eca0ba82fa14282c6558950e4468c4a0939645312d6f23e08eea47785a24a99a964c4896e04293e60ab826e4859752223936d0f2c95a4f0422b5fc9a7a0be92a64de822a4d689462758c2a6f28f3e38090b64b3422b0be822a4cb826a1928c7e0b1950e558850a25a824e12e91de5eb93123168c4a6a58f3a392856e0dc924a2ee92ce17e8cba0f2422b08a864a0be9aa21b79aab17e92cd6a8c2fa0b18aaa4778e8e3ba9a964c4973b6e6936d08ac9da31f82c62aa82fa08a935a25193c27308e724c4822e1c0896e042936e37c972722387a908ac6da0b1950e5588aaa0be850a09391de12392164db924a2eb92ce25a826a1928c7e0ad8cba5c99b2e30984b25e8899e08a83ca3ce9a964c493e65ce5a972569c5d0f2c2b609a8e4a397856e17a836e0f2848169ed7f2168850968ad546082564708b96464d659bf30a90b5653ca3601458d32228209633c946729417f75c817d029c71a3de9d7276580a562dc48e478576b2109c61142c50a5da56472759645142c50a5d54a672b88ca1142d7f21428c2e0be8a665bc98b63e08eea3288ade165895a251935a4cb931262ec7120429d4d299c2fa299937962dc65a5864a675da82fa4dd8a660be92ce5f6dd364a9475b1d69c79299c2fa2998c661808c2e1b286224d692ce68c89d618f9b566808f7234e86a61608e9668a924a65384321b74a675fc98a21808c2e14297da165888a0be91de2998ca22b78ae24c4871204287ad299cf3e3808a65628c2fa4db57f30ba82fa44657db0be932d5e1c7c6585578305d82115ded5ba304ca8e3044dff3a08dfd5ddc9ce5cfc9525cf576f2eb96e1391c8f670c450b5da85960be82ea4b39376446863e17e8cba2768c2e5658f6a3dc8e463ba8e961948ca21b78ae20ee8ade4db9312142822e3cd4d8f2368d8e5e8576b0be92795d8c88e2ea9a915d7d1ba12690715bbc8f65bb57570be93755d4c10a55182115ced5465a457372119bcd0c7c67e0c756e71f096e5230c94627488c15cccc966fd572b1b783ba328572731f85fa42d8f5e3da8f723928eea3a5856e32883ae1b757133579b9d51bccc2357946e1ac8d4d5c3cc7e74b570b27690b5314d9ea62b84ee6404c473148c462984af333e8af15bdcb2e1f556f31969c055bbceea70c56e72128821136c6fa13656b333296b136acdaa3664caf3ba8eaa32b9c4e1db56e332486a635656d332486a672b56cf3248d495b1c7c251556c330a8ce15afcc8e35656bb3539b5e35656b71a99b7d)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa918d139c3f608c44e3139951e54884fe138989913ad07649e82f646044e713a84e663e84f663644e7139850263844eb61e987e13a9885548d51e62584f2629551f14184fa13b99d9546cc0e306854d164c59204a41470188146039551304988ba0688dbe38847ab25b84da01480fa1ea54271a785e14f9c87e6ea53db0ae82d105ac2760b440a7042896e277871212e888602987aa08f84da05a9c15457c6e216d43a30e883b664e4c4b312915e62284e6639515f13e84e26274c4b63f98aa13b99dd1ecd80e1d99a11096c01a00c825a4f9444716a952a509810a31284464f69ada05b91de371953a08b951a16995125478c7e25b825a00c87b222c829a5479cc2548915e2d49aa154ad4260428c4a4cb9ada11193da371953a08b9426169952954ec10a25b93e60ab826e551552b54a937254e9cda4d6552b05b9d9e4dc969a54a9cd6550569b4a991a233693595a1c5fe4b554f75a184111ecc3965a687b1509d3da371942609b827655196924df89520428c4a11193da371942609d826e551942e084883e5a4827a2828ef63ba935e25492aa2e585aa49f542f27189ca4ca47b305583962b187b1509c10a25b84460ab822e16985aa6e68c4a4df927e4aa9332735935d4fcc5fe49f53db111810a312896e28e8a4a009804a6c485aa4f6825a0ab53db042896e24d9d525c98af5451cc7e32744476e684460c883262928a3a0428af630e8fad111cdc611147433f68fd21988fa9051c1460c44447042953e2298c4a25b9ada05b816655184da4f9827609385a66b493da18588d62789a7a6c691462d484024fc84461d053f34fc9aa246e53f3597838e2908ac613482425c0942d111d65e1168445451c6160429546504816e05984da6e694f64518cca3448b3e1008d621b98bc612153db042953e6b6954616993e60939aea4f693f250992a64dd927a74d92cd509db9a6b392a9288c95228853f304294254f6daea042953e6b6954625b93e6093816e05984da09d85a62298c4a4fc9ade4f6542720f820d504c87a08353f3169810a74593db0839b9a20f91a250494262549da23bd8eea4fc96f24f65aeb6e6937d1d0c27604287416b7ca0659794f56b6c10a07f5ad36bc83662a287b16b3d38231f977630b927d6b2cc2e5dd5aa34f496635988c3969ec10a25b87aa1ec888e2bd8ac653d43cf0f39ace0de551731e8c7e5455a373db8efe2e959e33da8eea633594f0c8994e0d958bb66e995a0eb83aa0e79a366059902615c0862a2836533ccd0e33c552f25a824a54b583730584cd60ac17208458270ad826a19882cd59accc23578339152c54a59a578702b805a06c80e55dec96a6da44670dc84655d8c3ba776575702d842e0df56b70308115594cc8215b564327c89ca71a4c6f22988ae31b56271b2850919dcc7e19d55d324d82d1260c9820b355cf09c82dd55fc7661bc555713284ce00c8a420e64c9f2549d092accc9e2ac50371a69035554c94255f53e725b93e5431c2ba4314b2f2cb9651145c326145554f22999e1214c9e272243e721483e50a0c27e0a0554b3249c8d54cdc4a35554ff1fe8c0153ed6421044ce732d8ce5539d8360769855518c8b222b84d14fdd55655350373599ca9361c87a5744aef2bb8d851a0c6827014ecb2739b55361caea298486f2ea886d352c9ce1a14caf22b8c6932ac7c620c4b9730c9bc921bc7c621b49d327f9b651c7c71e236486b1f1886a71b47df324869235547bf3448b4631a46531ce87dd142c7be142865263492f51efc50a19495cd142c50a19492f11d1c92209d98291ccc74624f450b19492e61ef850a274865257e92ed142c6524b9895227289d22168a0a4fd865214287323bd8eea25a89e21d589524a49bca3099c891efc6521ef92651ccc6524b989ca19493f6274850a1cc930231e885a2548a0a3bd8eea3b28ca91ccc9e225a827a2298a023248d8624f873232b92e6254885a2728a0a2e58ef532bccc225a89e21d58ae240d946235798267224b9725a8cad274c6524bc8b9635286524b986524bd93f6042896e194930227492b9453c9ca58949d331e89ca254959a2749675352c6524b84b9719492f219493f62e5810a4b84b972e586524b94b971ef8b9619492f52e5cb9615485b12e5c50a25486522e594fe4a4850a357895233093f61948c925ad8d4a5ab8b7a53e896e6e5822e54c89ca25488464538a0a5398eee0669d0154cc6524ba54fb27294fa5d5954953fcd5e2728cc254c8c925ad8d4a5ab94fe2de95525d5c19a21188263be8a092e5c50a4fd86520b1929254f896a27888a63578cc22808c923618d4a35396ae2e585723cc80420b09d113cccb466f897d63cc47bf19487be4bc573b2b8946f32f93c11efc7be25693f619494564b9885a7688ef63ba9a96472545716892911efc6524bd850a19493f65ce894651b930231e87bd274cade2119cb24ba47bf5ce89fa4b885a24b992f24ae929227482b632f959a6eb88463df92ea51587be706546f) (ReplayFast.packedGroup 6 0x7314b9304082112e3cb8e2878b91521c9e256d547f2d295f1150ce82389435b02685420d651432739a36726513f09384b940ed03a1a5924d44ec30242451375f9913307297a940ed03a1a5923140ed1321a5924a40e868e1a5869e16a86324968cbe44d925241c89527078f8a3bf8b4e568923d44dd22e6eb8f7e38092524958eca48a513340e8696492905343d830241c50430c090f540ed03a1b88696494869644c92561a5904243d869644c89524148c7e18c91367018f823ba8ca630989ce32d8f7620f93c22b78e5261f86e6099856e15a924e491923246e8c022b883a60eb8b1a48e99b263595ba1738a962dd83f665b51371a5869e496513341490421a5869e18c86e6494895231f924e2d190f648c925a46e826632f9bae4f08f822b88e5248e856e0ec83a60eb8b5263597f60408361414c68e1a5922d410c69648c869e18c869640e925a49491ba32f89524f08ae24939b9a48e503b1a59249156c55a40e869647c503b156855247c8fa32819dc67458fa226c82be245893a0558a3e2b383ea1214fa3771847a12282be6b1455b3e891b615484161569ace40e9041413cd6648650430dc992e10582da61182be1088f2e646503b19791fd156d1b615686321a7903a44c94c20998f2a3948f827009b5140ec69e489863246d83721568c826eb8f82394856e099914210591b60dc8c8218c9bae3e08e5215b825e6ca8f2e158855a09984b23ba869e1548a066a5913644f9b5261f913a229896659786e63ae4fa315691b63e882664138c7e411903a0dc947e18c869e15b9052738904151fd04640e91b60ca83260cb904264f8eba1ba9b25411c32a0c9869611e4ebb0dc865e650992265685ce1b89951156d4866e69b7216a91b609c9d1651f83724878c7e5218552281948a411904252594ba4f99a9625694be3ce8f4e27c8736392948e156961a5308d661a79d1e3ae455b410855218c9b2e1569ace5308eda35996a1523d042154856218c9b2e6999ace53084ca3599941522d48a0dc865e52c84b652354b3526895a39d94b252acd661a79ad1523c5623928f3a6a59205522cae253294ba4519499521c5aa46d82727459b7251f83723359b2a3cb8552521948a6ee821e5239942648862a65485ce47f548f09c9d1651f9b2a3cb86e61ba91fe6c9993d522cb02533991e65786e6655841e64c548709c9d166dc8cd615483266b3838e0e295561b986e228a96aa006836260494a951fd48a521948e451947d6dcd2225099b536d492226dacb4e4865b672229ba96d7dbae47f5b534879b5248591fa489920a25493ba0a18c7a27291f247f8cbe19b8a9e3dd920e21692066d5c2d226e9ba56d4d216486922647f920a272895231f9bae32f86663e08f763948846216920e4819ba619489ba47c91b60b48372097856d569c9ca56954e33e18ebe5da4f7b3208c7e538428b0a28f7a0435b4b09388e16d1c6ae573546b19394695c3cc265de47eb2518c2a5c34773210877203587e90dadd960da5b3b1e7889d6cddc963005b330998f296cbc67a199948558bc30241b557f0bd906d552c06255f4ba31a4962e2e895496c9c372197991a173994564fc37264f5b170c190f16c2c5821165afb0c1920156cc69e40d95b26bac9be70e5adf6c985616b6c38e1168c8e6a05ad30b782da24e89be7465acf0e3838a291801a1ee593f197993d6adca422bf50ab18d90a96a8c9e23309d6d2dbca7e2f78b6d6a3c50e1335a7b0678dbe38347ff1ff9649676ca8670f58fb25a95b5638c0be0a7810d636c08a72158a741d8c2e42857133c689be70d47eb5c487e9348ccbe348589b32f93fd625dbc23c158872548c7a26189723dd587f254987b30a8c7a6fc58331ee9d723de81fd54cdd2a54c576709c9d15378c6564534a9f2728846378454b2a7854955fca6a55f572731e8d255bbcae231e8a215afc38e11696bd5a5ca7e2da542b1ab8d5a26d89be20e89360b853e331e93e1507c9d630a9b31506cd665b4422b3358229119c49211953e330c96954f5d41a4f544d722b84d53d7c2720b44e6732e8c2e18084b631f8e6625e95966d68f5e23d9c0d399cc7e1799b2e5bb8e654f7d41a4f753d74f593e1506d41e50a8c36506541f30b8c3250757036ad815d06dc1c206d979d4f5cc2a4f54c0b2808c095bcc3260ca84815a6d7a607598311d1c26e1d14abf2af9a8e2c04a2f3308a2d2e6cb9a71b564303c810a0a79c8102ed65e16380b9550cb820659c2a346553b3ad8ea260788fa346552b1a586ed519cae22138a213b0ccbe19984b65199bad3aed766597995939bc6e21ba99b9378cb821f088ee77049830ce890726f8f190e4c9fa3ae8ec22418de226040cf0338391338ccba39b8ce1548c3723a18e4a158551f3de8c7151bc2860b84e7719b946d2e2c84676896423bb4a2739d8a252adcb022a0857a1468c162bd9cc62598c692aac9161638155140ce822e241570558396032893d13fcab60e78605005c4fe165801642044ff)) (q (ReplayFast.packedGroup 6 0xbb85ba26f8f1a3ea8fa64698cc23598ba25818b4a18a45cf33085ce44989ae17b49fb0bb91ad26bd37633089be0bb8f1a46b463f0c090a117bc5ba173ccc24b682f24bf863e33389be32c948e46b89ae18c8692350869a13392b2495938a12d82b674c9d0e4548e4e17c8e6217b845210885cd26bc2f233092fe26b89be52391ae18f8cb2169938a4b692b245485f21bb49af33089be0bc92fe52391ae18f8cce26b899a2808d2a4e2937625485a64e289fa4b684ce4ac826a19884b63368c7e74397064d98e5625a8d8e0a697b63b6463f33092850bcccc20bc863e4a15443510927918fc2f218f89be49e8f5e510c2fa460463f51089be3c682f24a0822a46042f31b282f226f8f1a16c42f30bc863e56c918918fc63e0bc860233086ca18895c234c95f20be91aa45191861a9946e45f55c318f82f233086ca1888cce57095f34dc95c708a91a1570c6020be91aa30b8eca6808f6a3dc95c23ba8e9645d972a63a55b746282fa4b3464b6d082ad18fc9be1928f1a18f86ca25f55a347f863a47c463f0bc863e56895b308a92d5363c96a363463f18f95a326f864a3c682f218086ca1b595a230b91a9568ccc218899ae3308622333899a3198c625708a9a2a088b625a8d8e0a899a65f998ca66787660ef8805192c6320bc860233086ca1888cce26f84ce19295a242a94426ff9185568d5a21929189568c6321b289be0b8827216d464b192863e4a342f333094c21b2862233392da0bc84ce4ac863612d99d634c99dd34bce5e3a142f333082f25308cc24b6925618e86ca188946e34b8d3267f985e10f9999566c30a428546f6818582350995268b845e61a42f333091ea1a982f233089be4b694c21b2862251b91ae18f858f651999a0e783ae0ea98ea67e98565ff42f31a98cc21b289be16382e246b82f214293890bcccc226f86a616382e246b82f242854c317d92d94ebc5fa49844d722c84d51fdd3ae1fd94c1564c43e12955876ae81e205855632d39209557d1fa489867e45e5557021953b0fd836111bc46e51e4aaf0eb8aad544cbe2486439b2b384760e649eb10989e9533c5fa4b44aaf2ab9755502c08a50244af12b94cb0c1800110cca7e2fd9b1d0fcc4320fc4a8f14c8a8d121c5821214e0f02b81c60394a8f3418a8d31bce0e36f81a12a3ca8e31b54bf219955d1afc6b25b386bd077c05a07780e5174cc8a17454bb4bc82ff0bf911a0c2905d3a9c75e01e4aab24e8aa939cc45254441ef2758e7101ec07a3a941d707b81d552ccd6656c541303d941152ac9ca52c549711d9b092dbcb1a2db4b9b15c9a8d1f3c7ce2e6542b02196b52f2cbca00a40931028091050c1425bd4cdf337802939cc94639c485325a88514fec96269f4b972518b950c7c65a0c740cb737839a0329b0d4f3c27265887b9438c6e20b74ea729e8ea60c442571ad903a1b1400700380060959a5140bc09624a880a75e9c85147c51e0899aa53fed36e3fcd11e0c0909913dc4ee13d990d1c7c9de1c74feb62c98893f0c8464384fb33cb82be0b64dd725b81060ab41d707a81d660e4dc76948a0e5d54db31b89a65349c5066744d1b46f8372497497f25f97f24fe497f46390ea0c191a123eca326fb48f32f0942923bccc23578d511e9c6f63098c2e30a8fca52290010e4c50a005402b00a8fd90d3cb821958d2503bc656507404f21189ca23c88fa2828efa607404727287c223b953a3468eee23c8a0900ad01e405900e37583923e780ee3fe802a0c08f9500ecc7a371402b3e7802a013804600e834e31d8c7e31e80ea40b86923598d4e26f8f1a525434f25f8fea36c8fc20d3888e25486f600a804e1be804600e93ce4ee9d1652a80ea245902e19987a62b793c136cc6f625f8fea22389521be834e52a902e3718e7619b88462b78ff21e98b4e259902661e900125fc84e2888ae23ec439303b8ffa36c8cea40389523fa8736213839240b8c7a25f8fc2375959a5d98fa9375c9ca27394b925fcc7a32f8dc62e089726bb439333a8fea254802a013804600e85a603a8c7e0e4874309c869e0b7439300a804e011803a03a8a463ea87420e4819a3f08bae1a68396122439309a873627c98260e48dd625f9dbd371c95232f95f536ccdb203b94aa09c8a0600a8a4628d803a16a85a60d995920e5896e0aa8afe371548f1a79bfd4f3ccbe32e902e5099025371cc3a3ec4c0b67899bd03bc0ee30293ce3718f9d4f3d48e3f84c0b5618fe103bc0ee4054a5309993cd208c64250740ef3fa900e3028ffa3f8901e558894e5888eee3a88ece40b8eb65da8b7a3bd8eea3bc8e0200a8a520138046291803a5c480ea6f280ee4099bb60fb88223f040ef30986f600a804e011803a3b28c2a0c18fca03b948a3e754bb3fc8b4e4094c0b3fc8b563ee48ab22a86fa25a8c09208c39a21087c21cd976a208845e10f845264454b325095c5525c2ee3ea45cf66a85ce6644db336c8fa9523c30640348db25a88d9522c96a6d2499326b89a624f498f2638992) (ReplayFast.packedGroup 6 0x9c90e1084cf5621f820a083807e00bc0363f180ea3e6902a72f8fd5008c3223128fc5006c37635a842a00686ee0088bf60d58212169944636c8b462bf8b5216a9afe2d3863246d93d200b82c2604835d0ddc42a0088bf60d5821236c8b462bf8a422d48b4e16985aa134402f2d18b523408cee00b9cf50d5c02210a801a36c8b462bf8ac22909bda2d38d6a16a80fe0a8829e0aa898e2648c721ef40232d4842a35a85aa6bf80220d599d264382ca69243570088d6a0068b5210a85aa6bf8db21698b4e46d86ee18c82c20d5835f529949e526949221689ca2b8835b31f8a210d5cd6a10a85aa36c801a16986ee18c8b4e2d49afe00882c246d981230c821e13398823318ae253142c346d94d652b94b653494da2729812156894e21684b24ed8a0a09a8eee392856a1588f7a0dc959e47c40232d4842a16a9afe2d18b4e36c8d0233b80222908c6a00c82c209091b50b0c02e07f403325a82a2547402f25a88a675c9645008c02235a842a16a801a2d49afe2f985a60e68209008ccee3408b5210a8d6a16a9afe2cc8b462d385a6300887e00a80220ca83ea0508a6200b813e22b83960d589c1008c0222d48cd66d48d6a008842a00685a62d485aa6bf86ee1b184820e580f20e681fd008cd6a7648b3210a801a35a8cde50986ee2808b463408b4e36c85aa0089a82244893a24789326f79db601087d60b08d3d008c5a61bb80320d682a20aa80225478cad0d6cbe608340333518c0e32640230aa9641006c01a1858d6a10a86e2169829a0a885e20d691b60b7955e6058e6e0ed9901006c42a1698b4e36c861610a8d6a11085aa6bf8032172939e006802246d835e0f886e21788fb25d982726ca838a6d08c3900cc61610a8d6a16a9afe2d38db246d835e0f883761b8946213384ca36585e2290803200f82260e598ba43087f633c8b9e47c43e31858b4e2cc8dc235a88521c8949e528949a51c94ad0ddcd6a10a8db20d7861611085aa6bf8b321b885e23148fb25d98272699855a6ca83e2350903e6d0847d0d7c5aa185835e1b885e20dd91f63ec84ce28c9ab53ecd55e31443775d98fb215683765204db36e6842b2d48429365cdb21324d4338781fd11fc21230e8be611f8d41008c4ca00f802236543a740b87ad006c01a00b81890e6d1b6512944e67283a60ef993a0e697f5513c3ba0ed839e60b839a657544b64298d60f083ae5f398be0e6c1fa03086ee0e68c01134d39e134543324389122b6516765f843e61244431bf943110ad16650f4377105837610a996e64e844266e442b10a995a107992110ac41a10a9985511c12a083482b1be86fe20a802950fc81a24054372119199331c9e23318c4234454331be8fca00a490b2ec802a24245cb01085c94ffc9f25b1539f00f802206251674598b521a3890145bd11646782ee4d6516735a86ee1859b4e3359b522404f473d191b13f2c87e20b4f470bb91290dac96a0da4f2f3cb8f1b04f82d10dac9e26a6836a5214e6b7318afd393c1f207194e5376ca7e5a74d8f2509899350cd4250c9436199943d350cd4219b865e5144d43512867a5174cd345d91de47982c633582fa0bb8cd277c91c934ad1de0be91c9334ccd246f91c6470914647a4cd3511944e51d945a4e7417326e899e05c8872203808a0804ccf30a94a932cc64e4ff4ca30c2906d2f4c48e1b74ba329b83be6944a674b9932e0c1910d26dca0227f8bd126bcb665024587161893d262c02a2f39d622f1494b3d19166250894a45b49073338cd22ee9d69206c55a47e45db68185da67747df0c9832a11f45cf12d85cd176c5da66045cf19783726b742f357b8e4d098c5ce09882f21f7926244092ce4b5881a169928d206c95230b89ce32c9bca3288f3d1f7c2f21738cce26f89061f784ce26b948e2e8881a46192ae0bd8c2e3b2907a3da8eea47e84464a58a66470481b27389ee17f89b632c84b645191aa4df82b619885e60bd8e6a4278c3e60996164d3819a494869a2eb99e65c1881a2624ba34dc97da4684a830bd907926bc7de1738906098911a43f914644847df0bc826226f86923c689ae43a911e359941a1f790f62ea866a444819a61c49af16982f1241c2f209890fa24182f24a0927e46f89be09890fa5238a8226b92292a0c2f23f18fca49e85ce31f8d663348cb2266869a2eb9cae75a86ee244975217c927630a8f5926bd282460867639284ea47d8f3a1119a9649a4907169925d0bcc2f226f85ce4ae92664be92f245192923c6862b0e4918d17bc2ee46142cf0c0907d098c26217b9279098c62a24185ee1738cce330937246892ce0989d364a989ae5aa8c622a082ce4db48270b990950b3d2ce0ad900e4018cce359941a1f7924a2de8baa19a934606682ce3768ebe4859b3620f88262d5932d26bc90617b85ce4b393724689d364a9869230b936e359941a1f7924a2ea866a4d1819a61b490717b82f24bc45ef0a385ce0bc89be17b92fa4ae926645192923c6897d18ac9060a385b917bc28e))) (q (ReplayFast.packedGroup 3 0x23c87e110835600882d226e9ba600d81160834023084844221f82720d782d20b78bb226e8bd63f2808e0d580220068f5608382a240e83220c98a5e28e832e1b98c6213890564168eba40c40232ea94ee0a8832e3ed8b5235d8021023c0fe65882020238df1084c44221f837608483560f8c20e01f82090ddcbaa0d7421321f820a084837624d828609c8fca26e915e0b6439b0c18f990ddc2d20b789ba18786326e98176406900640a8fd63fb8fe631e895232f95a5084c44221f820e082807e0d5835e2ea82110d7c87e20c8f1626e95d10d5c0520a082c34e99d49084c212) (ReplayFast.packedGroup 0 0x8c87e0f8835e2ea8022110887e0d5808e0a1802d))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,1803342973515876875),(2,58550957),(4,14317174956040),(5,50412688),(6,34020360849),(8,4348765596692325002),(10,105667),(12,7755226541011593),(14,2292092597885236783),(17,2292128676281622093),(19,8192407150157),(21,29980974143),(28,23126901273),(29,30917873289),(30,5232362016805),(32,7010348564458771462),(36,84621),(41,7508385767961233),(46,4006810750383381671),(49,15833180768905),(50,2273100447004600392871),(51,30922333351),(55,3027142627266276905497),(58,6413607321012278),(59,2292234983697578031),(74,31320526473),(75,34556985024),(76,8811378329066123),(77,7189454645172868),(78,4476745896717849),(80,27702433451),(81,1299467168106156550),(84,1804118820294498826),(85,4439649723683007655),(90,21381067399),(92,14252487025285),(94,11841665309322),(95,3970782161124006538),(97,27425579149),(99,4511425704497862283),(100,2181821884297657873),(109,9638992945679),(117,27953996297),(119,4758656093816885766),(123,8606205913668),(133,32125832838),(135,24474904213),(138,16808968735),(140,31317904009),(144,15972892217385),(149,17480430476334),(150,14595554095751),(152,66975412),(160,3754291408358157956),(162,595841901650061528238465161),(176,14321475988615),(178,23112999461),(179,19352810521),(180,41759894),(181,25543126155),(182,49888922),(183,49888918),(184,25543128214),(188,5606774698519843866),(191,39919681),(196,39209685029),(198,20075359522853),(199,13218600484383),(204,17483249002559),(205,87693),(206,17626477194911),(207,20073077033476),(208,20079522631717),(209,17555867407561),(210,67490534),(211,13449173369913903),(214,4264468891607095),(215,16593392058001),(216,30646815364),(217,30648912516),(218,8916307591383705),(221,17555867385489),(222,10351222040580135),(223,10351220965264902),(226,24473325190),(227,30917876903),(228,25811284511),(229,30917873286),(230,21917385281),(232,17614476954121),(233,8177095005510280),(242,4406377427802697),(243,941830685995707682314),(244,4582423495455047223),(245,20492643227146),(248,54600325),(249,2337826603062436910759),(251,31452649098),(252,20218437193225),(254,26944623628304),(257,96933),(266,17418424758417),(268,61186727),(270,52239816207),(272,63276689),(273,13838564274833),(274,39354914319),(275,2347302953074164857005),(277,45122079),(278,32125836455),(281,2787442124183145030158),(283,16454869929609),(284,8142874722520726),(289,16379843269799),(296,10464713260560),(299,2808664318248837193737),(302,28642218644),(304,20486200776205),(305,58546241),(306,24474904210),(307,32528492723),(309,55404723),(310,7085755747341444),(312,8597929985124405),(313,31317641865),(314,24200683572),(317,9023988832691733),(319,3908837800419343),(320,14327681555930158),(322,25807876639),(325,1144918902468562336425092),(327,32932980379),(328,9024755789545110),(329,13215379258935),(330,31317904013),(335,28642218677),(336,188203),(338,64309909),(342,13285986214455),(344,21311373730854),(345,45166623),(350,64317079),(353,4439367835580989111),(355,3429362770556516393),(356,33212944009),(357,37782047),(370,27425588877),(371,1126334332071501910554),(372,4457805617201508002),(373,4439755827360402070),(374,4618383992321243195),(376,34291942078),(379,12528176622617),(385,3592178586361871),(386,45700749),(394,25811284544),(395,17350243215509),(399,17336668045849),(402,1021823418201088482419338),(404,16589229743761),(413,10915477798539807),(416,13449174320438815),(417,13378805574973500),(431,4620498492505021598),(432,20438893087),(435,33864364156),(444,11406618723912196),(450,27833538974724),(451,11406619797654020),(455,14872049166469),(456,28507738309),(457,15695473642116),(458,15696547383940),(459,63035113),(460,4439684908055109270),(464,34276195993),(465,1182643179314186465122948),(466,4294759445663655044),(468,11759152459977801),(470,293118248518866041833818646),(476,1570853553671614621848132),(477,5912387943879447048),(489,13420866105973),(490,984109663875323186975876),(491,15970888681608),(492,4618595092899598908),(494,13357122403972),(499,16592989691593),(501,16108059989642),(503,31993716387),(506,4406373938133047),(508,142093),(511,16039741299332),(513,5782117830693),(518,13287331806865),(519,11759150178276422),(520,2292234983697578043),(521,19352534553),(522,62496963),(523,27971654854),(524,31998451402),(525,31998451398),(526,31998186694),(538,31998188233),(539,34288803533),(554,17552106155673),(558,40026002959),(559,32252150303),(560,1155105334545661848105),(561,2256100635178203156),(565,34017225417),(566,15146924716692),(567,17418832654996),(568,16796599290004),(569,8600133716494996),(571,17557486951614),(572,17556538482335),(574,63824105),(576,45169816),(577,2365785760026263641762),(578,8531211577286306),(586,55675533),(594,55652441),(607,50412696),(608,34426678943),(610,1211143742593697291271330),(612,17281662946454),(616,4476744286105113),(618,1173569882257803485246),(619,17414533503625),(621,32275021486),(628,8811239547181722),(634,20493315102218),(638,17338547094041),(642,24202299093072),(645,14037734197265),(646,26328300025904),(648,4265431905122384),(649,3736558609911311),(651,17626478010601),(660,2183407864999603737),(665,27430826060),(672,12526297574431),(675,64333501),(679,2292127780511710255),(682,15835331120791),(683,20217631886863),(684,17479216169535),(685,8636695167214771),(687,4331669505022986902),(699,4367979984651125922),(700,4620675245452675272),(704,63034056),(705,16519559434782),(711,4620675383698770124),(714,6597182546201040399),(715,53304491),(718,8918307175761058),(726,24474873907),(731,33885639340),(737,8495405637407428),(738,2201175560589974042),(739,25168269057070),(740,14320667007109),(741,25854785908277),(742,32530856627),(744,20080189772292),(745,47270111824),(749,2365785724841891552930),(750,4602202692570930850),(754,34154317486),(756,11263474171665961),(757,32123737738),(758,58491432),(762,27971652747),(769,13272831267465759),(770,2256065243976598075),(772,33888791220),(776,17212950832818),(782,15965241806889),(783,219935),(785,4566279105339288226),(786,9020142450190389),(790,26862453279),(793,33887201460),(795,5316995104567464966),(796,3970782161138690180),(807,4406377430939189),(808,23123247681),(810,31998451405),(812,1173569424516829970999),(817,17626206939836),(818,8918925657080994),(819,4406374609230409),(820,24469109288),(822,4263158111562271),(823,34288797329),(824,1155014416064855172122),(825,26130479626300),(826,16588422853265),(830,4579921135434230303),(834,41496696),(838,12531117612583),(839,26267917806654),(840,26267914632251),(841,9023973933206037),(842,50352159),(843,164667),(850,13378805574976060),(851,17626477227198),(852,17626477223102),(853,17626476174526),(854,17557085609150),(864,7009925527627107332),(865,27835835019),(866,196477),(867,1173118888150117676599),(868,2292234781706976316),(871,203529),(872,207625),(874,137993),(877,7473130102884918),(878,199439),(879,207631),(881,2716933309988328447492),(882,1173551410118320487483),(883,27432946341),(884,215833),(885,13833189533829),(886,4331668885742391446),(887,2898338761752727808538),(888,2291987043023356463),(891,201509),(893,17346891974297),(895,188197),(896,213885),(898,203559),(899,4758337853920645636),(900,217897),(901,1803695023394660356),(902,8177645703238280),(903,24473325193),(906,217903),(911,18423400372740),(912,4265429349732917),(913,50497644567),(914,211767),(915,14312454496777),(916,215863),(918,196407),(919,211771),(920,213819),(921,2256061597810978357),(922,4205392174315573398),(923,25953598512),(924,3910831196610054),(925,4476744293709359),(926,26267917774367),(927,26267918565943),(928,208751),(933,222017),(934,16933634019990),(935,203589),(936,211839),(937,3699935565598757),(938,215881),(939,8989433307692194),(940,213837),(941,211791),(943,217935),(944,4472546357176858),(946,13378667594151477),(947,26267917517371),(948,16930540701334),(949,7516303143849202714),(950,7732335187937758230),(951,7444245549811274778),(952,199535),(953,16522650639912),(954,215929),(958,181071),(959,220001),(960,24473327271),(963,203625),(966,22992989323),(967,122601),(969,12530340134463),(970,10915890115400214),(971,11980319309462),(972,2356526008107134444706),(973,8495403609958545),(976,3754291412117044868),(977,17475993402465),(981,50687647),(982,2256100638004920892),(983,41759897),(984,195449),(985,4439367835568378503),(989,1173570163732780195902),(1000,6803664987314335),(1008,4330713531571018256),(1018,4620282295089391124),(1020,32252174433),(1022,62992528),(1035,8177094602594952),(1037,17557084275375),(1038,25954172462),(1040,11977615498257),(1041,25949980319),(1043,34560901804),(1044,11977627845166),(1048,20079521843721),(1066,1755833661215256374837),(1067,23126917649),(1069,13378666921755195),(1070,62992415),(1071,5496927571111316484),(1072,15972892756009),(1073,81555),(1076,6696314800198183),(1078,4330502425338485264),(1099,12390737668121),(1100,6624015867453960),(1101,12937530974728),(1102,14587881891865),(1103,14664815962777),(1104,4404723729856053),(1105,4406374602403381),(1107,2291987043023354927),(1108,2202018058281445919),(1113,4294053197586390570),(1114,7222131957775),(1115,28495654996),(1253,19344405008),(1255,27425580685),(1256,34006723168),(1257,53296790),(1258,21244199482),(1259,12386300099124),(1260,24607800982),(1262,48062111),(1263,17479191789115),(1264,4476815299096638),(1265,17556665624210),(1267,3843905729190507153),(1268,15346766516265),(1269,4547099902016285214),(1270,41757843),(1271,4547099902016023070),(1272,4476742682307092),(1273,4348766559171064465),(1276,16516866406971),(1277,4330717392616596032),(1278,13237930111298073),(1279,14680278366460442),(1280,51168733288),(1282,28507736713),(1284,27835835015),(1286,17555863727791),(1287,4477021452532796),(1288,25915983165488),(1289,34291942047),(1290,13766353039497),(1291,28507685469),(1292,16386434642598),(1293,7258851368016414),(1294,25924320133691),(1295,13287331803281),(1296,24200643124),(1301,13218473082934),(1305,2183900653711823401),(1306,2292090394426239514),(1310,30915776137),(1311,8531210360412834),(1313,17418833472196),(1314,16796192172697),(1315,17549412349081),(1317,62750375),(1322,7984500742729),(1324,17555863723679),(1326,25809723488),(1327,4330647011117537297),(1328,17333968206389),(1330,4759219047132831753),(1331,32245056061),(1335,25544123439),(1336,26334344288841),(1338,6414430459685935),(1340,11978435248686),(1341,6626642404382858),(1342,6627054722816132),(1343,9023792653376197),(1344,8176268602280001),(1345,32401313840),(1347,42810433),(1348,67493548),(1349,8949361646300724),(1350,8707264019253396),(1352,11298451443179049),(1353,27670125129),(1354,17618139438751),(1355,15146913442949),(1356,17626474061502),(1358,30646553220),(1359,28628559496),(1360,1173570162562800573969),(1361,3500891359399975558),(1362,22279223282185),(1363,2309849961116699009165),(1364,23380216818196),(1365,30646553225),(1367,17479219887167),(1368,34020350028),(1369,8458432946422353),(1371,32264745577),(1375,23123247647),(1377,27841601477124),(1378,14183081222733),(1379,12674015933009960),(1380,10703683564085263),(1381,6849877880154915381),(1382,17336668045889),(1383,34291942063),(1384,23399006783),(1386,26199199117886),(1387,62771912),(1389,41452090),(1390,32805067465),(1391,8460632373433488),(1393,10874486308929),(1395,49888921),(1397,1173624206928308641854),(1398,34276195994),(1399,600867923831183459515409),(1401,26267917514271),(1406,4263986240721461),(1407,4602165305551717026),(1408,17555863731388),(1410,34560663617),(1412,16589365548207),(1414,4477021453319221),(1415,32930613892),(1416,24202298039885),(1417,19493323295),(1418,33886691532),(1419,23123247641),(1420,17479206497832),(1421,17626477200055),(1423,17350254500020),(1426,16039743163012),(1427,25278367372),(1428,10915891057019926),(1429,8954180081646780),(1431,7825802244218023),(1432,1135419442991122282516521),(1433,8918645935528610),(1434,17557486923423),(1436,59853461),(1437,4476744293709343),(1438,2292091976854295071),(1441,16808704565),(1442,28507736741),(1443,9022547631876149),(1444,16588411839116),(1445,17349581853388),(1446,9638992945678),(1447,2217814681019461767318),(1450,33887211188),(1451,17557486935697),(1452,620166903853462719644654242),(1454,4602555294621465775),(1455,8989220301003943),(1456,6849877880154925628),(1460,17626474835631),(1464,17557083483823),(1465,11757019469455886),(1467,2292092597885243945),(1468,62480035),(1472,22344033899524),(1474,13378666917823035),(1475,15146920784501),(1476,34288004767),(1477,20486201562639),(1481,26267917540414),(1484,4169151857939541654),(1485,11758256690334734),(1486,2292091976855090729),(1487,4265433515735120),(1492,30793642197),(1493,10351221367918095),(1495,11976533369390),(1496,10281065629633037),(1497,25949978265),(1498,22967089928777),(1499,17557084270255),(1501,4406377435939408),(1502,16797136153241),(1504,14321211220616),(1505,9293627406424585),(1512,16797136956052),(1515,16796599294612),(1518,17416687291012),(1519,23117222473),(1521,4294045636832810511),(1522,20145011431940),(1524,32265819813),(1525,34289608370),(1528,8989294401258658),(1531,15695473642133),(1534,13483731744220182),(1542,9024618089248923),(1543,11759150178277958),(1544,5912916810046411272),(1545,19661703626254),(1546,14321203875973),(1548,2033040465814476111505),(1549,32931145907),(1566,4477021453331006),(1569,4476743352096318),(1573,24266715723824),(1576,62947871),(1577,8878850631330320),(1581,32229319215),(1587,25855332248661),(1588,32400286348),(1590,27432946313),(1591,2254473557982238286980),(1592,20304695940),(1598,16797136160921),(1601,4620285322802012213),(1605,31326309001),(1615,1755653094604706176553),(1619,6344545321684100),(1624,14657823253125),(1628,24206058500176),(1647,6849877807541289531),(1654,16039071025805),(1674,3753832568408580742),(1678,4620072972751502383),(1681,8606197247508),(1683,14038809516682),(1684,20079519484420),(1685,34013014681),(1686,5588725115503012374),(1687,8918307172866722),(1688,24206058496073),(1689,49888915),(1690,12885122159762475),(1691,6625946055496231),(1692,16589229743775),(1693,54368969),(1694,5315868105148994566),(1695,13237930111316021),(1696,17626478013678),(1697,17626478013630),(1698,16524806543015),(1700,31998451401),(1701,25854782762537),(1703,9024618892720309),(1704,2365785831290912209058),(1706,16802415165),(1707,203557),(1708,51730597),(1710,207629),(1711,199467),(1712,153357),(1714,4406377430949941),(1715,6697561039389855),(1717,24202299088457),(1718,9024756726193319),(1720,20280848440360),(1721,16178931147930),(1722,33753496735),(1724,51734693),(1725,47273637),(1726,25814942233),(1728,26665307870212),(1729,8989020060222626),(1732,15696548432516),(1733,23125344833),(1734,32936921749),(1736,26267918560799),(1737,898986693980575511633449),(1738,41757835),(1740,10915890115400217),(1742,8460289044455561),(1743,13237654822890037),(1744,3500503712831706249),(1745,34271477401),(1747,34291942071),(1748,17477874295420),(1749,14251951205521),(1750,2256065243977381429),(1751,51316325943),(1752,1968078747563299769476),(1753,4348696190426886801),(1754,66427564),(1755,32408968905),(1757,3428580797670252073),(1760,21314999447078),(1761,11302300674706454),(1762,23932512403),(1766,32399241873),(1768,25854790905911),(1769,14252096437905),(1770,7331702757995153),(1771,51304494647),(1773,17557486919327),(1774,13833995626641),(1775,25854794568233),(1778,25854794051639),(1780,3898442266683978385),(1781,16524007542949),(1785,10915272581729305),(1786,4477021460677180),(1791,25543128217),(1792,26267918564407),(1793,26267918594622),(1794,6836922120737924),(1796,11757088458445326),(1800,26267917515835),(1803,1145039672863351646028962),(1805,17557083483807),(1807,15695473642125),(1812,16524812327084),(1813,11759152459979334),(1820,17418426616452),(1825,27432946308),(1828,9471478259026436),(1832,26267916727855),(1835,9024755802143919),(1837,4476738245257750),(1838,13484350219510806),(1839,8735306836505),(1841,8213862748890262),(1842,9022548977731637),(1848,41775035959),(1854,2292234987866715701),(1855,4477021455676981),(1861,25949978262),(1864,34139075191),(1869,4406369501080095),(1871,10915891057026070),(1872,4476738245257759),(1874,27971654791),(1877,1173497366922792041531),(1881,13378666921752635),(1884,15147331820165),(1885,17555863730335),(1887,16383207111839),(1889,9024748270479539),(1891,16383068421787),(1893,15147331832453),(1894,24202298038857),(1895,8985372407709316),(1896,24202298040397),(1897,14045668525700),(1898,18498971519492),(1899,64847007),(1902,17349583161548),(1904,13449173906783279),(1905,25949978266),(1906,10492233734966797),(1908,3908838338076682),(1909,14389802781321),(1910,20079519484429),(1911,20079519484425),(1913,20073077033485),(1916,25951490072),(1918,4367592540481346210),(1921,62771935)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25317,get4 s25317 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25317 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d0974a38f842236b8da63828e9e6af8aae1c383d627a97166548ba62c49a2e2b3947a3bb84763b785de68153df66c983e68793db1f981e601b904a0588a1229a8da66899abe13993d74ed99814efd3ae37c504b01b81e61f99c9205846f301b97021bc4c470f08d9e2ddce0e61a4a731d5980e0768a960c8806e1c09a1e1eb87e60588dae3698e9e6af86f22848a7268c93b66608b265f483f62dd8aea4128c466bd53b70488b2e0f5470b60f99b2076806e63f83b60c4814637e800e1c24c6f0478aae02d8c6d4d9c06e2d1936636b8da63a79abe4ed9a2629a875e1bc53b72f784e668b93b3660812227a4aff63f831237c839e689995229f8ac62bf4153048806e07993660548da66899abe4bb89ea68b53af37e9aba38f98694d9c1e62d181614bbcaba6f550db60f805a66c81da63f83b629e9daa05841df00381dd3c4c3c21d98a6a5638f12368978661a4de743690dd054c75e1f98a6a0544c9b2a49c3d2dac76a1d89a266769a112d1c7e66369a111a2c8164d245eb2da96963264437108998106cc11e06c814d0c3cf6256542f31a29115032d2ce4bb82f261a936e66c80ca4ee92a62e7937a6eb8f863af8f7e398952a32f92764cb85be06b900640382c60a38f5e6e693e60c382b24c4934637985ea5da9abe04989e9032d7464928436108843e10b9a066609a2e6548b462b3891624e828603252ef66c9096072986949dd2764ef92de193928d49dd2ba4c086664a4419706592e9191d276191923218d922d49dd2ba48d865e4a45153454863a19592dd454d23219092593c9c7b2689464718e86464a3469314292f90bcd1a20bc927519ac1d261a42f30bc866a468468b448912a399912519ad3724de92ce32f82b619c95e66818f7e3e08e6239485ea19a868a66c92a609a9152594927a16a91de44683ae268466b4de92ce19c9a063c9924a66c841a16099510bcd36e0bc801a567909649299b212491dd0bcd36e4dd92ce46893720bc86925069a0619a92490bcc2b632e92a61989a061a6924a47799b219d8b2e0bc4f271b19a063c992de19892b52cbc42261a418f2c98b2e06383ed49dc3924dc516f4be8c2a378515f30a940144ec9da33950e3399909d416dac227a50570ea98bd0e4c2c60e44d9736594f905fc8a605f503f3969b3140cc1965b9500333184ce6774d5721d8d563a64fcb1a59d8e77144ef66584ee6354fb32b893c12f2c4422f24fa32f491b505ec04205e4f7b06189de553450f1439b893c6d996650841a65d4f1712394226a54c0b5089bc9011c846011482b2758c091d2d3d64f744d320a8749023c4d26ea402f023802d370c6963704ebb27599bd399c94661e4aab2488aa9134c6fa1344ba30178ba137cca6e5d84de30cc92ed092c96a09247ff02587fd1f3c8761f347eb27587e91d1c92e1d14dc34ee8fa136cc3266b34b2b1148b29151c636399453314c977905fc13205f44bb12e854656e4d977658411355c9323229c2d354c6ae2414d471048b360fb434f2e094e20d34a5b34f983128dc27a4ec49ff6e28649146c96a093977a192851a6e247cb2b193d11ccc9fe32587311eac7ca12e8712220823e1ea471f1f0871d192c2726ca8649134ca3629684d12e7c6ae2eb8b9d2edcd5e6a849072418bb51c7c842704424b092871d0a2c8a60a248e35f58b311c6c71a2384beb2fa8021013cb820138de1350c82e00a4d3f0c9832a11e4d2f4f68021113c99e26f844d242cb7a0d744d324286fe1344d030ac82d1033c93e11c80cd33cc2726ca82d20ae9b4207f4cdf2ea9b6d32bcb6277e4c9b2a487ad318c6ae23c802a1ee48f31ab9dae23c4c5333f8d7d0facd560fa8d592f5da822cf9b052eed84e5f199652e7cd566ba8d512d1cf1a2f54b332f0802a2ee4ac30428205221c9b20b4485326782d11fdc9b202e442b21f9d7d0faccc235f433310a83ea46792ca214932a4d8935e1fd936650985a6006935a4da83327489092272895232f95dd1fdd36210a92ca2b092a21fd93590fac8864d6935e00683e9221c8862cc9091221c42a4d7935a4d988524ca93626e6930e2169a623bd8eea2b088852ccc2f64d64ac3169842928cc87e584488722192a1263d5be226494b098963510ad35a252935e445936610a9139252d35a26392ca4d8894a49d85fe30b9bea4d78d664da494b4b28cba4d891163ff9002263935a214932a276894a16792a20bb8c7e467935e35983324da83023dd9212424883e21688464c3934250490c668a498f4d691164b2936228c927617f8c2e4518c9e6fa916e4a88c76263936928cc59e4a882660bb919e484860e31f86ee47686321a7903a0dc936a15b8e5a708498f0a18521214c8524d7483b18d85f612d883a1b747f745187f5221da9647648532d5921120ecd2e17947bf33787bd05dc17663447f716a92751efc88a1ee80fe60a44d320e802911fc88604297810fac2f6424435728783d5084cfd640885fa3f7420300b9265023c602530402f4eb9285) (ReplayFast.packedGroup 6 0x86833e1fc8235046c12660f80ca687811a68980aa0208dce2d19a121d79305049c09202a40cb02080aa0218a960d881361d5808202a9dd6684812660f811a689883e66c80ca0fd85dd04dc08202a80862a5836202080aa7759a12049983e01b811a689808666c80ca0fd99820488136224889e20481ae0cf986a369842231b8dba65481a650a82fa53e956e16a92f904dc08202a812660f83f666081227759a1201b811a68999b22f99a2e10989ea3888e266ae8e820cf9a6a06b8812225412710281fa061411b02a99b202084e608c9916660840a684983e0469a1e4f787564d98151046c0aa0208232102983e6459a1201b90621e781ae0c440ab66c808263f811a68780aa60f806a0499a12645814d049d8fe01a866a29e87e641281621d58dae6ab8afd02ad9b20469a1e19a98fe02080ca01f986a02a9a2629b83ba04d875604981860628d8606c4127100998210881261298e3638b8f0e6af83562b9413766c9a1e689808261a80ca6369a121d793064c5958a3008bb2182843648e40ab66c98fe0469a1e02080ca04d80aa05187823c7986a6879a2e20d8689051c082042986a032974e2f78aea6db9a2e10f881649091d6444839e0c182ee65492ea4668aaa74540ab02080ca66c811a6878a7e61a807e19a8146559881202a85ca714939e13440ab02a8291051c08261a807e66c811a687866a0328bde68b881602a85ca4e784d2562932502aca7e01f97465d384026608e7202a81160aa829e39a413704d8185046d8fe66c8082032811a60f806a051879e053d3be689414763f80ca020811a60f806a66c98da68493ae2bf408360380ca66c8082051983e0539a1e0e983fa68987ae0f0968a2598e1a03983a61d581da01680ca0cf81de36b8e3a36784ad0fec14e68799b20fe980e020814660f83a629c9ab268443fb6038082051983e0539a1e0e999b2076805a2a583220fd833e29c99823699a120489abe1bd968a27a9a2e2f78aba76e8cc669743a73739a121f987624c1414f60399b2020814660f805a07683a60539a260f08756071414f60f8a960c899b20328bf65f49982048814e3699aba6af8e3a4ed89ea2c29a2e2ae909a405887a2f38bc61058d5212a83d70be91a50e9d80e66c814660f81da01680822a58dce684831268987b23118dae0cf8b723c49a2d0cfc3f60538122660431360f99b22fd97d266081220538da66af89ea0a4d5ae68b41470248081039d20a211920d020d9b260397465d398fe0ed83a606b80821d580e6687814660f870a0779a1237e8df27769de66898a76137878e1de9a326c68c4a15e893e15f9835051d80e0e980821d598fe66c80ca0519a2629b81ae0ed805e2e88e1637e8da2532414766c814603241b3474884647541471d581ae63f83b601797465d390be0519a122dd9dde0cf8a7668c9b1a2ad8c49051c1ae0ed831237e8dee3688e3212b40e71d581ae66c98fe0ed805e039983e1c29a121e19a2637c8c4637e8dae1c340e766c98fe0ed805e61a8e0e3668dee0398ba268940e766c98fe0ed87fe0c49a11020c3a602082060209a1e60399b263f83b62da91cd020c3a606b980e66c98fe0ed805e020983e0519a2637c8dfa6ae8da2053800e03880e61ec82922a497ee62a41470e9808260f980e66c98fe0ed805e5d1974e29f8bf60519dda0c4833e29d9a1268c87225fb88ca3128a7e15e969d051cdfa6ae81b261a408306b980e326986a0208146689408302b8c9a68499b263f83b62fd844a224840220483126608dea049842202043a760399b263f83b60e9983e07690690e9d8fe66c980e03283d61d583fa687866a4228846423909a1ce90be0e943fb63f99b238f9a263f08ba10f5d9b260383d6687866a2da90850f5d80e38f8ede689431b2fb92ed071c7e261a4183071986904dc402660991668481363c79a2d04dc07e5d1974e10981361d587821e881820e7995216498e224f41830c6807a37b88620fe413701f81360e78112030995104dc31a37a9abe22e9869046d8fe66c807e052883e07e906268983ba2c5813606099820468dfe61a9a2e1088be6714889e2a487560f54b1707e906268983ba20f814a100998237f9a2e2f9889e61a87561e2842204983d7684831a201807a37a89c62e99abe3bc83d63ac8b161fb4dff4189a2629b83ba37f87561e2958e6848f0a37b831937fc4264189a260ee889663688126849a6a37f8319418cbf66ce4b732f99c51051d8fe60380ae66c83b668487b2051444b63f99b229f8bf61ff8b727149a122c99a2e29e9982112906142fc7560ed805e2f79a2e46d8402660842677484a600390bd3f0c3b60178b753b7d8fe29b980e66c83b62278be668b8c9a68487b25638f0a37b831138fd8fe66c87fe6848a7a2fd889e1d583b60179dde2ddcdfa3688b75379cde636ac86252f4b133f090dd071c1c656441df0169aba36881de05347e301681b236a8e0d1c3cda2053800e03945df660986a29a81221bc87e2272806e)) (q (ReplayFast.packedGroup 6 0x112c2722148531109c3d20b684264a484371aa82860b74427441830242092ba32e923625485f231f865e0d58f5a3788c2647283720888e563928efe3ce9a964b892f656e837629996224ba43e725a824e14386490b6c2da0f983d20e491ad108c35637842db0f482d90fdc15e42042db1ab82da0b789be24e96b90f9c4260f983d210895c627385f24628cba00585a24618c7e0d58f5a4678c26093896a5de97ae2658cd246591a628c919a2118a222b78ae20fd44332b881b1109c4220be95c5108c3d218a440b0be91a90fec63a2f443f73cd91910fcd5c64bc43e725f83d316a83bd068d036068899a37d43bf183921643c921a35982ee45e83020ef906d0f0c302485425309489661c643bf260943d068cbae1a687de35990361a69cae241899a06843ab1ab8bc254c43a74a38eba4a8437f32d8cbe4b643632d586250d5cc2a27598ce3d89d6508dcab208d433f12686dd0c7dbca16892a90c6c5a246143134569bae455430f4e392d619c91a906cd15e06c41b70c381b65a6430f07a81ca07897990a4cd8a339423708d83d254d42370c785264fa42331ab81fe34f816e1ee422331f9be5086c5a241e4217162858507cc71635541df32d8c7a0c39a7d076d1162089101071c1d2079979906cc9d65b04183494938e2e0934d03bd3224c6931e03b930d048c12206041a32449751056da5e056419f2c490e5062d56655a95762109579061c222132415f0bf815e441418368598061d99a0905eccca3089a5d058c6fa1bf8d41057c30252e415b05e8b3a06141532d78bd5053c45a02ac0aa2ee408302098ca5f983be66941471508b2902bd13602b81c26134137426830a4bd40bf02f8f6504ac42e6b88aad049c5aa3fe41230489a0e1da9801048c75e1d89809046d1ea49583724ac41130c19125038d24e62d92f5032c0ca5d784961239069032d236472849242040b333491e902bc1ea44c40ab45984261089865020c0825f083c263c40830ee83b6602407b4268492493406f4d2884e4db406b1d58725016d9b201b9a1e01e9a2601a80b201680821f6809260f81e604d99822cb81220568da66ae9abe38e84c212983ae65480c2085949615d85d901ec06a02c806e687805a66c823210295ae60f87561e593da684406b63f99b201a9a260ee806e68780821f680a901ad8fe66c808201680b202b99520e7806e68787da032998201e983e01a81e60588dae3699aae6af9a522849dc901ed9b202b99520e787da2029a1201e875656b40af2f78aba29f8b1a0c995ae51e9a7602b40cb02c806e687805a66c80821f6833660f806a079816236b9aae382986a03299520e78dc5032caba11b40b301b9a1e66c9a2e02087da02c80e2660809203240e301b9a2e02c80e230083f648640e301b9a1e01699b202087da1398232660840a032cb0e60f93b607981220388e2102cc06e68799b202087da63f80b268983ba02ac0aa60f880a3a99a1102cd8fe01b9a1e66c9a2e61a81d202c84fe65440b30168ac604a947a1219a2e66c986a10f806e687881607480821f6846a681833660f811e0568da66ae8dba3b88e3a0698b8e19684a901bc11a2a5805a020880260f87fa684806e66c87da0499a2e2f98b1a02c9a2629a8146660812205786f236b875638280ca02183220308ace51e811211d88722624147016811a04dca9655541270468a960168086020880260f87fa684806e66c87da049953a6604127048905a057411b020880263f983e1fe9a1201b99b21f68126689811a37c4127020880260f87fa684806e01699b21f6879e2bf811b5618df9038daba05640cb6548aae61a40b31e7831902ac1e601a97ca37c40631d58111017c7562c0405b017980e66c806268780ca60f805a68983c21da81c5016c08201799b26038062032983e01687da68781f20588dae3828da66af80e202a99824ed8a1e046995202c83aa106837d046cbde2ae8b1a2a5832256b9a762f380af11d898902ac08201799b26038062032983e01687da68781f20588da66af80e22f78dba0fd986a08180aa02b811e65483aa10b90ce1f8884e06840e360f99b268b93b268b99b26039a1e07c83f661a820632a881643240cb60380626878082202840a684876214a87ae481406302087da1fe8802684983e01881da0588dae3699aba3828e9e3679abe38e954a689843265480b20ea83f268b80ca66093b61068a1e0df40cb36e81da0168bee61a80ae04780aa65483aa10b80e212782ea06740ab2ae8a8a6a29a762be405f60399b202087da63f805e0ed80aa60f90da0769a120588a9236b8da66ae9aae3829abe38e8df27779de66898a0e2848a7668c80ca0609a2e2db93d65d183e661a975665440cb13786f666c80aa63f83b65938b660609a2e2ae8cae305862e31240ab66c98fe0ed87da200880a6879a121d88079020c08202a8a96021836202a8126032808204687564f79a125a288b660f99b2687866a0218a960fd94fa137967214498aa6778066) (ReplayFast.packedGroup 6 0x76830a41b80ee0d39a5611283a66ed81da0c293ba0c684a612184e612e8eee3bd8ea23ba84fe044852e47b44ff4a392d66a591c5044ccbe3b38111139c442271942e3ff9b6512ec94e6b58a0a3fd883e023411325393624ab81124d344873d782b2110831a03b9a566ed84864c892be3f9930e4c2895232f9b662288b8a4c144a72ec835d0e9c44a0d39b46076830a0e99099112c0ee18681da0be844a45e449b2868ecd112c0ee18691fe076830a03b861a41b80ee076834e0c2844a126966a1869a560c696ae12991fa48492064838c7e271884e12bd7be28844a703b861a487449b17c91520e99072429909e3b38f8e3a58bd241a444b03b861a48643a703b861a3359b510d8cd5e33086be23b434f03b861a6c581d9086d62244341db03b8612186920103bc1da4dd821a03b81da4e44113271884e32c40ef0d881da03b82fa46b40ef0d881da4b6811203b92564e28ece3e08eea56681da4ee831a4ac931e6a591e903bc36207686ca189902640881120e9821a17c849a428831a11281764f9938a03b933a4d48c7a0d3449b0c2836307692fe16a81130d881da044436307692fe12b81db08681da4de81da0d884e607692ce076836217c93724bc8ece1908f8e3a5849a425833e477449b07685f24dc83624bc8642507935a3b38f7e38086260e9844a05d913a29944772ec8fc911ac66619c93ed0d8c60e07692150c4c2fa45e41db0d881da0c482fa46243630d8831207683e70c2907d0d8c3620c683121b2844a07683a64b286264af81764b08cce4b543630c481da127431307692ba18391fe076c21a0c483e611d81da11283e60c4821a126821a14c831207683a60c6938e4da93220d88cce4cf43e714c821a4c083130c481da16889ce19085f20a485250c4c5321098532076821a0c4908216892fa2548c7a32e89ce17c929249d9bae3dd8f7e219886238092e24b98d4a12e916d0c4c5323f88fde07683a60c683e64b88362378916e52a92e5076c53225f81da0868496076853212941db07682fe14c83f6076c53215683a60c4864232e89ce17c83063e68f9e4488c7a25481da3b38d923dd8f8a309883e3bf857e11a910a44484fe6e982824e9431308685321568cba27383a60c489564be8c7a16193ba05d92762998f76211885a4ba9a724b8458731e89ce17c858648d431314c89ce17c85920a48311164c5324588c7a27385f24ee914a161c29272844ff05b84fd15fda622168176299455b189853316a860e14c854358b90f114cc60e167943d14bd38e4c89356748946514ad1b20bd90a5149dbae70892ad144d17e0bd9071143d12a0c090a513fc88e2e444e70fc9371130cea25798d090e9d36e0e9938112bc60e48843a712b85a20e944af12b911e0c192f512bc3a63d5846d129c21a4c043a70e992d1127c306440449b0c290a5125c30644a43a708683a64e1840a4df901640482fa469864217c941e0c2935e0f99099121d31a0c6909d11dc2fa46c42cf0b3910111bc8be46943a70e9860e48643a70e9842718a92f90e9c3a6109860e47f44274ae83a70e9842632e821a27385f24bd846e6eb8f7e3808686309937e5b08332049860e3708bca11d911d11bc5aa45c44270e992f6183855a58b43a74a4860e47e421b0e9821a4dc440b0c1911d0e9c3a6086840a108c30a427440b0e9821a4e2921e108840a273901e406831a0f9931a4d8894e1098ef23bd8eb23aa937e05d83764cd934e1c18771109c94e282885a4df81764cd44230e9821a0efc30644843a70ef85aa0e943d346b82f642843bf0ef83a50f1c99e2458a590e9c21a4be434743a830241942eb44082ee46242db27e9125086c2ea168821a0e982ea0f482da17c924a4dd900640392a647792ce1918c7e0dc8bd220a8e863a3935a3928eb63ba896a09386766e0856e6f29a9646888fe30993124db83e65de97ae42589964cb834640c93450bac3d20b6821a0e983c644682ea10d91a10f1c5f2492911a4a991de191826631f8bd20dc9b850e9c3d208692f1036da962b880da3d28e120f1421b0b685f208683a64b6925618e82fa0c1830a46b912642885a20c692b24c78f1647a43a708683d24bf431b14b9bb9086c2da0f48a02108821a25f83920c6917e462863a17c855231f86b20d5919e229896a334965e6dd421b10889520b683d20c1830a109862611b848608685f21688fd23f3864648b83e60e98f723a58bd2470448709c8cba17c8c7e3d6882a309848642488525de448732e85f231f8f5a1e98c2620a84764918c7e20a8ffe32e8f5a1e98636254935e05d93e64ca93425888f063a58bd2476447709c896a09383e652299625eb9bba769446f0f482da25484220c1830a10990f611b843643f446f18e83060bf8cba273895217c8c7e3d6882a30991164478376444846a3c18e962f490ed11ad6226b5910e56e9109109c5f248c91023f68fd641f83e616892ca4a3864630a8c0a12391c5108c3d218a83d24ae842651585f231f8422))) (q (q (ReplayFast.packedGroup 6 0x3e08eea49e8c2e3919cb50d5c2ce026835614a936d0d5d2a64dc8c7e40192ce4dd862e1ac85ba5238272318835611d42cf0e385a614385ca169859e15f82ce1288302163d12a73f90f915fd0a6427907e6299cfa41d450f169859e1538ff1128c302448438f026838e16a85ca026838e15f85aa0b384a219f8cba273850e3fe9bae1998c823e083023ba91220bc9a96254910a3dd834614f9a7221888564c944a30b390a63e5909e41e8f924178666268813a1288e662b88c260cc9086094c2520e2457f026838e14a81260e3452b1a680ee580438f0e3852a1b885f216e858e176857e4e492b24a182f63b0863e46b457f17c89ce14c925e4a0928a54589521999d5607d8e6d14cc5324ab855f7488c9d14cd14612d865914ac26240d92d24df9382157927d0e3c57e16e858e176838e4e492b2409938a4a190226eb82f672d8f8246b825e3ba86966ff8b961ee847726785310e3c58e176847618386960bd852a13a838e46a460f18392822d692ae196d38e1898ec218fc2b26ff460f27389527488c9e497928a1999d5607d999911dc9ce04685fe4fc92824a2951625482f61999d56460885611d9271176d0a641e8666176458f4b5907e4b6926274892d26b282f6215918a11d92c515fc5ba09890364b4938209890364df855e5d984e9157d1464aa409b02685a63d583450e3cc2e6fa409b026838e1b8855742592a649286be116c492114c372114414f05399510e3c09a4dd90964a9924a1af93720dc849211486e666c86b216a911a186838e4de445364b8f02116996a66d8452614409b02680ee1b8855618385ba573855d0f4d2564519251046d2b24a385fe497409b02686321b983d21a7903a046849217685aa163411b66c85de64e811a0dc928e17f868616a925d0f4c3d2183855e16a84a212494f1128c4a2419455f157849248c925648a917e74d9251157d0a2419909e41f9d3641d43d31b999b20d183d216a84ea17f93a9026c55e026857e16a858e1249041163c65a417457f18385c615f8db2163460f41e849248b458f16385da124923249585fe48a45db42890a6427860e41d455f026855e16a83461a18db2171992e0dc9051171c5c6197867a4b745c748c8666496455f15f8db269984ca15792b24a392b648b92ae497866e183455f157992e663811a0dc8b5a496860e48a455f157992a64985c64b7867a48c455f0dc855e48c925a48a9cb6494409b580809a176863e39b86bf4a9924a19792cd176c07a155c6e21ba80ee39b86be15f9a6613299962d69d221558db264e457f15f85d91afc26276196be353999664e8c762d68557046855625489ce4a39b5a49746b34dd92ce17f92790e3c69e0d1409b4db809a01e86b23fe85aa60d8d6e5aa99960e386ee2d6993a0959d220468d1a32792d11accffa1d0868b1a0909919ad37a4dd92a6492861e446409b026807a19a8ff91a1d07a19fc30243f466b16a8d6e1bb99b2095866a4e296864a0466b67485de64e811a30b8d19177cf02116996e6738452616409b026869e1b985de0d185aa18bd1a24dd92a64b3927a74d9371177c07a0d185aa67499b20f484ea17f8c2e4b5409b3fe809a16a95ce4db927e426937e17783d20bd9aca31f9185177c8624cc409b3fe86ee28085aa09896be02695ce09896be177927e426862e4dd92a64b39d36468409b229896a27797ae08f809a0a8829a598462f14482f618b9185027c09e721453714d88e518fc63e54243a319f866a0e890551a0c2f6469462746a86264ab467f19a97ce0e797dd19ad7f60e898d5196d0a241e9072427861a429464b4479382493861a4aa463f12490e518bcc660dc84920bd874a64d462b31e93f9189c26a19f9cba6c846230bb90fd187db3219e8e5a700461b6cc867a3948f8270146130bb90f643f86823968675183c952586460b2568fb115fc57e254852a14483d21829619176c5da4dc460b19e94e9177cd6656085db42782f646a45cb18f9125164c332271956e28845874a991a219d924915fd1820bd90750d1c3461b08826446455b2a092a50d1c346468454f3598949092d13e25b8b4e22089de1c495ba092880e3048b563de44db6ee823e042888e33a8272658896a6ca93ce02384da160852d08ec10a6ee896e09c9b2a091823a168852e136454b0d38d7e01644db01484da034438b1a587b9021c086653416b09c838a0e3852e05a8a2a290896a31a84fd14cd52e0cc452f2818886597409b1529af202698dd09fc87e14b893609f8be914bdb2a34b44ff26798190a0d0461a580ee0a095290f1c69674583c677142832fe81d9053cf02053412b0eb8129092c6fe09241630588281139c1623d0415f06b815d0dada560da44bb24b8aa9121c0ee546444b03b9a9d109c0ee15343a703b861d0d3c0ee188424b09287a90c6c5f642a41db05883e21ee411359580ef03b81124e841731f1887275289d20af82ba05c8051044c0ee04481da0be861a45e41db03b8612109811303b861a) (ReplayFast.packedGroup 6 0x44991ea4ac93924e2925640f9c2102cc66a477409b063811a167802a01e808604082ce27380b246e809a3eb91e647b963205f9d5620f91e20078b56474914e21691d605391cd02cc9ce0638cba046859e00a807a02181020b385aa02c90fe4ab8fce4ad922e05f9d224f09d562b8883e19292962d5801e4a6914e053929d02cc07a046808600a810216a80b2448938e1879251040c69609640b300a811a1679d2225489ce0638cba01e808616a80ee0b38bca02c8102007811240e8372187822240a8e563928efe3ce8a0a2d59a9620f933e4c888464d5814f0589b55044cdb204487b9007c0ee007835205b8d45044c32a3ef9b265374103254912a43d9c224f08b563e08ae24438e52442914e3ca91120979b5502cc11240e911e187938500ac086046859e03b807a04080b240890264ac938a767802a007835205b89c610483322c983c60fb410303b9d764db40b3273811a03b808675d859e02c802a4aa40b303b9d764df402b01e80ee1a79d7631f80b200a814e41183c608c9d9e076810220f8591053c07a03b9d7631f80b200a90120949d9d02cc69e57682de26e89366e9882e55b883e2884087046859e16a818e01e80b205386ce16785aa32e80864dc92a619a937a44691a211a89f62688e7a0ad8e664db8ae23df8f820cc9312394853e19482224cb93460eb89da1f08ed65be86e65b54087167808605f85ee16785aa0bb91aa46c861a268838e708846e45f8ae23998f8a46483323bf865214f919a5889195021ccba16785aa44a90ea448911e021838e130861225486520bc8eee444853e086414f046859e02c85aa06386ce16780ee0539372066869a580936d066d1a24a9924a1618e563928c3e3ce98266a5819a4db93123379345053c59e16a80ee053817e17b80ee0bb91aa068869a58091a5068c2ee3ea8fa6273917e19783720888e563928efe3ce8a0a6a591a64648b5657f9436465414f43a9122053869a580911d053d0fe3e78f9a43d84a23958e4a30f8f3a6099a96066911e44295fe444411b04685ba3d5811a342811a063814e068937649e937a44691a218a84c23ce41a30b6858e44b85fe30b9bea3d1414f04685ba153936e04685ba153846d046c18e01e85a6111812604681a25d9814e4a9925e4ab855e4ac414f16982ce04981ee4e293724a0925217f85320dc86e61b8814d07bc1ee4dd927a0b9937907bc95207b93925ce931d07bc95232e91464a28fb249a41a318b82822549d2207b81a232792b10a0d38a2d686264e341ef31f89520688c9e4e49d4246b41a34a2918259e9269046c742046419312d993e0f4411b169812601e8446063862e046925e4ab92b24a58c2e27388c1046c18e04685a618b8126064938a4a091aa32e85fe0ad85ce49481a24df419301e844631f81924a1931e46b8c066ef419331f807a273914649a8ae2288927e216817649b411b169812601e84460cc81924ab92b2046929632e8431064c5a618b8332271812601e8446064938a4a08b5a46a85fe30d82b61988ce1064cc7e271894222889ee0649286460926a30a81ee09a8ae21d6973d064ccda45191ad063c07a4b692ce471818e16a859e440819211484160bb918a40e825b0a08111064c5aa03b8fda3f5807a06483320ba869e0f187ba094c01e0d4816e53d4193167928e4b58c7e16a89ce3f68fd601e8c2a0ba973e1a787ba20f83e1063d2ce4b6818e16e8f560ba418f498807a16984464b5928e4af8c7e6b2885a4b481764b0407b01e91de063807a0c09069063c18e2d4807a026418f01e91e1026ddf2026812747991c647a91be4779146470409b16990ed01ec07a0268b52049417f25589624dc413b41e9cbe417408743a910a19c860901ec07a16e809a18580861a386ee35a8ff9021c34601ec09a169817e185807a105813a1bb903a2d4808504ec5a635a9766021c50e13a868a46892a633e937101ec09a169817e18580861bb86c640e8b5201e85de64e83724aa40871698d6a1b9807a155825204e82ce32f96de5b68086278896a597909a64b818e09c9a6654b84ca6638b5a25493c2434956e2358365063c2f6144845a461408701e82520b3813a32f85560cc894206382726998db20b584ca64b998e2d693c20ec90d255b97ea0968085063c68215f417f0268d6211d81922d98cc25678a0218588a6278896a05f818e3654193026852a5679b4e50983322d4857e46982f613a855a4dc8192492457f427907a41d8cda419452b509850f4ea92cd128d0fe19d90f511dc94a16e44534b591024b692de48c861a4a3438f19c86664614357171866e48b413b4ad813a49642e71999cb623d96190b3c5c648b866e4ad425348c928e04ec5c6114409b0b393764b3809a16785a649e911a4dc896204e937a31e9b5a276932e2d5936d04ec59e153936d026c2ce4a990064b3900e425937602693720d5937a6eb86663e08e663ba83326a593120e385aa446813a0b98c2609491a10e3d3724dd92ce4a99bae)) (q (ReplayFast.packedGroup 6 0x488966a04b41274ee91f217e8fa23a28e023b285a247d407b480830604f92224808126489813247d90f20be917a6d1827247f83a63cb921e254807a47e966a486407b17d91f212d816a1b7921a357807905ace863a48e5e3bf8a0a25e897617941435488bd104fd202049922604c91f643c81023ee8fb60be917a47f914248493ce1aa91fa451921d04cd0f20c481023ee8fb66d185a208e921e47e920631f81324889a5648489c612b413327384ad049c126480412f04b8101049c31204c814204f8125050cd166d4810104bdb520c4412727395d5040d21e485810241b812e050922605a91fa05f917a0ea91fe0c0830a43c920209c948e16a869e50985220ae8db247d81264f1819105fd57e485416b050922604b921641b898242b4143485906e42b921605091fa0468ca2480414305a91f2485906e0c281421a5920105ad21625491fe6eb8f863e28e2a3bf921a19e921605a99727689562488416b485906e040886221981ce482920621a8b7a11991b5050d21641b830257390f104bd216254906e050920a2189da23bb8ea204b920204691fa05a9b5e489416b04b904e48041434858ca20408142481951221a4143485920241b8866050922235a9219050d20204691fa25499723bd8eea6a591b504dc5a647e410341b921642b906e040920e485885604b921a485920204691fa47c8fba3ed91fe04d92266eb8f8a3bf81422e98cd6484816a278838a09c952d050c11a47e91fe1998c8248889ce755813f254921d04dd4b2480410341b84160f090f248582f645e921e328810104ccc7a487412f3289215040d06e48391f248091fe485811a47e8c7e197812e48994264889146040412f2158cbe621954104ad20e3ed885621380e641b80a6481410316a91f502cc77e1e4893d027d382180927d015ccc26d388aa02c80563f792f63ab966a5db809e0d840b33309b4e22a8c924db966a357976e0d88d4e401809f15c8f31015cc9209e80563b486aa54340576d388aa01585721aa86a60f58f320d840573ab83d64f3813500cd2f649f85f64b4400325a88a609e8c9628a9a56278800204080325cc9cc611c893e2b2805623798fa0a897ee30e8cfe53f91e1015cd0600040330008d0669589e204085a623782a205f8a064798bda0e49399000c0020da8c9609e896a22985a600c84720e08ac6160805659b80b20b2975900cc0021698032131920100cc0020da827a25a89e2229973273191b630e9b6a00c400764299ca0e7995d000da5627881022d98b5200a818e09e896a27888a600098fa04b9c85000c0022d98b523258a4a291818e09e896a27888a633d8cee00181325cc893e31c874e08f954669340071008aa6154974e5a096fe5b280065e38b0e0278ac65a9839e2899639027d78e2498c962b6978a0e083ba3b940075bf96822a989b67818ace105978a43096a629b837a0018e060f38dee0d0963a17d8129000c9e20638b66104809e33b813e33d8b5225a88a609e87320a388b6050889a22481ae04287565a0960e5bf95ca0ed80022018d9a5dc8dee5928df25e2409f2d98b5200a827a25a89e222988de63e809e04bd732269812e344414325a88a609e87320639a562788cf633b813e24996fe5df974e5a0960e06281e6050965a13e927d050c96a2349bd2426413f25a88a609e87320508c962928a465cc893e2708c721d3813e6d8418f278827a54b417f1f28241046c11a00a9222169811a6d3816b00a89026d48541053cc2a30d9281046c59e04689ce00a854e47f91f648792262548c7a6d6411b00a9219036c0da37990e5044c9e25ac410325a9af2765961e63e40db36a956a2179575033d5aa3b240b35b796da033409b5fd81ca5ec40870dc8492036407b2cb998100ac07a00a801a4db80863d5807a00a801a02185a611b408701e802a006936e01e802a00692aa01e802a00691e201e802a006808602685aa11b92d2447826602c86666eb8f823949b32594903a40590124df87ba268835243440b301e801a4e1409b026807a00a801a4db409b021807a00a801a02691c647b91c246f8cbe320866612d8d1e72f8f8243b8e52111856a47988f6040409b021807a00a801a02692b602c85ba4ad928e32f807a11197664ab8356254810355b93c102cc07a0069186188928e01e84464ab895255b9675026c09a02c976616e40b316e807a00a801a02192d211180b2254956e4e1967646940b32d691aa4e3830e09a8c825fe8525026c08601e802a006809a02c825657385b902cc07a00a801a021809a0dc85ba01e802a00686161118b0257386e605a995e55b937d026c5c64b4809a496922a45f8c8212d826a7388569026d2d2171837249f938612d9ce2158408701e802a006936e00a942601e801a478808616a846d021c02a6d385ba01e802a00694266d38d625679ada4b485e218c844628b92aa4df895255b91a66e8995e09a8f3a0dc8e4a696922900ac07a063811a16a859e021802a04082ce02c809a) (ReplayFast.packedGroup 6 0x87c2620ce418b478802a0548c520a982a200f840603b83a2160818a0058a061fd9bfd062c35607f415300a8c5200a8152341834d05ecd0603b831258f415300a834e08982a60a6840603b804a0f6821e096818a03883620c38152068893e2b28179096c3da03b84d65c6967e13c979108dc3e212393c9089c0ee00a85b5062d71e5a084f25e5413b03b8226132403f0c4803d04bc4ee624403f0e9803d049c02a25f403f00f812d044c126639813a67c403f00f811206284060d580ee01283da00a8d060c38cfe096990608d81de05e826a2ef889222682f607f426b00a83da101811200f8d0633f80ee012825a08d830e077817a0e08352120423708d86ba68f990213c99e9096c30e238815100fc11210180ee012802a13582e613284ce00f822658a8c1e3438cfe09a86ba09642e70d4857215d847909aca020548bc20b9425b03b821e60d83da7618236064da3e640850662b4113044812d04ec50662741130c380ee0128cfe09a80ea3418192062835600a93ba044825a16b411303b83fe0f685f2044889e10090a641f907a04e8ec209c8d01100d27606d878a1e6948650b830a4a493024ae8d8e37841130f699ee044830a4a484b64ae43ff43184c9064c12e0c380ee0128cfe09a802a4b383da4ee92a606482720b482b24dc92f251a9379064c0ee06443f7218885a42143a700a80ea0d3418b00a834e06280ee0128cfe05483a5062c18a04b83a703a80e10c4c2ee04b418b2eb818a063c02a314418b2eb8bc22c6883e03b802a06383120fd818a04d82f704285c1063cbae2f08b1a03b804a00a81a209a83fe2c7818e10094064db82f642e83a6435440300a8bc22eb80ee012826a06383560f8883e4db9416215830642c8ac2447418f06383e24db940e21394150ffc83e0d582ee08281350fdc3120c385ea06243ef1a483e30be859658993710f6c3da03b83df00a92650f6c3da1b2834d0f6c0ea03b927d0f4c30a41d43cf4dd9aaa4bc43c719092cd0f0c21a0b44193446937a06492a50edcada06643b312593790eac306442431f0c1911104bc02a0d3412b465932e0be92e5038c02a4bd92d24e1812a03880ee35e812e4e085fa016412f4e1936e04a80e24b4937e35e83064478ece3e08eea25482fa469812e309831d04bc0ee13f8f5d04ac6424b440e34db8306447936e49f937e4e182fa469812e4ee92d2038812904bd36e0be91a649f938604b92a9040c6b6095401b04080190e9c47e006401f00780190e3cb4a006417b05e80190e2c44e0064153054801905dc176006437b26b8019090c24200641df07780190dac516006400b00280190d9cb4200643632cf80190d5c40e00643530ff80190d1c3de00643430f680190cccb36006432b2d580190c4cb62006430f2d780190bcc4120064167059801905bc16e00642ef2d980190bac64e74f42e72709ae61f542cb0b282d700a92f50b2c2ca4e191a60b586ca35f42d700690124db82d649f937e0b992aa0a3909a6d1823a4c58c7e695935e271956e288885a2d993310b9c2d6168927d0b5c2d60b6c6aa57342d713782cf1b285b10b2cd16582412f1b28f5e4b4803204b42b76ca80510a3c30a4db411341e84b641f410304081110a0c10227f423b040823905cc10205c41f304081f105ec10205e415b040815909ac102354425f0408519096c10233c41530408151095c1024f3425304085d1090c10251f423f04093e508cc1022ed421b0409c0907bc1021d141e70408aed077c10259941db04087b9068c1026c1419f04097e1066c10229840530408051064d27a72f92cd063d3f6556417f0bf83f505ac30643b413f34a917504dc136067884a215957504dd57a2c4886255c40eb2d48019012c02a0128fdd033c9ce25481dd012c04a4088fc64018fd60be8fa604f80ea033412f0ac8ec103ac12e3f38546406404b04d8fc6404900601280424068fa60c28f920088fd603a902a3fd89523b38f8a3bf96222d38fed03ac32a012802601083260cb80363579bb659a8fd63ef80ea12d8f19033d02a033901904fc636190902a04b8fcd04dc2fa401413300a85b104bcc920c9832e1aa8286166412b17d8499049c4f63fa411b5938019040c1021109015040cf96403830a00a8fe1039c94e766402b00a801901ec952372407331e9b3d006c07a43c80e648080720399202006810247e863647f4103039920200693ba56840e704080e645e92160468819039c56601ec01a01e80e64808126169955d049c63257340e701e9226006864247f407b01e917a039845648040e747f807a45e801a198813501ec01a6d191fe47c865e18e91fa3d59201006d21a487807a485811a47e8c7e2548102006922227380e66d691fd039c07a47d85aa01e8102485811a50f407b485921e47f807a20f92020408fba3ed812647e82fa31f917a48680e60c1882a43c9212023812a4f383761ad40e74869222039812d049d2026be90f20498311039c1025ab8b4e03941274868126)))) (q (q (q (ReplayFast.packedGroup 6 0x75930e0238101050d3123f9816a4c3896a08792960c290864af9b4617e914618d923a008824e0a0803e12c8141087cfe61aa82560c2908505ad2be30a93122548fe64c28eba3db8f6a0c28efe3ba908658899726f2930601b92961aa87bd053ceee4df888e4dc8ec640683060be912246a9bba0239b56136822e08e934e4d89552588814e4cd813f2d3938900fc02a04f91e213e91de0c2906a00f91ee05a91ba08791d60138176474421f13e91de0c2906a0c190ee3eb823d05ac02a05a91c24ee813d05ac4fa477816a00a84fa47791c600f91ee6eb8f8a0be91763bf8f823ba8f7e3988c821908cbe3eb830a41a8f5e26782b226f91e60aa89526f28022309825e47683e22e9847e20f808e35e403f47884fa477816a03a803e16884fa47a8fae47991c20878c2a476896a309803e09397ae52291de0be917609c830a41a84f6658838e1c9421f13e91de27389526f28f3e38090b6471403f47a91e647791be00f91c245191c500fc02a00f917609880ba087403f00f84fb00a91c913ddb4608e403f00f91e9137cbf22fd84dd13cc02a48d44ef00a854913ac02a4bf44e300a92e10a4c29239f415f00a815d137c4760fd876210144cb00a92e50cfc2fa4dc406f01b931505fd1de00a817e1ab937a4bc92ce1a892a66eb8f8e3a58f823ba863242584de0cf417f00a95ce05f431b00a81161328319137c02a05f92f24b383ce17d80224dc9a56168935a4a989466f284d7309817a3d743c700a83c64bc44cf00a85bd0e4c02a0e4412300a92f9001c006048419f001819d131c0063c9411b0018119006c00600644c30019001016c0060164083001808102ac00602a40af00180ad05ec00605e44af0019cc90c6c0060c642330018231128c006540449b001972d125c00657a44930019949120c00663c447f0018d1111ec00667e44770019a1111cc006686446f00199a911ac006688446700198f5117c006630445b00199f5115c0065c844530019a15113c006669444700199ad110c00664a443300199a110bc00663b44270019861107c006610441b0019979105c0066594413001984d103c00660f44070019a1d100c00668943ff00199510fdc00660343ef00199b10fac00668142f300182f10d5cb320fa432f0cb835509ada5609a85b107cc1f241f43eb06883e90e7c00669b99a60e798f10f8d1da47991c620a91e90f7c02a35c43db04780b610b9a7a2ab43d30e9936d0edc02a4db92f60e9c2fa0c182ca44743531688021080c02a35f41a7247835100bc20200b81a50e2c96a75c81ed0b3cefa03941f30b392cd051c14622e41ab00a85c1069c1f24bf400f069800e06a435710980490d4c91a22b83b50d3c7d201443131aa82dd0bdc95625491210b9c49e4b342cf0c292b90aac5f637742a70c192cd09fc27e472429b44893720c192f909fd2920dc923509acc4e310800206641d70c281d5096cbb220d41d742881d642942374b591c62b892bd089d07e17e822300a908107cc5fe4ae41e73998c2a1b49be9075c2fa1b2817e41981e6075907a39f8f823ba827207c9092093896a42789526f28c2621497a107cd07a19390e1079c5a2075c022033909d01cd43a01c41d300a817d071c3f64c1886642241bf2769375067c4261388045063c45e088413709388d9036c83e04d9a92036412f248891a22c812d034c90e24580d1045c02249940470f7802351082ce49f86ca008928a0878d5e045402349e8046345802249c86ca4ee926248a915235d8cbe2a78b4e49b4047345802249c818e01193ba48a915268e40472de802249c818e0f6819e68186ca498820232f8b4e011926d067c642498402349e828606383d20b89a660af8021065c7ce06f418f49e8196067818e49c41bf22989663a6873232281f20798b85067c1961aa86a249e928a4988cbe48a8b82011832a49b41971aa80e1064cb827708f863e28ebe3bf875225c9ad5063c27e0f4418b00a8509061c8462b8870625487361db89c63aa8ef6282417b00a8389054dbca41e413b065923504bc0d2014403f08a91e5004c1d6004803e5e98e4e071411726097122f88d7d044c75604540ef0678d5902ecbe270d8d7500fc1d206f979d001c3a6001401700a8015001c17a00a8c52001815200f835210183da00a80ba096813a03b8112631850666240ef03b812d04ec0060f6840605480ba096803e0d480ee00a988e044812f15c813a06182d1044c3da064841e1b5923502ec57a305851e2e682e1001c02a25f818e054803e0d4840600a818a04f82aa0a783da001811204b80ba2a380160428235001c226005810a001423708d826a63198be106923509ac3ba0e796a6376995d001c0160fb8b022c18005089c57638740bb0f680ee044968e3418a8e02e896a319418b0628225096d8d63499891089c1520ab896e25a83da00a80160fb83124689196464919e57e91a9062c0ee09e826e132817b063815210183da05e8111054c152062802a314897e03b80e2) (ReplayFast.packedGroup 6 0x278952e027908e0769a720658181054d39608841432d3809d02cd07e029822242580b2424894200590a60068c7a3b381d23e08eea1358ca502cc22269582fd029c01602782224258f920078a0241f82ca4248186428801a0bf822625480a642281422f880b25c28f6a5c4815102cc27200689662298a0230998a65de948a093899e0ab9bfe34d80b1050cf9228080a6422801a06190a225988a60bd98a62e785a241c907a00f965e05042f725482225c28f6a26081533ba81510b2c0ea41f8222425801e42882260bf8cba0888f9209c801a3ae88c63dc822e3a58dd6318803e0fe9071038c372110409f00c9099016c32a0bb83dd00cc0e2404809e4db82d600c937e4b483a60e483066a191a64478c920079a664aa84f60c640330b5936e03880321ab83d500cc2d64db82ca00c830644782fa01642cb0b5936e40480e20b291a6007823a10242cb62882d5027d36e0b5840a09a91a60b580e2007901213d809e016426b0e48019016c2ca016402b00a82690a6c02a0d5427f00a827d04ac02a04a413b00a813902ec02a02e429300a83cd00cc02a00c424b00a83f1087c02a49d41f300a8a65078c02a4a441b300a8d79060c02a1ad417f00a8d7505cc80a046416b00a8645053c02a3f7413f00a918d048c02a4c0410b042806d00bc02a00b410328e83222978c5e0cb401b040934e048901a4dc830a0be830642791aa44882723d79b560b792d626789b226f806e007863205c938e4cd80e63bb8ea2348890a4df400300a80560008d7a0064117337801d040c1220cf810204591aa20481822de937200a801e0488102406830a0c19712427912208e85b1045d1aa04f937e045816904fd37e04f80ea4dc832a4cd88460408122494938a4b5863a17e845a1018d3a11c413f04891aa05a937204092524e38656013933604f814e34892d504fc9ce04f414f3e28efe3a881224dc8102494938e0139336281817e215909e0ef9372281812240680a609c9362250814d05fd01a2e98a0a4d882f6029c0a6092416b4dc8102048925201b801e213894e4e3865605a8752261897226a416b3ad8ebe3bb8f866b5897677041034b59372040938a273812217e81b24ab816a0a4938d05ac17e46a9b4605a41b305f93ba46a417f0cf812105ac02a0a6411700a92fa4dc888e10840cb07883ed007c02a045801e01b843600f81f2087895a2b880ca4dd83ce4a98cba06c86366e8935a3d4816a3a58bd249240cb00a811607c806e00f843605f801e03292b217e838e273864648b8bd20c28e9241e8efe0dd9ad64a740cb04581f2087803e01b8ae2256817e6e88f4e3bf80e60c280ca4ce817642840cb00a806e07c821e256803e2b89ba23d48e963d38efe007863605f85fa0e389ce1b78bd26b580ca0dd924107cc02a00f843605f811601b84ea4a4825627381f22b8835a213885a0a0886e132425700a92f1001c4c62fe800508ccae200f41f300a821e4be417f045801e0b5817e17e938105fc4ee045c11603a82d505ad0061ab88f205f82564d193ba44689f21cd92a618d8456294411704580ea0f4411700a80ea330801e0ce816a11281160b585f607c84c105accd605a8cc20ce80ea55b823201b895a0bb87226908db66e88f4e3bf93321c180e64d642333308a7e2bc41f312d92a9061cd5e330844a0128231007c02a07c8212087806e00792da4b38fd60d792c64b48b4e08c92c24b2818600f435f5ab92d10a0c02a4ba425f00a9105084c02a4ae401f4b392d200a801e0f992b9007c02a4ae801e08786aa0a0928e084835e4b14213273821201b401f0a0806e10a92c6213821e01b895a65c8f063a58eee3ad801e0e3923209787361c7981e10f84621b7438f2eb83531ab971257384cd08dda9600f42132138235007c02a01b821e180811617e82121aa86ae4a3830a31f8226007832a0e392c21c9885a0f297764b28c26522849d084c5fa08492c601b884e087835217e89ce5c4928e08dc2360d6421323c802a335821218081160c28226007887e139435317e82832de8baa273806e4b187366b58eee3ad9c56097c32a4b0421f4dc84224dc821e6d183bd087c06e05a825e494821e4dc894e4b5863a0a0884e4df83764d342834dc989665c425f494816a4dc89ce01b937e0dd934e21387366b5832a3bb93363ad871e10f981d087c5fa4b5416b4e2810303a937d01bc16a138931a087931e01b81024c5931205a9192138830a0dd9085087c0ea4c54103040932105acc5a1384103138931a4c482fa00a810231e931225493164af931e4648ece3e08eea05a811601c83064c38ca644289e2309827254b9c7263e416b4af8ece3e28efe4c4816a4429a564c3830a2e990863f9817608f958a4c1410300a8d164c48cd601b8d764c592be464864217e830607583ea44284a604086b505ac3064c441430dc83fd01bd31246483aa4c4814201b9296040d322033835101bc02a050932232d931225489ce3f98cd6154864e32c8e6620f806e)) (q (ReplayFast.packedGroup 6 0x28802a2a480da00d88ae12280a2004803e30e90c22a486a60169b1201a81ca0778215017ca92017858a32287de066405f2a4813213382a212180375bc819900ac09e0268a9202880da0c9819a0048c020ca80ea6c4806a072803600a8a0205f403724c8c8a01d806d00ac09a004832a2a49b1201a81ca30080ea02880da0c9819a22b815616080ee05f401300f8a9202880da02280366459b1201a81ea07680120178326066809612e832622985d62648a02002804606a813215d8c2212b802a05f40970948c1a303819e23384ce5de8131017c0a20d283a1004c08a2a480366c488a601a991600f80a22928ac607593d20e881b22af818a0808d325b880125ee838a133403700d832a01740372a480360ca8af500dc1da07481ea05c80a2033808a00f8a922b181d60e881b2062820234c80122798035022c096022801100dc6a60d0812e00d81ee133405b0168105004c09a02882f20cd8011068c0960228013004804903bc1a203b41f724a82f106dc272057409b05481f606d809a071cbfa02741b702c815305480960228145054ca9208440a30289af1041d4fe027409b06d809903ec1fe02740a304181520c881e62a880a201a968a093827203e8225054c1e65a281060938aa2028806a0718322006801e092839204f830a042822654f814609d8299046c02205990c608380f60144107079968a05484ce26781260a182d1010c19625a8205009c0420098a1604640fb09c9b2a06580fa0ab8246285814503ec27204180fa029421f09a91a1084c7fa01a417b2ec84d1033c80a0bc40bf02f811102ec222027406317e800100bd72600640034b3802e4b39102000830a084405702f893e01881dd00bc3060844003084817a4a385a208e92320849262006803e12380024b28c32015802e3198445015d2ce084817a4a3821e46280560b692dd015c21205e928e006926200092ca09e92ce08b82ee4b04003084817a4a3801a49892ce3f5821e46280564b780ce00780ea0c38001015c26201580ba26040b302c809d08bcc7a27293e2390822e089429b059805108fcbb2027423b08e918a08493ba05e928d08ed2ce087c2fa08441e70ca809d05ed2ce0c292ce08792ca0a2801e05e92de079801905ec2a6440828a00792ce08792ca271817a00682fa31f918a69198ce09c822e3d382263bf94ce6b581164b14227065810a0ab421f15492ce08783064409a5604c421f4b3817a00b8fd60c182fa440918a09c896a09382ae03fc0fe061c0f202a417b00692ce0c295b608f82e625a8272154817a061823a48c80e3154803e14b848e038418700792ce254821e4b78f5e6fa961a267970e011417b02782e656d92ce254823e3f58272278818654b8f5e0ae82be05e805230980f26f2820e3d3883e0898efe76892c108fc23e006428f007828b03a809d08fc09e4b280ea1fa801d08ec6ae0b7420b042820d027c09e0a382d506bc07220b406306b8061043c1ae04340230828021083c20e00840b302c802103dc0f6008410b0428021089c88a008422321f802107ec1fa0084167059802105bc16e00840f303c802103fc0fe00840bb02e8201086c6360aa41bb06e83d906fc9ca06f42071d5872901bc7b601b41ff21d806d07dc78a01b41eb1e3806d077c77e01b41db1de806d075caea01b41d31e5806d073c79201b40f703d806d03ec0fa01b4107041806d072c96601b411f1cf806d02dc0b60c5811e3609b01060c18213941c75a280a22a897ba0549af1012c20600840372808c8e24f403300c808a00d8a9a6c49a56012836200a403700c940a0a888dd00cc08a0c3940a63697ba06a84ce259800a03a80320a2810e00d81dd070cf5e09741771328862095401f0079375023ceea6a58019013c03a006401f4e084ea0c2802205d84ea0be91ae4088306449830a008823e4d4933a2728846023806e007894e4e4804e49593ba4ac837e32c408f13a82fa46b90220c191260c2802208f93524ce88462239692023815a003823a00b40db0d180d906dc1ea0709859005c1ae005419725b806d056d9c61b68405036ca562938a3e09080320d982f20cc8a562938a3e05682020cc80222c88b1a26380da61d81ca6714083020803d062c8fa06c872e0a6415314e8535051c1fe06d8021050d23e2169249030c1a205f40ab09c80a5024c35a46140832b8801901ec21a029400f0ed8be22fc8bfa003808200f400f10c844e0cd8412073802211b881610580aa69a8f2236f807a00340832fe8bf22f8809202081420ee845207d80c200841432fc80922fe8be210b8466120841e0cd814611740c3024803e0e781fa06b83ba11a8452109849220580c2050843e12a833638b843a106414310f86d60cd847a106858222e8b0e0e58e262a98501001c4de00140b3223806d029d0c60ad407b062801901cc73a01b4023029822242581d6029822242990963e4907e19080b20088152417814242289ca0be906609c801a254807201e90920718846) (ReplayFast.packedGroup 6 0x3ad8e4a04e82825cd88fe09f816a15b400f0018016001801206d800d004c1e61ab8006009805626f8d5a3218c8e022400f1ab82e1002c016001c1e6004800a001800e008805e006801e092822a27391960498952035810a039885a00f8ef62b88eaa6088a21008c1e60038006002801200883ee0a2801e049812a04281be00f801a1238ae2092822a45f885a01d8091008c0120a28031003c012000800e17e828d003c022002800e26084cd008c1e6002800e2608006004810a6d183ee00f8e1e12383fe006814248f924a48b83ae0a281be0d6400f000800a017801200785fa00381c6008400700180b208340070018046012802e11d805a00a402f079802d012c1e60118006012802f0548a8600b8069012c0121b680520024047001800a00480461b6804a014c052670404b054820d011c01201184c610083f6054876a056404700480060068232128815200ac00e01240071c08006011870200280121b6802a014c05e00c40470048ade01180521b697f61d8806e05640531c08005011c012002805e016801e0128062003402f05b8049002c02e4de81e600b801227d932e402900602083c602693461f0808e4ee80024a99bae3208f7e3e08f863e28eaa3748e523af807a20f80b270487365da8b7a2df809e00280d607e80fe446826625796520ba8eda0a584be578806602d400b079808e00493ba4a980026eb8f7e3e28f823aa8e5227d8c8201e80b23e18ebe4cb900602693461f0883e704976a2de8b7e0278f8e3a58cbe0f190c6051816e00281660f0805226782b24ff883a4d6804604d911a09996521b7836e0a480d23159485027c1e602c883e398800232f80124ee92a6401809a4d183c64cb809e051816e00281660f0899e0ac93fe086935a01181364468266257965245a80de181409f1cd883e4a98c820b1900627d80d607e80fe446826625796523b6877606e86da125407b07993ba4a9900602693464cb801208380fe446826601e95261cd895e3b6849a1b696e9023c08e492409b02e80c2008807e05882c2027408f401801a00f808e2568ae239d8001023c0b201ec022083807e05980f601e4083087802f079802e04a81e600b81f2079802e02093264cf827202382de000863232f809a4ee819248f409b079802e4cf800232f8f5e0ac899e023894e02093262138fee004929a03f9bae32c820e3df942e0268e6204d821a011408302e802e008820e01f8081027c16202940830798fee07c818604a402f00489ca00b82fa04991b2023885a00f96ee006402f02089ca004802e4ee80020279356032929e32f885a2538cb1027d0c602e80c208f802201f96f2134402f00480be02780ba03090c601f80ce0398eee0c18ea203682723d780f20b789ba02a863220c802e40a40db0ec8f9a43d84d2195802f2de802d033c0ba00481ae02389ba1f4839a0f0409f020809e032c012023831d027c0824909356216809d02fc08200880ba4d5802202e924220f809f272804f0138001020c09e00880b20398eee3a8808200480020068ece0ec409f1f089ca211814a004808202780b203680e5027c09e0838306049807e3e68119020c8461f089ca02380e63bc8eb21fb808e0398ef63aa894e211814a05180d60208775027c02205280e9023c0b208240130798256004828202784ca023814a02f80ea08240bf07980120a084ca095801a25496223bd8eea00e81e208d80b1004c012027814e03f80c1027c1260798256097895600e81e2132809e20f80ba02c9da20a08eee1f080ca1cd8e4a3ad8ea22078b7a03381220d4801a05a818e13c409f0798256023814a05384ca00e80be03a828203080a2431807e027818103ac0e63bc8eb221689ca1f087ed02fc25603a825e25580bd03ac08e05380c206b90c601f80f60d340bf07984ca09589ca023814a0a080be1f09622036cef23ac87ed033dbae000408f079803e00e81e2132825600880b2039808e3bd40cb0b3871d00ec01a00480020a180c604893ba13c825607984ca272803a02f885a0b489ba20f81ad031c43600440c302e820d02fc1e613288460a0409f05e809d001c00602740a3045809d025c25a027408b090809d01dd6d2027406f541809d017cd5e027405b2ff809d015cbae02740430578f5e0054037032840d00cc062007402b67097f61d999c9004c26a04f400b02681a2026801200f80a2036802a00c8ad6002902e051400b028803e004802a03680320e0800a0e18a9200d81ce0108111002c00a04c40370048a9200f802a29080a203680320e080362b483862b58a4a24f805a0bc805601481660a7810d016c36a015c26e133403702888b2229836a07d4033292809a2a480a24308c3a50c81a600c8ada00d80be047403300c8a4a2a4805500cc2ee00c40570308c0202740370a794320268a922b68056047806a202802100ac09a004803e2a480a2036802a4308c3a017803613380420a8829e01688a6069837a040405b24f81de0318caa01a4037))) (q (q (ReplayFast.packedGroup 3 0x384ca1f0800a04889f6001801e3df8f8a3bf8256272962200088ea32f8ed60ac8041007c01e009402332f8001007c00e00281220009bae28d81e1004c1e600384ca09580e63bb8ea2001801600281220009bae4ee81e1003c006007800a0a28292003817e00d8005003c1e6005815e09c9b2a285807e02b400b006800a00982720c4801200180220a2800d007c30a001400f00480060c28012003800a000801e17e802606582724a980e249240230c2800e00192a60089249009c15e0014023021803d004c00a02881e603181e2006825625484ca001800e05d9da231f8eee) (ReplayFast.packedGroup 2 0x589f6095826a272813e00880026eb86663df830275588ea3b582b2070401b0038039004c01a079800a003812231e801600480fa13282560398ef63ba9bbe00f4017079800e05d8005004c1e600384ca09589ca00484f2002804e04840130038012005828201c8095005c00600581e6)) (ReplayFast.packedGroup 1 0x79800e132800a0488006004828200681e232087c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1372:=zu 26 0 [24,30,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25317 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u118 Z1131 118),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1985 118),(zp false [3,29,33] [] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z180,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z180,Z180⟩,⟨Z1326,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1326,Z1326⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u118 (zu 61 1 [57,53,45] (by decide)) 118)⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨Z1532,(zp false [5,51] [46] 0 1 (by decide)),Z1532,Z1532⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,30,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1731,(zp false [24,29] [46] 0 1 (by decide)),Z1731,Z1731⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u84 84) u124 124),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u93 93),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1159,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u93 93),Z1159,Z1159⟩,⟨Z2050,(R (zp false [6,17,29] [] 0 0 (by decide)) u71 71),Z2050,Z2050⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u22 22) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1350,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1350,Z1350⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z495,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1576,(zp false [9,18] [46] 0 1 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.2.2.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u118 (zu 53 1 [52,37,21] (by decide)) 118),(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z1197 u71 71) u88 88),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2087,(zp false [9,17,51] [] 0 0 (by decide)),Z2087,Z2087⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z296,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z296,Z296⟩,⟨(R u92 Z1391 92),(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u112 112) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 0 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1592,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1592,Z1592⟩,bk113.1.2.2.1.2.1,(m.conC 5 (by decide))⟩,⟨⟨Z980,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z980,Z980⟩,⟨Z1873,(zp false [51,54] [46] 0 1 (by decide)),Z1873,Z1873⟩,(zu 54 0 [62,38,22] (by decide)),(zb 62 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1278,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1278,Z1278⟩,⟨Z2176,(zp false [17,20,29] [] 0 0 (by decide)),Z2176,Z2176⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 Z358 16),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(zp false [3,54] [46] 0 1 (by decide)),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u109 Z2328 109),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 9 0 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1623,(zp false [20,54] [46] 0 1 (by decide)),Z1623,Z1623⟩,bk113.2.1.2.1.2.1,(zb 38 5 (by decide))⟩,⟨⟨Z1008,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1008,Z1008⟩,⟨bk45.1.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 54 1 [62,38,22] (by decide)),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u56 56) u78 78),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z1142 u88 88),(R (zp true [14,37,55] [] 0 0 (by decide)) u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(zp false [3,30,39] [] 0 0 (by decide)),Z1996,Z1996⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z190 u84 84),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1335 92),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk107.2.1.1.1.1,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1558,(R (zp false [6,17] [46] 0 1 (by decide)) u71 71),Z1558,Z1558⟩,⟨bk49.1.1.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 19 3 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1768,(zp false [24,54] [46] 0 1 (by decide)),Z1768,Z1768⟩,bk49.2.1.2.2.2.1,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [21,62] [16] 1 0 (by decide)) u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1164,Z1164⟩,⟨Z2056,(R (R (zp false [6,23,30] [] 0 0 (by decide)) u71 71) u88 88),Z2056,Z2056⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R Z269 u14 14),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,(zp true [31,38,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z505,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z505,Z505⟩,⟨Z1580,(zp false [9,33] [46] 0 1 (by decide)),Z1580,Z1580⟩,bk113.1.1.2.2.2.2,(zb 26 2 (by decide))⟩,⟨⟨Z926,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨Z1833,(zp false [30,33] [46] 0 1 (by decide)),Z1833,Z1833⟩,(R u118 (zu 53 1 [55,61,21] (by decide)) 118),(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1207,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1207,Z1207⟩,⟨(R Z2096 u112 112),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z308,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z308,Z308⟩,⟨(R u92 Z1395 92),(zp false [3,17] [46] 0 1 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 3 (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1605,(zp false [18,29] [46] 0 1 (by decide)),Z1605,Z1605⟩,(R u118 bk113.1.2.2.2.1 118),(zb 31 4 (by decide))⟩,⟨⟨(R Z985 u84 84),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1878,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z1878,Z1878⟩,(R (zl 54 0 [55,50,62,38,22] (by decide)) u56 56),(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1304,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),Z1304,Z1304⟩,⟨Z2201,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2201,Z2201⟩,bk109.2.2.2.2.2.1⟩,⟨⟨Z363,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z363,Z363⟩,⟨Z1474,(zp false [5,9] [46] 0 1 (by decide)),Z1474,Z1474⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u93 93),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u16 Z1628 16),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,bk113.2.1.1.2.2.2,(zb 41 4 (by decide))⟩,⟨⟨(R Z1064 u22 22),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 54 1 [55,52,62,38,22] (by decide)),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1151,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u124 124),Z1151,Z1151⟩,⟨Z2018,(zp false [3,39,54] [] 0 0 (by decide)),Z2018,Z2018⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1342,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1342,Z1342⟩,⟨bk107.1.2.2.1.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp false [6,29] [46] 0 1 (by decide)) u71 71),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 4 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1778,(zp false [29,30] [40] 0 0 (by decide)),Z1778,Z1778⟩,(R u118 bk113.2.2.1.1.2.1 118),(zb 54 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [7,11,28] [] 0 0 (by decide)) u93 93),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1168,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u84 84),Z1168,Z1168⟩,⟨Z2064,(R (zp false [6,29,51] [] 0 0 (by decide)) u71 71),Z2064,Z2064⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1381 u28 28),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1584,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1584,Z1584⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 28 1 (by decide))⟩,⟨⟨(R Z932 u84 84),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,(zp false [30,57] [46] 0 1 (by decide)),Z1850,Z1850⟩,(R u118 (zu 53 1 [49,37,21] (by decide)) 118),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1223 u22 22) u56 56),(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z323,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z323,Z323⟩,⟨(R u92 Z1442 92),(zp false [3,24] [46] 0 1 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk109.2.1.1.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1615,(R (zp false [18,63] [40] 0 0 (by decide)) u64 64),Z1615,Z1615⟩,bk113.1.2.1.2.1,(zb 33 4 (by decide))⟩,⟨⟨Z992,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u84 84),Z992,Z992⟩,⟨Z1883,(zp false [3,5,39] [] 0 0 (by decide)),Z1883,Z1883⟩,(zu 54 1 [55,50,62] (by decide)),(R (zp true [11,21] [16] 1 0 (by decide)) u22 22)⟩⟩,⟨⟨⟨Z162,(R (zp true [7,38,55] [] 0 0 (by decide)) u56 56),Z162,Z162⟩,⟨Z1312,(R (R (zp true [21,59,62] [] 0 0 (by decide)) u22 22) u124 124),Z1312,Z1312⟩,⟨Z2205,(zp false [17,24,57] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z367 16),(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1487,(R (zp false [5,23] [40] 0 0 (by decide)) u88 88),Z1487,Z1487⟩,⟨bk109.2.1.2.2.2.1,(zp false [24,30,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨(R Z776 u71 71),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u92 Z1652 92),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,(zu 51 0 [59,35,19] (by decide)),(zb 44 1 (by decide))⟩,⟨⟨(R Z1090 u93 93),(zp true [14,25,61] [] 0 0 (by decide)),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1950,(zp false [3,20,39] [] 0 0 (by decide)),Z1950,Z1950⟩,(R u118 (zu 55 1 [54,53,63] (by decide)) 118),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [19,25] [16] 1 0 (by decide)) u84 84),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1155,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1155,Z1155⟩,⟨(R Z2046 u71 71),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u71 71) u88 88),(R Z2046 u71 71),(R Z2046 u71 71)⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 Z1346 92),(zp true [26,31,41] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R Z480 u14 14),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1572,(R (zp false [6,51] [46] 0 1 (by decide)) u71 71),Z1572,Z1572⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 23 1 (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z883,Z883⟩,⟨Z1784,(zp false [29,39] [46] 0 1 (by decide)),Z1784,Z1784⟩,(R u118 (zu 53 1 [52,55,61] (by decide)) 118),(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1189,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u84 84),Z1189,Z1189⟩,⟨Z2079,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u71 71),Z2079,Z2079⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z286,(R (zp true [11,55,62] [] 0 0 (by decide)) u56 56),Z286,Z286⟩,⟨(R u92 Z1387 92),(R (zp true [37,38,55] [] 0 0 (by decide)) u56 56),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.1.2.2.2.1,(zp false [20,24,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1588,(zp false [17,51] [46] 0 1 (by decide)),Z1588,Z1588⟩,bk49.1.2.2.2.2.2,(zb 29 0 (by decide))⟩,⟨⟨Z941,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z941,Z941⟩,⟨Z1859,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z1859,Z1859⟩,(R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118),(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,14,55] [] 0 0 (by decide)) u56 56),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1254,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z354,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z354,Z354⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(zp false [3,39] [40] 1 0 (by decide)),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 5 3 (by decide))⟩,⟨⟨Z618,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨(R Z1619 u93 93),(zp false [20,30] [46] 0 1 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,bk49.2.1.1.1.2.2,(zb 37 1 (by decide))⟩,⟨⟨Z999,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z999,Z999⟩,⟨Z1887,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u71 71),Z1887,Z1887⟩,(zu 54 1 [55,38,22] (by decide)),(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z172,(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z172,Z172⟩,⟨Z1316,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1316,Z1316⟩,⟨bk43.2.1.1.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u118 (zu 61 1 [60,53,29] (by decide)) 118)⟩,⟨⟨Z372,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z372,Z372⟩,⟨Z1519,(zp false [5,30] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 47 1 (by decide))⟩,⟨⟨Z1127,(R (zp true [14,26,55] [] 0 0 (by decide)) u56 56),Z1127,Z1127⟩,⟨(R u118 Z1975 118),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u118 (zu 55 1 [53,51,63] (by decide)) 118),(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u118 Z1139 118),(R (zp true [14,31,55] [] 0 0 (by decide)) u56 56),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1986 118),(zp false [3,29,39] [] 0 0 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z182,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z182,Z182⟩,⟨Z1327,(zp true [22,31,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u118 (zu 61 1 [57,53,29] (by decide)) 118)⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨(R (R Z1540 u14 14) u22 22),(zp false [5,54] [46] 0 1 (by decide)),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1742,(zp false [24,30] [40] 0 0 (by decide)),Z1742,Z1742⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u84 84) u124 124),(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [21,28] [32] 0 1 (by decide)) u22 22) u93 93),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1160,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1160,Z1160⟩,⟨Z2051,(R (zp false [6,18,30] [] 0 0 (by decide)) u71 71),Z2051,Z2051⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z244 u71 71),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1352,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1352,Z1352⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z499,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z499,Z499⟩,⟨Z1577,(zp false [9,20] [46] 0 1 (by decide)),Z1577,Z1577⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 25 2 (by decide))⟩,⟨⟨(R Z906 u22 22),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u118 (zu 53 1 [55,49,61] (by decide)) 118),(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R (R Z1198 u71 71) u88 88),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u93 93),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2088,(zp false [9,17,57] [] 0 0 (by decide)),Z2088,Z2088⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z297 u78 78),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1392 92),(zp false [3,5] [46] 0 1 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1593,(zp false [18,20] [46] 0 1 (by decide)),Z1593,Z1593⟩,bk113.1.2.1.2.2.2,(zb 31 0 (by decide))⟩,⟨⟨Z981,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z981,Z981⟩,⟨Z1875,(zp false [51,57] [46] 0 1 (by decide)),Z1875,Z1875⟩,(R (zl 54 0 [55,52,50,62,22] (by decide)) u56 56),(zb 62 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u84 84),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1279,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z1279,Z1279⟩,⟨Z2178,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2178,Z2178⟩,bk109.2.2.2.1.2.1⟩,⟨⟨Z359,(R (R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u93 93),Z359,Z359⟩,⟨Z1467,(zp false [3,57] [46] 0 1 (by decide)),Z1467,Z1467⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z724,Z724⟩,⟨(R Z1624 u93 93),(zp false [20,57] [46] 0 1 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,bk113.2.1.2.1.1,(zb 41 0 (by decide))⟩,⟨⟨(R Z1014 u28 28),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨bk109.1.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zl 54 1 [55,52,50,62,38] (by decide)),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u56 56) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R (zp true [14,38,55] [] 0 0 (by decide)) u56 56),Z1148,Z1148⟩,⟨Z2006,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2006,Z2006⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z191 u84 84),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1336 92),(zp true [25,26,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,20,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z406,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z406,Z406⟩,⟨Z1560,(R (zp false [6,18] [46] 0 1 (by decide)) u71 71),Z1560,Z1560⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1771,(zp false [24,57] [46] 0 1 (by decide)),Z1771,Z1771⟩,bk49.2.1.2.2.1,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [25,26] [16] 1 0 (by decide)),Z35,Z35⟩,⟨Z1165,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),Z1165,Z1165⟩,⟨Z2058,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u71 71) u88 88),Z2058,Z2058⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨(R Z270 u22 22),(zp true [11,26,31] [] 0 0 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1371,(R (zp true [31,38,55] [] 0 0 (by decide)) u56 56),Z1371,Z1371⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,30,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1581,(zp false [9,51] [46] 0 1 (by decide)),Z1581,Z1581⟩,bk113.1.1.2.2.2.1,(zb 26 4 (by decide))⟩,⟨⟨Z927,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z927,Z927⟩,⟨Z1837,(zp false [30,39] [46] 0 1 (by decide)),Z1837,Z1837⟩,(R u118 (zu 53 1 [55,37,21] (by decide)) 118),(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1209,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u93 93),Z1209,Z1209⟩,⟨(R Z2097 u112 112),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z310,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z310,Z310⟩,⟨Z1397,(zp false [3,18] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1606,(zp false [18,30] [46] 0 1 (by decide)),Z1606,Z1606⟩,(R u118 bk113.1.2.2.1.2.2 118),(zb 31 5 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1879,Z1879⟩,(zu 54 1 [55,52,62] (by decide)),(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (zp true [7,31,55] [] 0 0 (by decide)) u56 56),Z141,Z141⟩,⟨(R Z1305 u93 93),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u22 22) u124 124),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2202,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2202,Z2202⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z364 16),(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1475,(zp false [5,17] [46] 0 1 (by decide)),Z1475,Z1475⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,29,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1633 16),(R (zp false [23,30] [40] 0 0 (by decide)) u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,bk113.2.1.1.1.2.1,(zb 42 2 (by decide))⟩,⟨⟨(R Z1065 u22 22),(zp true [14,25,41] [] 0 0 (by decide)),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1939,(zp false [3,18,39] [] 0 0 (by decide)),Z1939,Z1939⟩,(zl 54 1 [55,50,62,38,22] (by decide)),(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1152,(R (zp true [14,55,61] [] 0 0 (by decide)) u56 56),Z1152,Z1152⟩,⟨Z2020,(zp false [3,39,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(m.sepC 57 (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1343,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1569 u78 78) u93 93),(R (zp false [6,30] [46] 0 1 (by decide)) u71 71),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1780,(zp false [29,30] [46] 0 1 (by decide)),Z1780,Z1780⟩,(R u118 bk113.2.2.1.1.1 118),(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1173,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1173,Z1173⟩,⟨Z2067,(R (zp false [6,29,54] [] 0 0 (by decide)) u71 71),Z2067,Z2067⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨Z276,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z276,Z276⟩,⟨(R Z1382 u28 28),(R (zp true [35,38,55] [] 0 0 (by decide)) u56 56),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1585,(zp false [17,24] [46] 0 1 (by decide)),Z1585,Z1585⟩,(m.sepC 49 (by decide)),(zb 28 2 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),Z1853,Z1853⟩,(R u118 (zu 53 1 [61,37,21] (by decide)) 118),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z87,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z87,Z87⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,29,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z324,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z324,Z324⟩,⟨(R u92 Z1445 92),(zp false [3,29] [46] 0 1 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 5 0 (by decide))⟩,⟨⟨(R u92 Z607 92),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1616,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z1616,Z1616⟩,(m.sepC 50 (by decide)),(zb 33 5 (by decide))⟩,⟨⟨Z993,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1884,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u71 71) u88 88),Z1884,Z1884⟩,(zu 54 1 [55,50,22] (by decide)),(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z164,Z164⟩,⟨Z1313,(zp true [22,25,31] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2206,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2206,Z2206⟩,(R (R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54) u64 64)⟩,⟨⟨Z369,(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),Z369,Z369⟩,⟨Z1489,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1489,Z1489⟩,⟨bk109.2.1.2.1.2,(zp false [24,30,54] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 15 0 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1658 92),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R (zl 51 0 [50,49,55,35,19] (by decide)) u56 56),(zb 44 4 (by decide))⟩,⟨⟨Z1091,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1091,Z1091⟩,⟨Z1956,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z1956,Z1956⟩,(R u118 (zu 55 1 [54,53,39] (by decide)) 118),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1156,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),Z1156,Z1156⟩,⟨(R Z2047 u71 71),(R (zp false [5,6,39] [] 0 0 (by decide)) u71 71),(R Z2047 u71 71),(R Z2047 u71 71)⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1347 92),(zp true [26,31,62] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1573,(R (zp false [6,54] [46] 0 1 (by decide)) u71 71),Z1573,Z1573⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 23 2 (by decide))⟩,⟨⟨Z898,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z898,Z898⟩,⟨bk43.1.1.2.1.2.2,(zp false [29,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R u118 (zu 53 1 [52,55,21] (by decide)) 118),(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1192,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1192,Z1192⟩,⟨Z2081,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u71 71),Z2081,Z2081⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z289,(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z289,Z289⟩,⟨(R u92 Z1388 92),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.1.1.1,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1589,(zp false [17,54] [46] 0 1 (by decide)),Z1589,Z1589⟩,bk49.1.2.2.2.2.1,(zb 29 2 (by decide))⟩,⟨⟨Z957,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z957,Z957⟩,⟨Z1862,(zp false [39,51] [46] 0 1 (by decide)),Z1862,Z1862⟩,(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u22 22) u84 84),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1255,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u124 124),Z1255,Z1255⟩,⟨Z2155,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2155,Z2155⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z355 16),(R (R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp false [3,39] [46] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk109.1.2.1.2.1,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 5 4 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1620 u93 93),(zp false [20,33] [46] 0 1 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,bk49.2.1.1.1.2.1,(zb 38 0 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u124 124),Z1001,Z1001⟩,⟨Z1888,(zp false [3,9,39] [] 0 0 (by decide)),Z1888,Z1888⟩,(zu 54 1 [52,62,22] (by decide)),(R (R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),Z174,Z174⟩,⟨Z1317,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1317,Z1317⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u118 (zu 61 1 [63,57,53] (by decide)) 118)⟩,⟨⟨(R u16 Z373 16),(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1520,(zp false [5,30] [46] 0 1 (by decide)),Z1520,Z1520⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,30,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 3 (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,(R (R (zl 51 1 [50,49,55,59,19] (by decide)) u84 84) u124 124),(zb 47 2 (by decide))⟩,⟨⟨(R u118 Z1128 118),(zp true [14,26,62] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1976,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z1976,Z1976⟩,(R u118 (zu 55 1 [53,51,39] (by decide)) 118),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u118 Z1140 118),(zp true [14,31,62] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1988 118),(zp false [3,29,51] [] 0 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z185,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z185,Z185⟩,⟨(R Z1333 u28 28),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨(R (R Z1545 u14 14) u22 22),(zp false [5,57] [46] 0 1 (by decide)),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R Z2456 u64 64),(zp false [29,33,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1754,(zp false [24,30] [46] 0 1 (by decide)),Z1754,Z1754⟩,(m.sepC 52 (by decide)),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1162,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),Z1162,Z1162⟩,⟨Z2053,(R (zp false [6,20,29] [] 0 0 (by decide)) u71 71),Z2053,Z2053⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z247,(zp true [11,22,31] [] 0 0 (by decide)),Z247,Z247⟩,⟨Z1353,(zp true [31,35,38] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk43.2.1.2.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z500,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z500,Z500⟩,⟨Z1578,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z1578,Z1578⟩,⟨bk113.1.1.2.1.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 26 0 (by decide))⟩,⟨⟨Z907,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z907,Z907⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R u118 (zu 53 1 [55,49,21] (by decide)) 118),(zb 59 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2091,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2091,Z2091⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z298 u78 78),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1393 92),(R (zp false [3,6] [46] 0 1 (by decide)) u71 71),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 0 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1603,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1603,Z1603⟩,bk113.1.2.1.2.2.1,(zb 31 1 (by decide))⟩,⟨⟨(R Z983 u84 84),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1876,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z1876,Z1876⟩,(R (zl 54 0 [55,52,50,38,22] (by decide)) u56 56),(zb 62 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1301 u93 93),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2195,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2195,Z2195⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u16 Z361 16),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1468,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1468,Z1468⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1625,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1625,Z1625⟩,bk113.2.1.1.2.1,(zb 41 1 (by decide))⟩,⟨⟨Z1042,(R (zp true [14,22,55] [] 0 0 (by decide)) u56 56),Z1042,Z1042⟩,⟨bk109.1.1.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zl 54 1 [55,52,50,62,22] (by decide)),(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1149,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨Z2012,(zp false [3,33,39] [] 0 0 (by decide)),Z2012,Z2012⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z194,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z194,Z194⟩,⟨(R u92 Z1337 92),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u22 22) u56 56) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1563,(R (zp false [6,20] [46] 0 1 (by decide)) u71 71),Z1563,Z1563⟩,⟨bk49.1.1.1.1.2.1,(zp false [29,39,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1772,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z1772,Z1772⟩,(R u118 bk113.2.2.1.2.1 118),(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1166,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1166,Z1166⟩,⟨Z2060,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u71 71) u88 88),Z2060,Z2060⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1372,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u112 112),Z1372,Z1372⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1582,Z1582⟩,bk113.1.2.1.1.2.2,(zb 26 5 (by decide))⟩,⟨⟨(R Z930 u84 84),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1838,(zp false [30,51] [46] 0 1 (by decide)),Z1838,Z1838⟩,(R u118 (zu 53 1 [49,61,37] (by decide)) 118),(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1218,(R (zp true [21,25,35] [] 0 0 (by decide)) u22 22),Z1218,Z1218⟩,⟨(R Z2099 u112 112),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z320,(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨Z1412,(zp false [3,20] [46] 0 1 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.1.1.1,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1607,(zp false [18,51] [46] 0 1 (by decide)),Z1607,Z1607⟩,bk113.2.1.1.1.1,(m.conC 11 (by decide))⟩,⟨⟨Z988,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z988,Z988⟩,⟨Z1881,(R (zp false [3,5,6] [] 0 0 (by decide)) u71 71),Z1881,Z1881⟩,(zu 54 1 [55,52,38] (by decide)),(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (zp true [7,35,55] [] 0 0 (by decide)) u56 56),Z160,Z160⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112) u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2203,(zp false [17,24,29] [] 0 0 (by decide)),Z2203,Z2203⟩,(R (R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54) u64 64)⟩,⟨⟨Z365,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z365,Z365⟩,⟨Z1477,(zp false [5,18] [46] 0 1 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.2.1.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u16 Z1639 16),(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 42 4 (by decide))⟩,⟨⟨Z1071,(R (zp true [14,25,55] [] 0 0 (by decide)) u56 56),Z1071,Z1071⟩,⟨Z1943,(zp false [3,18,51] [] 0 0 (by decide)),Z1943,Z1943⟩,(zl 54 1 [52,50,62,38,22] (by decide)),(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1153,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨Z2043,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2043,Z2043⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨bk1.2.1.2.2.2.2,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u92 Z1344 92),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z455,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z455,Z455⟩,⟨(R (R Z1570 u78 78) u93 93),(R (zp false [6,33] [46] 0 1 (by decide)) u71 71),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk113.1.1.1.2.1,(zp false [29,54,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1781,(zp false [29,33] [46] 0 1 (by decide)),Z1781,Z1781⟩,bk113.2.2.1.2.2.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1185,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1185,Z1185⟩,⟨Z2076,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u71 71),Z2076,Z2076⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z277,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z277,Z277⟩,⟨(R Z1383 u28 28),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.2.1.1,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1586,(zp false [17,29] [46] 0 1 (by decide)),Z1586,Z1586⟩,bk49.1.2.1.2.2.1,(zb 28 4 (by decide))⟩,⟨⟨Z934,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z934,Z934⟩,⟨Z1856,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z1856,Z1856⟩,(R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),Z88,Z88⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u56 56),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z325,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z325,Z325⟩,⟨(R u92 Z1451 92),(zp false [3,30] [46] 0 1 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1617,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1617,Z1617⟩,bk49.2.1.2.1.2.1,(zb 35 2 (by decide))⟩,⟨⟨Z995,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z995,Z995⟩,⟨Z1885,(R (zp false [3,6,29] [] 0 0 (by decide)) u71 71),Z1885,Z1885⟩,(zu 54 1 [55,62,38] (by decide)),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z166,Z166⟩,⟨Z1314,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1314,Z1314⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R (R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54) u64 64)⟩,⟨⟨(R u16 Z370 16),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1490,(zp false [5,29] [40] 0 0 (by decide)),Z1490,Z1490⟩,⟨Z2382,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z2382,Z2382⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1664 92),(R (zp false [23,39] [40] 0 0 (by decide)) u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,(zu 51 1 [50,55,35] (by decide)),(m.conC 4 (by decide))⟩,⟨⟨(R Z1093 u93 93),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1965,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z1965,Z1965⟩,(zu 55 1 [54,51,63] (by decide)),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [21,22] [16] 1 0 (by decide)) u22 22),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1157,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u84 84),Z1157,Z1157⟩,⟨(R Z2048 u71 71),(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),(R Z2048 u71 71),(R Z2048 u71 71)⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1348 92),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z488,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z488,Z488⟩,⟨Z1574,(R (R (zp false [6,63] [46] 0 1 (by decide)) u64 64) u71 71),Z1574,Z1574⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 23 4 (by decide))⟩,⟨⟨Z899,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z899,Z899⟩,⟨bk107.1.1.2.1.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u118 (zu 53 1 [52,61,37] (by decide)) 118),(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2082,(zp false [9,17,24] [] 0 0 (by decide)),Z2082,Z2082⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R Z294 u78 78),(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1389 92),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,29,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1590,(zp false [17,57] [46] 0 1 (by decide)),Z1590,Z1590⟩,bk49.1.2.1.1.2.2,(zb 29 3 (by decide))⟩,⟨⟨Z958,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z958,Z958⟩,⟨Z1866,(zp false [39,54] [46] 0 1 (by decide)),Z1866,Z1866⟩,(m.sepC 54 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1260,(R (R (zp true [21,28,35] [] 0 0 (by decide)) u22 22) u93 93),Z1260,Z1260⟩,⟨Z2174,(zp false [17,18,51] [] 0 0 (by decide)),Z2174,Z2174⟩,bk45.2.2.2.1.1⟩,⟨⟨Z356,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z356,Z356⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(zp false [3,39] [46] 0 1 (by decide)),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 6 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1621 u93 93),(zp false [20,39] [46] 0 1 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,bk113.2.1.2.1.2.2,(zb 38 2 (by decide))⟩,⟨⟨Z1002,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1002,Z1002⟩,⟨Z1889,(zp false [3,17,18] [] 0 0 (by decide)),Z1889,Z1889⟩,(zu 54 1 [50,62,22] (by decide)),(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),Z176,Z176⟩,⟨Z1324,(zp true [22,31,35] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨Z392,(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z392,Z392⟩,⟨Z1523,(zp false [5,33] [46] 0 1 (by decide)),Z1523,Z1523⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,30,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u84 84),(zb 47 3 (by decide))⟩,⟨⟨Z1129,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1129,Z1129⟩,⟨(R u118 Z1981 118),(zp false [3,24,39] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u118 (zu 55 1 [53,63,39] (by decide)) 118),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u118 Z1141 118),(R (zp true [14,35,55] [] 0 0 (by decide)) u56 56),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1991,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1991,Z1991⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R Z188 u84 84),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u92 Z1334 92),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u118 (zu 61 1 [53,45,29] (by decide)) 118)⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨Z1556,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z1556,Z1556⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1755,(zp false [24,33] [46] 0 1 (by decide)),Z1755,Z1755⟩,bk49.2.2.1.2.1,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u124 124),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1163,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1163,Z1163⟩,⟨Z2054,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u71 71) u88 88),Z2054,Z2054⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨(R (R Z268 u14 14) u22 22),(zp true [11,22,61] [] 0 0 (by decide)),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R (zp true [31,35,55] [] 0 0 (by decide)) u56 56),Z1358,Z1358⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z501,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),Z501,Z501⟩,⟨Z1579,(zp false [9,30] [46] 0 1 (by decide)),Z1579,Z1579⟩,bk113.1.2.1.1.1,(zb 26 1 (by decide))⟩,⟨⟨(R Z908 u22 22),(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨bk107.1.2.1.1.1,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,(R u118 (zu 53 1 [55,61,37] (by decide)) 118),(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1206,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u22 22) u124 124),Z1206,Z1206⟩,⟨Z2094,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2094,Z2094⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z299 u78 78),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1394 92),(zp false [3,9] [46] 0 1 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z565,Z565⟩,⟨Z1604,(zp false [18,24] [46] 0 1 (by decide)),Z1604,Z1604⟩,(R u118 bk113.1.2.2.2.2.1 118),(zb 31 2 (by decide))⟩,⟨⟨(R Z984 u84 84),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1877,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z1877,Z1877⟩,(R (zl 54 0 [55,52,62,38,22] (by decide)) u56 56),(zb 62 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1302 u93 93),(R (R (zp true [21,35,55] [] 0 0 (by decide)) u22 22) u56 56),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2199,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2199,Z2199⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z362 16),(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1471,(R (zp false [5,6] [46] 0 1 (by decide)) u71 71),Z1471,Z1471⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z750,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),Z750,Z750⟩,⟨Z1627,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z1627,Z1627⟩,bk113.2.1.1.1.2.2,(zb 41 2 (by decide))⟩,⟨⟨(R Z1063 u22 22),(zp true [14,22,61] [] 0 0 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(zl 54 1 [55,52,50,38,22] (by decide)),(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1150,(zp true [14,41,61] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2017,(zp false [3,39,51] [] 0 0 (by decide)),Z2017,Z2017⟩,bk113.2.2.2.2.2.2⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1340,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1340,Z1340⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,20,51] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (zp false [6,23] [46] 0 1 (by decide)) u71 71) u88 88),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1775,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z1775,Z1775⟩,(R u118 bk113.2.2.1.1.2.2 118),(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1167,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z1167,Z1167⟩,⟨Z2062,(R (zp false [6,29,30] [] 0 0 (by decide)) u71 71),Z2062,Z2062⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1377,(R (zp true [35,37,55] [] 0 0 (by decide)) u56 56),Z1377,Z1377⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z512,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z512,Z512⟩,⟨Z1583,(zp false [17,18] [46] 0 1 (by decide)),Z1583,Z1583⟩,bk113.1.2.1.1.2.1,(zb 28 0 (by decide))⟩,⟨⟨(R Z931 u84 84),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,(zp false [30,54] [46] 0 1 (by decide)),Z1849,Z1849⟩,(R u118 (zu 53 1 [49,61,21] (by decide)) 118),(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1222 u22 22),(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨(R Z2101 u112 112),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨Z321,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1440 92),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 3 2 (by decide))⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1608,(zp false [18,54] [46] 0 1 (by decide)),Z1608,Z1608⟩,bk113.1.2.2.2.2.2,(zb 33 2 (by decide))⟩,⟨⟨Z990,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z990,Z990⟩,⟨Z1882,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z1882,Z1882⟩,(zu 54 1 [55,52,22] (by decide)),(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (zp true [7,37,55] [] 0 0 (by decide)) u56 56),Z161,Z161⟩,⟨Z1307,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u22 22) u56 56) u124 124),Z1307,Z1307⟩,⟨Z2204,(zp false [17,24,30] [] 0 0 (by decide)),Z2204,Z2204⟩,(R (R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54) u64 64)⟩,⟨⟨Z366,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),Z366,Z366⟩,⟨Z1480,(zp false [5,20] [46] 0 1 (by decide)),Z1480,Z1480⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(m.sepC 51 (by decide)),(zb 44 0 (by decide))⟩,⟨⟨Z1072,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1072,Z1072⟩,⟨Z1944,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z1944,Z1944⟩,(R u118 (zu 55 1 [54,53,51] (by decide)) 118),(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1154,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨(R Z2044 u71 71),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R Z2044 u71 71),(R Z2044 u71 71)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u92 Z1345 92),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z459,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z459,Z459⟩,⟨(R Z1571 u78 78),(R (zp false [6,39] [46] 0 1 (by decide)) u71 71),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1782,(zp false [29,39] [40] 0 0 (by decide)),Z1782,Z1782⟩,bk113.2.1.2.2.2.1,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1187,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1187,Z1187⟩,⟨Z2078,(R (zp false [6,30,57] [] 0 0 (by decide)) u71 71),Z2078,Z2078⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z285,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z285,Z285⟩,⟨(R Z1385 u28 28),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1587,(zp false [17,30] [46] 0 1 (by decide)),Z1587,Z1587⟩,bk49.1.2.1.2.1,(zb 28 5 (by decide))⟩,⟨⟨Z936,(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u112 112),Z936,Z936⟩,⟨Z1858,(zp false [33,57] [46] 0 1 (by decide)),Z1858,Z1858⟩,(R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u124 124),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨Z353,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨(R u92 (R Z1460 u84 84) 92),(zp false [3,39] [40] 0 0 (by decide)),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨bk109.1.2.2.1.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1618,(zp false [20,29] [46] 0 1 (by decide)),Z1618,Z1618⟩,bk49.2.1.1.2.2.2,(zb 37 0 (by decide))⟩,⟨⟨Z996,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z996,Z996⟩,⟨Z1886,(R (zp false [3,6,39] [] 0 0 (by decide)) u71 71),Z1886,Z1886⟩,(zu 54 1 [55,62,22] (by decide)),(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z167,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z167,Z167⟩,⟨Z1315,(zp true [22,26,62] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,29,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u118 (zu 61 1 [60,57,53] (by decide)) 118)⟩,⟨⟨(R u16 Z371 16),(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1492,(zp false [5,29] [46] 0 1 (by decide)),Z1492,Z1492⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(zu 51 1 [49,55,35] (by decide)),(zb 47 0 (by decide))⟩,⟨⟨(R Z1094 u93 93),(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1967 u54 54),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R Z1967 u54 54),(R Z1967 u54 54)⟩,(zu 55 1 [54,51,39] (by decide)),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1158,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1158,Z1158⟩,⟨Z2049,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),Z2049,Z2049⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1349 92),(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2241 107),(zp false [18,24,30] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 62 1 [60,58,30] (by decide))⟩,⟨⟨Z489,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z489,Z489⟩,⟨Z1575,(zp false [9,17] [46] 0 1 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨(R Z904 u22 22),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(zp false [29,57] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R u118 (zu 53 1 [52,61,21] (by decide)) 118),(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1196 u88 88),(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,(zp false [9,17,29] [] 0 0 (by decide)),Z2085,Z2085⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R Z295 u78 78),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1390 92),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.1.2.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u56 56) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1591,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1591,Z1591⟩,(R u118 bk113.1.2.2.1.1 118),(zb 30 0 (by decide))⟩,⟨⟨Z959,(R (R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u56 56) u78 78) u124 124),Z959,Z959⟩,⟨Z1867,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z1867,Z1867⟩,(zu 54 0 [50,62,38] (by decide)),(zb 62 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1266,(R (R (zp true [21,28,38] [] 0 0 (by decide)) u22 22) u93 93),Z1266,Z1266⟩,⟨Z2175,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2175,Z2175⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z357,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z357,Z357⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(zp false [3,51] [46] 0 1 (by decide)),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk109.2.1.2.1.1,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1622 u93 93),(zp false [20,51] [46] 0 1 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,bk113.2.1.2.2.1,(zb 38 3 (by decide))⟩,⟨⟨Z1005,(zp true [14,22,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1890,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z1890,Z1890⟩,(zu 54 1 [50,38,22] (by decide)),(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z178,Z178⟩,⟨Z1325,(zp true [22,31,41] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u118 (zu 61 1 [63,53,29] (by decide)) 118)⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1526,(zp false [5,39] [46] 0 1 (by decide)),Z1526,Z1526⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,30,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u16 Z794 16),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,(R (R (zl 51 1 [50,49,59,35,19] (by decide)) u84 84) u124 124),(zb 47 4 (by decide))⟩,⟨⟨(R u118 Z1130 118),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1982,(zp false [3,29,30] [] 0 0 (by decide)),Z1982,Z1982⟩,(zu 55 1 [51,63,39] (by decide)),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
