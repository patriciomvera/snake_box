import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s17244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651063988282) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 7379562420672666271798) (lf 57727112241189) (lf 57727112241189)) (lf 123709085573321) (lf 8121147495)) (node (node (lf 84122371432581) (lf 1116976278524887064) (lf 84122371432581) (lf 84122371432581)) (node (lf 100617462112403) (lf 116011631378500) (lf 100617462112403) (lf 100617462112403)) (lf 8120901705) (lf 3457297)) (node (node (lf 10035389090457605750792) (lf 864791188308672540) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3959791645) (lf 81373255860236) (lf 3959791645) (lf 3959791645)) (lf 1876163) (lf 3359067)) (node (node (lf 88520954912905) (lf 9372026947921477763116) (lf 88520954912905) (lf 88520954912905)) (node (lf 128106595147913) (lf 134151425392676) (lf 128106595147913) (lf 128106595147913)) (lf 1925323) (lf 1144021517937393688))) (node (node (node (lf 1597579) (lf 927853686511222860) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 1144030862041055290) (lf 92919941079177) (lf 92919941079177)) (lf 8855378520966094717072) (lf 13872496543863466164280)) (node (node (lf 9597722763) (lf 123155503644696) (lf 9597722763) (lf 9597722763)) (node (lf 7852171301) (lf 14160429104) (lf 7852171301) (lf 7852171301)) (lf 614427) (lf 3211559)) (node (node (lf 3422773267) (lf 7084369471799921393704) (lf 3422773267) (lf 3422773267)) (node (lf 1581121) (lf 114358605185036) (lf 1581121) (lf 1581121)) (lf 15638241477) (lf 3375473)) (node (node (lf 10805797015) (lf 139650191573046) (lf 10805797015) (lf 10805797015)) (node (lf 13893214411) (lf 130853293113386) (lf 13893214411) (lf 13893214411)) (lf 69826572574827) (lf 92369915953192))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 9150666030031676768320) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 9003002018649834406084) (lf 2089211)) (node (node (lf 81000834017446539126980612) (lf 1116976278525132824) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220062870) (lf 14161674320) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321741) (lf 3408193)) (node (node (lf 117110136283283) (lf 113261241024556) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111747322053) (lf 130851816718356) (lf 117111747322053) (lf 117111747322053)) (lf 16040911047) (lf 3416479)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 100949364644900102929465414) (lf 134152364916786) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1657386792662138960) (lf 12215148598))) (node (node (node (lf 1122313) (lf 7084369458605781860368) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 116007872364556) (lf 35737416605737) (lf 35737416605737)) (lf 2023641) (lf 140204511707326)) (node (node (lf 113809185431687) (lf 954857684640038940) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524279119897) (lf 74770549178376) (lf 66524279119897) (lf 66524279119897)) (lf 12986944728738600517712) (lf 3424585)) (node (node (lf 10268893319) (lf 9371765739143089799212) (lf 10268893319) (lf 10268893319)) (node (lf 8486430125394151096454) (lf 1044949473497514064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899593) (lf 900827137522073616)) (node (node (lf 8412490009117514285188) (lf 9150404814656219037748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535523123217) (lf 66528305913909) (lf 864790095440904244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870336271843392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 8265006136212335362102) (lf 31338833174537) (lf 31338833174537)) (lf 132505178595473) (lf 17114800375)) (node (node (lf 92919001391241) (lf 7822176175558769311768) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 116009483042852) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 14564368585) (lf 3375385)) (node (node (lf 88520417992841) (lf 1144014369366392860) (lf 88520417992841) (lf 88520417992841)) (node (lf 1423172670513905708) (lf 738667307924226060) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 1892547) (lf 3375457)) (node (node (lf 972865490711134356) (lf 105565196386356) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 128106595131529) (lf 1044926379994841126) (lf 128106595131529) (lf 128106595131529)) (lf 1974507) (lf 107214463729692))) (node (node (node (lf 1409359877) (lf 1144030866671910996) (lf 1409359877) (lf 1409359877)) (node (lf 92919873962120) (lf 7822320312737077985344) (lf 92919873962120) (lf 92919873962120)) (lf 696403) (lf 1121531563521933528)) (node (node (lf 10403045515) (lf 6715425574329711493144) (lf 10403045515) (lf 10403045515)) (node (lf 99517749035156) (lf 130856044576816) (lf 99517749035156) (lf 99517749035156)) (lf 1810635) (lf 3178801)) (node (node (lf 12013707411) (lf 7379562412976084877352) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047669808) (lf 87970460073998) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1876133) (lf 3178869)) (node (node (lf 87971266216078) (lf 13825065018) (lf 87971266216078) (lf 87971266216078)) (node (lf 1679437) (lf 936856480001851440) (lf 1679437) (lf 1679437)) (lf 69826572574799) (lf 878301994438541356))) (node (node (node (lf 2617319431) (lf 8264916043329066860560) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 950336496316022792) (lf 26941055131661) (lf 26941055131661)) (lf 9003002017000365523092) (lf 17114816747)) (node (node (lf 95117487743109) (lf 8265006119719660945432) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772813337) (lf 81372987424776) (lf 31339772813337) (lf 31339772813337)) (lf 6241755165) (lf 3522881)) (node (node (lf 117110136283269) (lf 136350985551916) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172896167502018) (lf 11007164452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 3441023)) (node (node (lf 319523) (lf 116561923440716) (lf 319523) (lf 319523)) (node (lf 1071971074416656582) (lf 13959299128) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16175194345) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 7379562399781945344016) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446957) (lf 1098994316951322636) (lf 62126769446957) (lf 62126769446957)) (lf 1728663) (lf 3252619)) (node (node (lf 927820697673220230) (lf 475164) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279021593) (lf 9127198728) (lf 66524279021593) (lf 66524279021593)) (lf 123709622460577) (lf 3375437)) (node (node (lf 1499287) (lf 7527172396562072010796) (lf 1499287) (lf 1499287)) (node (lf 44535120437257) (lf 747687701855387684) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803241) (lf 107212584484888)) (node (node (lf 10847144904496058220550) (lf 7527136372163099492404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 53331750395977) (lf 16443662549) (lf 1008913530995081268)))) (node (node (node (node (lf 1335429) (lf 1080971125838446656) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 954868679756480570) (lf 26940786647049) (lf 26940786647049)) (lf 132506252353741) (lf 16577880247)) (node (node (lf 6198790635083801870468) (lf 774702702684110872) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3557187621) (lf 950357389050527782) (lf 3557187621) (lf 3557187621)) (lf 16711950553) (lf 3490073)) (node (node (lf 114909770817677) (lf 1008918473160097820) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823350956091) (lf 76969572433932) (lf 69823350956091) (lf 69823350956091)) (lf 1990851) (lf 3490145)) (node (node (lf 1269787) (lf 12214288438) (lf 1269787) (lf 1269787)) (node (lf 7969930299079227113608) (lf 1044928579018096682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1974477) (lf 109964249595932))) (node (node (node (lf 4630618117) (lf 684626312090026000) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 8855355995265201438784) (lf 127554691580040) (lf 127554691580040)) (lf 1990867) (lf 136905708339416)) (node (node (lf 13624500363) (lf 819738698957897752) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 1071972721737187378) (lf 1499191) (lf 1499191)) (lf 2056403) (lf 3424567)) (node (node (lf 29139004497941) (lf 9150449844055423057960) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 9529917454) (lf 565315) (lf 565315)) (lf 1892455) (lf 3408249)) (node (node (lf 104463940632718) (lf 16643981370) (lf 104463940632718) (lf 104463940632718)) (node (lf 100344237589254090412032012) (lf 13959299120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773452495) (lf 918841537910636588))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 116007603929096) (lf 26941055082509) (lf 26941055082509)) (lf 680007) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 11274616860) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524816023607) (lf 90169080578056) (lf 66524816023607) (lf 66524816023607)) (lf 14832804045) (lf 3227973)) (node (node (lf 954862087049461892) (lf 9150395803058917769260) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412670172895966150788) (lf 10737877040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642313) (lf 107212047613968)) (node (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (node (lf 1071970524325265550) (lf 8560226106682844512324) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507124957392) (lf 15033172003))) (node (node (node (lf 79791760605869320014209030) (lf 8855301925681393827856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 62125695639569) (lf 116009215361044) (lf 62125695639569) (lf 62125695639569)) (lf 1108004269683425430) (lf 3482023)) (node (node (lf 44531361898509) (lf 13825064988) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341803) (lf 114358336749576) (lf 4228341803) (lf 4228341803)) (lf 123709823778976) (lf 3440975)) (node (node (lf 10330428896601853558792) (lf 8855355984270085161004) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99135164195684672269221896) (lf 90163711967268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9150666052579048063144) (lf 83566776311832)) (node (node (lf 819747502366670982) (lf 9150449850652492824628) (lf 819747502366670982) (lf 819747502366670982)) (lf 53331750395921) (lf 16712114357) (lf 864791188308672547)))) (node (node (node (node (lf 1335431) (lf 1144021520621748288) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 1080976068271767610) (lf 31339370061833) (lf 31339370061833)) (lf 132505178546321) (lf 2039929)) (node (node (lf 7379454317793767399556) (lf 98966247473176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3825639445) (lf 1044951123167608870) (lf 3825639445) (lf 3825639445)) (lf 16711884953) (lf 3440925)) (node (node (lf 936836693155233932) (lf 11274764328) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 140200686117047) (lf 1044912086343680012) (lf 140200686117047) (lf 140200686117047)) (lf 7852564549) (lf 3228003)) (node (node (lf 1269907) (lf 116560447045686) (lf 1269907) (lf 1269907)) (node (lf 8560262142083443753096) (lf 107763548586026) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1876141) (lf 123158389325852))) (node (node (node (lf 11074084997) (lf 918813493921284112) (lf 11074084997) (lf 11074084997)) (node (lf 10994736873683535806474) (lf 9371873836529263165504) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 102762974726248130400632900) (lf 8523833451)) (node (node (lf 15944059559941) (lf 918817891968040984) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015642841255) (lf 130856044576824) (lf 105015642841255) (lf 105015642841255)) (lf 2056347) (lf 3244349)) (node (node (lf 46732801187861) (lf 11543199788) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 97866467393556) (lf 1613893) (lf 1613893)) (lf 16040927463) (lf 3506553)) (node (node (lf 12953329809) (lf 113262583201856) (lf 12953329809) (lf 12953329809)) (node (lf 14027432133) (lf 11945836594) (lf 14027432133) (lf 14027432133)) (lf 1144046262788374734) (lf 1116987273641295907))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (node (lf 11611234469) (lf 14161084424) (lf 11611234469) (lf 11611234469)) (lf 974871) (lf 14093884494345342271550)) (node (node (lf 1171471) (lf 1080956277062172700) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 7231889363602151653384) (lf 35737953542185) (lf 35737953542185)) (lf 778319) (lf 3227975)) (node (node (lf 1677910023) (lf 7527091331768779194412) (lf 1677910023) (lf 1677910023)) (node (lf 13893181639) (lf 127554087092280) (lf 13893181639) (lf 13893181639)) (lf 132506789404873) (lf 13087408144)) (node (node (lf 88255274414891845003001860) (lf 139654083887216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 62127843434573) (lf 9224480056519836713138) (lf 16107724912))) (node (node (node (lf 110510650499207) (lf 774702701744455704) (lf 110510650499207) (lf 110510650499207)) (node (lf 32439284441139) (lf 116008409301012) (lf 32439284441139) (lf 32439284441139)) (lf 5973385241) (lf 3211529)) (node (node (lf 44531361882121) (lf 16643981340) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362559541) (lf 639588116658765836) (lf 4362559541) (lf 4362559541)) (lf 942115) (lf 3473749)) (node (node (lf 10330573028832560988168) (lf 8855446056262632734764) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595147973) (lf 1044925280483213348) (lf 128106595147973) (lf 128106595147973)) (lf 7449960523) (lf 878307490654584856)) (node (node (lf 1035927981061849222) (lf 918834384642457654) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 62127843385361) (lf 16443547861) (lf 123156241842234))))) (node (node (node (node (node (lf 286725) (lf 900825483422728227) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 7527136373262611120182) (lf 31339370061863) (lf 31339370061863)) (lf 132505178595529) (lf 8121147447)) (node (node (lf 92918464454789) (lf 6715371531134182948888) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945179827) (lf 116012436684880) (lf 133602945179827) (lf 133602945179827)) (lf 5973286937) (lf 3522833)) (node (node (lf 10035389090457605734408) (lf 918834384642424860) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362510365) (lf 87970325856268) (lf 4362510365) (lf 4362510365)) (lf 1876131) (lf 3391835)) (node (node (lf 119307817394313) (lf 9372062976718496792620) (lf 119307817394313) (lf 119307817394313)) (node (lf 128107132035269) (lf 91263223595046) (lf 128107132035269) (lf 128107132035269)) (lf 1925291) (lf 107213658325020))) (node (node (node (lf 1335443) (lf 1008918479804039244) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 1080987063388209210) (lf 128104447402149) (lf 128104447402149)) (lf 8855446076609906966672) (lf 13872496543863466033208)) (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (node (lf 99517816152213) (lf 116011630624816) (lf 99517816152213) (lf 99517816152213)) (lf 1007643) (lf 3162411)) (node (node (lf 82814444134824463330082835) (lf 9150404808059149271080) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362592313) (lf 127552744914956) (lf 4362592313) (lf 4362592313)) (lf 15638241445) (lf 3441009)) (node (node (lf 10805797007) (lf 12885426234) (lf 10805797007) (lf 10805797007)) (node (lf 15772278987) (lf 114354578456624) (lf 15772278987) (lf 15772278987)) (lf 62129856929871) (lf 878307491728326696))) (node (node (node (lf 11074183301) (lf 6715389541134645952528) (lf 11074183301) (lf 11074183301)) (node (lf 128654337392778) (lf 9372026958916594040896) (lf 128654337392778) (lf 128654337392778)) (lf 8117540287063797563540) (lf 2056435)) (node (node (lf 81000834017453136196747268) (lf 1143997876692008984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653868811560468630) (lf 720652915320127496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3440961)) (node (node (lf 99516071190661) (lf 116559775957036) (lf 99516071190661) (lf 99516071190661)) (node (lf 125907840344261) (lf 747687708834709540) (lf 125907840344261) (lf 125907840344261)) (lf 16040911015) (lf 3359103)) (node (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (node (lf 100949364644900102929432590) (lf 13153894456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1657386792661942320) (lf 13087719478))) (node (node (node (lf 13745036271623) (lf 918813493921529872) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055115281) (lf 950357387305697292) (lf 26941055115281) (lf 26941055115281)) (lf 1777815) (lf 140204243271870)) (node (node (lf 13892722831) (lf 1116987273641295900) (lf 13892722831) (lf 13892722831)) (node (lf 35737953443865) (lf 882780298319101960) (lf 35737953443865) (lf 35737953443865)) (lf 1585320401457348696) (lf 3457353)) (node (node (lf 12282175639) (lf 1008900880973905964) (lf 12282175639) (lf 12282175639)) (node (lf 1646665) (lf 13959954512) (lf 1646665) (lf 1646665)) (lf 136904835899561) (lf 918841536031588368)) (node (node (lf 8412526037914533249156) (lf 918833285130829876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 62128917192783) (lf 13724918087124272316468) (lf 878307492533633076)))) (node (node (node (node (lf 1106053) (lf 1008911880586788928) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 9150449851752004452406) (lf 57728185999399) (lf 57728185999399)) (lf 123709085556937) (lf 16712130791)) (node (node (lf 110511187435657) (lf 9150341748868272947224) (lf 110511187435657) (lf 110511187435657)) (node (lf 1482805) (lf 1044951123033391140) (lf 1482805) (lf 1482805)) (lf 16711885013) (lf 3408153)) (node (node (lf 114908697059465) (lf 105557411708956) (lf 114908697059465) (lf 114908697059465)) (node (lf 1423169371576303644) (lf 90169349013516) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 1892515) (lf 3408225)) (node (node (lf 972861642219094152) (lf 116560312827956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107668971721) (lf 114360350015526) (lf 128107668971721) (lf 128107668971721)) (lf 1925325) (lf 100066497314844))) (node (node (node (lf 4630585349) (lf 1080987068958376032) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580068) (lf 8855337980866691924032) (lf 127554691580068) (lf 127554691580068)) (lf 679955) (lf 136905708437736)) (node (node (lf 11476787339) (lf 810731499703140376) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751396) (lf 134154579509296) (lf 134152566751396) (lf 134152566751396)) (lf 2056413) (lf 3162419)) (node (node (lf 7748434236364146507923) (lf 7527136365566029725736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581246) (lf 78069084061710) (lf 1581246) (lf 1581246)) (lf 16443547845) (lf 3277173)) (node (node (lf 104464343318678) (lf 14227767354) (lf 104464343318678) (lf 104464343318678)) (node (lf 42336231399437) (lf 1044942872669356080) (lf 42336231399437) (lf 42336231399437)) (lf 140203907735787) (lf 94561892663331))) (node (node (node (lf 4764803079) (lf 8855211853688846254096) (lf 4764803079) (lf 4764803079)) (node (lf 3020251173) (lf 116009215262728) (lf 3020251173) (lf 3020251173)) (lf 729159) (lf 2056437)) (node (node (lf 112711552868493) (lf 9150449835259330035736) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524279136309) (lf 87970057420808) (lf 66524279136309) (lf 66524279136309)) (lf 15101305045) (lf 3547567)) (node (node (lf 810731505810817156) (lf 139649520484396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7822338331541218279556) (lf 91270202982438) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 3473791)) (node (node (lf 352291) (lf 123158993305676) (lf 352291) (lf 352291)) (node (lf 936862535504150670) (lf 15570108472) (lf 936862535504150670) (lf 936862535504150670)) (lf 16175194321) (lf 13087801408))) (node (node (node (lf 40134926016521) (lf 7527136352371890192400) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695672337) (lf 14161117196) (lf 62125695672337) (lf 62125695672337)) (lf 2023623) (lf 3260675)) (node (node (lf 1187857) (lf 12885426204) (lf 1187857) (lf 1187857)) (node (lf 94298575369917379513745432) (lf 1044909887320424456) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 123709823844560) (lf 3391821)) (node (node (lf 1253401) (lf 8265042159511796252716) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 8560036937906308562980) (lf 57729259970569) (lf 57729259970569)) (lf 132506789159081) (lf 13087473688)) (node (node (lf 100616656707719) (lf 7600923348458071916596) (lf 100616656707719) (lf 100616656707719)) (lf 62127843418185) (lf 16443662517) (lf 1144021519816441908)))) (node (node (node (node (lf 1597573) (lf 1116998271643877440) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1008916274136809530) (lf 57727649128485) (lf 57727649128485)) (lf 123709085556881) (lf 17114783975)) (node (node (lf 7379382255801213173892) (lf 7822194189957278826520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3557187605) (lf 116009617260582) (lf 3557187605) (lf 3557187605)) (lf 15101272217) (lf 3522841)) (node (node (lf 114909770817673) (lf 1080976068271767580) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823350956087) (lf 936825693676109836) (lf 69823350956087) (lf 69823350956087)) (lf 1990819) (lf 3514795)) (node (node (lf 1946378259) (lf 105565330604086) (lf 1946378259) (lf 1946378259)) (node (lf 8560226109437932765320) (lf 104465013653546) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1974445) (lf 116559171977244))) (node (node (node (lf 4630683653) (lf 7822104113566684741648) (lf 4630683653) (lf 4630683653)) (node (lf 127554691563656) (lf 9150503900445091135552) (lf 127554691563656) (lf 127554691563656)) (lf 1728659) (lf 136905574121688)) (node (node (lf 7453250302387237781643) (lf 7084369463003828371480) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 14161428530) (lf 31339772796967) (lf 31339772796967)) (lf 1728667) (lf 3211577)) (node (node (lf 46731190542357) (lf 9371810772940340330536) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 114358739402766) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 3424633)) (node (node (lf 10805780625) (lf 17046683706) (lf 10805780625) (lf 10805780625)) (node (lf 12249052440094493458444) (lf 15570108464) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 9372026984762366017742) (lf 927836086473162787))) (node (node (node (lf 11208302727) (lf 9664151568) (lf 11208302727) (lf 11208302727)) (node (lf 3288702989) (lf 950357387037261832) (lf 3288702989) (lf 3288702989)) (lf 974931) (lf 14093884496544902529118)) (node (node (lf 918828891648401546) (lf 819747494782369820) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339772715033) (lf 747672308155727880) (lf 31339772715033) (lf 31339772715033)) (lf 1810645) (lf 3260741)) (node (node (lf 954862087250813060) (lf 9371756731943835041836) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1630279) (lf 104464342564912) (lf 1630279) (lf 1630279)) (lf 66528037642281) (lf 774698303698001936)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 9003056057440805912656) (lf 1712209) (lf 1712209)) (lf 7852679219) (lf 15033720928))) (node (node (node (lf 79791760605869320014209028) (lf 9371810759746200797200) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 62126769446929) (lf 950349691261059092) (lf 62126769446929) (lf 62126769446929)) (lf 6510288981) (lf 3514795)) (node (node (lf 26939175854089) (lf 14227767324) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840811) (lf 127552476479496) (lf 3959840811) (lf 3959840811)) (lf 123709555343520) (lf 3457359)) (node (node (lf 10330573011789929414664) (lf 9150503889449974857772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135754491495030974873608) (lf 1044925280483147812) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 8855486620552901755048) (lf 89620398686232)) (node (node (lf 1035927981128999074) (lf 9371810779537410097204) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 62127843418129) (lf 136905641205973) (lf 864791194952532022)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 1144026463994478650) (lf 57728186064937) (lf 57728186064937)) (lf 132506252353681) (lf 66528440393785)) (node (node (lf 1006739467) (lf 100065759117336) (lf 1006739467) (lf 1006739467)) (node (lf 7852204085) (lf 14161330214) (lf 7852204085) (lf 7852204085)) (lf 1007709) (lf 3195173)) (node (node (lf 936836693155233928) (lf 105564391079976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 17114341567) (lf 9395699724) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 3260771)) (node (node (lf 1269899) (lf 123157516910646) (lf 1269899) (lf 1269899)) (node (lf 1663051) (lf 8560226092389193351210) (lf 1663051) (lf 1663051)) (lf 1679533) (lf 136350381572124))) (node (node (node (lf 13221568645) (lf 7084306408210998558736) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 8855392024062220468288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 102762089264516544363790356) (lf 8523833403)) (node (node (lf 24740957921293) (lf 954846689523875864) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617327796375) (lf 134154579509304) (lf 100617327796375) (lf 100617327796375)) (lf 1126020867216195738) (lf 3277117)) (node (node (lf 83417800140907063963435012) (lf 105564659515436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 46734412161093) (lf 9932570644) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3539321)) (node (node (lf 15100813457) (lf 116561118134336) (lf 15100813457) (lf 15100813457)) (node (lf 14027432077) (lf 104465550524466) (lf 14027432077) (lf 14027432077)) (lf 1144046262788341966) (lf 1144008871808172067))) (node (node (node (lf 11208417415) (lf 139647641436176) (lf 11208417415) (lf 11208417415)) (node (lf 11611234445) (lf 950340894631034892) (lf 11611234445) (lf 11611234445)) (lf 103367511432038938879508502) (lf 115457101795695841518534718)) (node (node (lf 9731956875) (lf 1116985074618007580) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542169) (lf 7674611221371986198536) (lf 35737953542169) (lf 35737953542169)) (lf 1040479) (lf 3342663)) (node (node (lf 3691192343) (lf 8264961094718503436332) (lf 3691192343) (lf 3691192343)) (node (lf 15503794375) (lf 1310776) (lf 15503794375) (lf 15503794375)) (lf 136904835915977) (lf 878300893047848976)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 44535523155985) (lf 2007157) (lf 16644595832))) (node (node (node (lf 92919001325703) (lf 10200776728) (lf 92919001325703) (lf 92919001325703)) (node (lf 92484965266054652776169490) (lf 14161182740) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6510288969) (lf 3195149)) (node (node (lf 44533509398541) (lf 17046683676) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362559533) (lf 78074720927756) (lf 4362559533) (lf 4362559533)) (lf 106994141370981130044981282) (lf 3539285)) (node (node (lf 10330573028832560971784) (lf 9150593961442522431532) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 110514274869385) (lf 11006312484) (lf 110514274869385) (lf 110514274869385)) (lf 7449960491) (lf 900827138058944536)) (node (node (lf 1384489) (lf 954863182198292534) (lf 1384489) (lf 1384489)) (lf 62128917192721) (lf 16443416757) (lf 131948912001059))))) (node (node (node (node (node (lf 155659) (lf 900827140743299136) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 7600923349557583544374) (lf 26940786663433) (lf 26940786663433)) (lf 114912858284177) (lf 8523800631)) (node (node (lf 92919001325701) (lf 756688304174596120) (lf 92919001325701) (lf 92919001325701)) (node (lf 8929043885775664726162) (lf 127557510103144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8120901657) (lf 3391763)) (node (node (lf 79724190736521) (lf 927841584031383580) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362444829) (lf 10738565132) (lf 4362444829) (lf 4362444829)) (lf 1925351) (lf 3440987)) (node (node (lf 720660063086346376) (lf 100067638165556) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 114912455598217) (lf 936839987327270950) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787) (lf 1335324))) (node (node (node (lf 1597587) (lf 1144026468625399884) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 1144046255204073530) (lf 128104447402121) (lf 128104447402121)) (lf 8855446076609906933904) (lf 13872496543862660726840)) (node (node (lf 11476770955) (lf 136349643374616) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 116012436029488) (lf 134702322573477) (lf 134702322573477)) (lf 104576584825608356753915930) (lf 3195179)) (node (node (lf 10134659219) (lf 864783491727310888) (lf 10134659219) (lf 10134659219)) (node (lf 4362592305) (lf 130851279847436) (lf 4362592305) (lf 4362592305)) (lf 2007269) (lf 3457393)) (node (node (lf 12819112091) (lf 13422362682) (lf 12819112091) (lf 12819112091)) (node (lf 13893197963) (lf 127550328602672) (lf 13893197963) (lf 13893197963)) (lf 69826572574823) (lf 878300894926897196))) (node (node (node (lf 13221666949) (lf 774698304637599760) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9372062987713613070400) (lf 1417261) (lf 1417261)) (lf 9003002018649834406036) (lf 2056427)) (node (node (lf 95117487743115) (lf 7527136356769936703512) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737953558581) (lf 76974940848136) (lf 35737953558581) (lf 35737953558581)) (lf 6241820749) (lf 3473729)) (node (node (lf 117108257235077) (lf 123156845821996) (lf 117108257235077) (lf 117108257235077)) (node (lf 125908377215173) (lf 90170691354660) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 3383707)) (node (node (lf 1008911880453030032) (lf 123158724870216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 113813078204559) (lf 1044949469739221048) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488242360368) (lf 1335354))) (node (node (node (lf 13745036271621) (lf 1008885487811117072) (lf 13745036271621) (lf 13745036271621)) (node (lf 62125695672361) (lf 116007872430092) (lf 62125695672361) (lf 62125695672361)) (lf 1728711) (lf 1148555360443678910)) (node (node (lf 13892706443) (lf 12080021532) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023593) (lf 936823494652854280) (lf 66524816023593) (lf 66524816023593)) (lf 1585320401457348688) (lf 3244363)) (node (node (lf 1237139) (lf 1116987273641410604) (lf 1237139) (lf 1237139)) (node (lf 40136939708425) (lf 15570567272) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 1144021517400522768)) (node (node (lf 8412526040113556504708) (lf 1080962874132086836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750412305) (lf 16712114419) (lf 918841538447507508)))) (node (node (node (node (lf 1138821) (lf 1008913531800387648) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 9371810780636921724982) (lf 57727112241161) (lf 57727112241161)) (lf 132505178579145) (lf 16712130743)) (node (node (lf 110512261177481) (lf 94568200896536) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825639475) (lf 14161313828) (lf 3825639475) (lf 3825639475)) (lf 14564368537) (lf 3424537)) (node (node (lf 88520417976457) (lf 918839882200645660) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564735) (lf 765688905688498188) (lf 1564735) (lf 1564735)) (lf 1990891) (lf 3440993)) (node (node (lf 972865490711134344) (lf 123157382692916) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 128107132035209) (lf 11408900138) (lf 128107132035209) (lf 128107132035209)) (lf 1925293) (lf 107214597963804))) (node (node (node (lf 1409392645) (lf 1144037463741677664) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 9371846814931498893376) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1745107) (lf 136905708437720)) (node (node (lf 13624270987) (lf 7084360455804573614104) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 1728560) (lf 134152566751380) (lf 134152566751380)) (lf 1810587) (lf 3195187)) (node (node (lf 1220629) (lf 7822284270745919422504) (lf 1220629) (lf 1220629)) (node (lf 12953567392) (lf 9529851918) (lf 12953567392) (lf 12953567392)) (lf 16443547813) (lf 3252619)) (node (node (lf 104464343318670) (lf 15033172026) (lf 104464343318670) (lf 104464343318670)) (node (lf 44535388872717) (lf 13153894448) (lf 44535388872717) (lf 44535388872717)) (lf 140203907735783) (lf 900814488306286627))) (node (node (node (lf 2617368583) (lf 9150359758868735950864) (lf 2617368583) (lf 2617368583)) (node (lf 3020251149) (lf 950349690455752712) (lf 3020251149) (lf 3020251149)) (lf 974937) (lf 2007261)) (node (node (lf 774698310208405636) (lf 9371810764144247308312) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737953558569) (lf 882793497022201864) (lf 35737953558569) (lf 35737953558569)) (lf 15101305037) (lf 3178821)) (node (node (lf 954846693886673028) (lf 810742494819418156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412634141899923931268) (lf 1044926383753330726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642343) (lf 3506559)) (node (node (lf 417827) (lf 139651667968076) (lf 417827) (lf 417827)) (node (lf 1071971074416656526) (lf 15972810808) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192074449) (lf 13423370312))) (node (node (node (lf 40134926082057) (lf 7600923328666862616592) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416572945) (lf 950340894765252622) (lf 35737416572945) (lf 35737416572945)) (lf 1630359) (lf 3293443)) (node (node (lf 9346855575561) (lf 13422362652) (lf 9346855575561) (lf 9346855575561)) (node (lf 94300641436780481776877608) (lf 9127264264) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1013430876934635680) (lf 3457357)) (node (node (lf 31337759301641) (lf 9371846803936382615596) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729796874249) (lf 765702099828031524) (lf 57729796874249) (lf 57729796874249)) (lf 136904835670185) (lf 878300893584719896)) (node (node (lf 127005875314855) (lf 7822284277342989189172) (lf 127005875314855) (lf 127005875314855)) (lf 44535388905489) (lf 16712114405) (lf 100066497347638)))) (node (node (node (node (lf 1138823) (lf 1116999922857476160) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 1144024264971190330) (lf 31338833158153) (lf 31338833158153)) (lf 132506252353737) (lf 17114783927)) (node (node (lf 7379454313395251101828) (lf 8264916047727113371672) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852171315) (lf 950367284655325222) (lf 7852171315) (lf 7852171315)) (lf 16711885001) (lf 3375389)) (node (node (lf 720655664502898824) (lf 1144027563506122780) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 69823216705591) (lf 9395634188) (lf 69823216705591) (lf 69823216705591)) (lf 8929278100447367282850) (lf 3539297)) (node (node (lf 1946378251) (lf 112162400469046) (lf 1946378251) (lf 1946378251)) (node (lf 8560262138234951729288) (lf 7674728333653995716650) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16174915757) (lf 116561319460892))) (node (node (node (lf 9463472261) (lf 9663905808) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9371864829330008408128) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 2056315)) (node (node (lf 1155085) (lf 9150404799263056248856) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 116011630624824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056395) (lf 3277113)) (node (node (lf 46732801155093) (lf 7822320299542938452008) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 882793497827508244) (lf 1630403) (lf 1630403)) (lf 7449927719) (lf 3449251)) (node (node (lf 12953329817) (lf 109964048269376) (lf 12953329817) (lf 12953329817)) (node (lf 112713566560397) (lf 16375513136) (lf 112713566560397) (lf 112713566560397)) (lf 1144046262788374758) (lf 1008900885470511148))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 116007603994632) (lf 3020201997) (lf 3020201997)) (lf 974919) (lf 14093884496544902398014)) (node (node (lf 918828891447050372) (lf 92362869375004) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136297) (lf 747672308692598792) (lf 66524279136297) (lf 66524279136297)) (lf 1810637) (lf 3293509)) (node (node (lf 1237015) (lf 819749694074175532) (lf 1237015) (lf 1237015)) (node (lf 5302198343) (lf 1310768) (lf 5302198343) (lf 5302198343)) (lf 62129453998121) (lf 9663963152)) (node (node (lf 1466531) (lf 136354475212896) (lf 1466531) (lf 1466531)) (node (lf 44535523156041) (lf 127557308317776) (lf 44535523156041) (lf 44535523156041)) (lf 16443662515) (lf 15033172035))) (node (node (node (lf 84122371432583) (lf 7822320286348798918672) (lf 84122371432583) (lf 84122371432583)) (node (lf 11215908654132547092496) (lf 950350790772703252) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 5973385289) (lf 3547567)) (node (node (lf 44533509398543) (lf 15033171996) (lf 44533509398543) (lf 44533509398543)) (node (lf 3959840795) (lf 134149546344456) (lf 3959840795) (lf 3959840795)) (lf 942187) (lf 3391829)) (node (node (lf 10330573028832560988180) (lf 8265096202707324796972) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 99135754527527676485877768) (lf 11006246948) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150666052579047833768) (lf 83567380480024)) (node (node (lf 1035920284480454790) (lf 864791188308705334) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 62128917192777) (lf 136905641205941) (lf 878307492667850806)))) (node (node (node (node (lf 1204363) (lf 927851487487967304) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 1008922871206674490) (lf 57727649128457) (lf 57727649128457)) (lf 8855446076609906966728) (lf 66528306077753)) (node (node (lf 2885787659) (lf 10201022488) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864341) (lf 14161362986) (lf 64325255864341) (lf 64325255864341)) (lf 1007699) (lf 3309861)) (node (node (lf 936836693155217544) (lf 123156577386536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114325175) (lf 107761535320076) (lf 17114325175) (lf 17114325175)) (lf 1908965) (lf 3309923)) (node (node (lf 1946329101) (lf 131953610063926) (lf 1946329101) (lf 1946329101)) (node (lf 5302231115) (lf 114360618450986) (lf 5302231115) (lf 5302231115)) (lf 1080992568731861164) (lf 139648916504604))) (node (node (node (lf 10000375941) (lf 7822176171160722800656) (lf 10000375941) (lf 10000375941)) (node (lf 128654404575394) (lf 9371900858127027437632) (lf 128654404575394) (lf 128654404575394)) (lf 102762974726248130400632852) (lf 8255332411)) (node (node (lf 42333143965709) (lf 1008889885857628184) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974220161174) (lf 1728568) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1810525) (lf 3350935)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (node (lf 55531042054213) (lf 8560226080294565445652) (lf 55531042054213) (lf 55531042054213)) (lf 15638257863) (lf 3187075)) (node (node (lf 15101075617) (lf 123158187999296) (lf 15101075617) (lf 15101075617)) (node (lf 13758931085) (lf 8560226096787239862322) (lf 13758931085) (lf 13758931085)) (lf 1974385) (lf 1144021519279570988))) (node (node (node (lf 13356032135) (lf 810727101656629264) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 116009215295500) (lf 11611185293) (lf 11611185293)) (lf 1777875) (lf 140204511772910)) (node (node (lf 113809185431691) (lf 11543085084) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524816023605) (lf 8560054936911655288840) (lf 66524816023605) (lf 66524816023605)) (lf 1843297) (lf 3375433)) (node (node (lf 10268893331) (lf 8855256905078282829868) (lf 10268893331) (lf 10268893331)) (node (lf 15503843527) (lf 936856485370658884) (lf 15503843527) (lf 15503843527)) (lf 136904835915945) (lf 864770297587589136)) (node (node (lf 95119098552453) (lf 819754092120686644) (lf 95119098552453) (lf 95119098552453)) (lf 53331750412361) (lf 66528306159701) (lf 17047249022))) (node (node (node (lf 110511187370119) (lf 83566776254488) (lf 110511187370119) (lf 110511187370119)) (node (lf 92487031319406406334308386) (lf 116009483894820) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 8120967257) (lf 3244301)) (node (node (lf 10035389073414974177288) (lf 864790088797028380) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362559517) (lf 720657313635139596) (lf 4362559517) (lf 4362559517)) (lf 1892581) (lf 3359063)) (node (node (lf 88520954929301) (lf 9371954890327439704108) (lf 88520954929301) (lf 88520954929301)) (node (lf 128107132035271) (lf 114360215797796) (lf 128107132035271) (lf 128107132035271)) (lf 1958123) (lf 918841536568459288)) (node (node (lf 26940786663461) (lf 1008906378532044854) (lf 26940786663461) (lf 26940786663461)) (lf 114912858317001) (lf 2023543) (lf 131948912074810))))) (node (node (node (node (node (lf 286731) (lf 918841539252813888) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 7822284278442500816950) (lf 57727649128487) (lf 57727649128487)) (lf 123709085573265) (lf 16712130803)) (node (node (lf 110511187370117) (lf 7084306412609045069848) (lf 110511187370117) (lf 110511187370117)) (node (lf 1089970077883973778) (lf 116009482977316) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 15101272277) (lf 3178773)) (node (node (lf 114908697059469) (lf 1116992771199516700) (lf 114908697059469) (lf 114908697059469)) (node (lf 11658630516849915559964) (lf 6272631652368769122316) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1990887) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 12080070708) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128107668906181) (lf 1044926379994775590) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187) (lf 1597468))) (node (node (node (lf 7158066364012550996100) (lf 1008922877850550356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 7527172407557188288576) (lf 128104447385737) (lf 128104447385737)) (lf 8855446076609772716176) (lf 13872496542763149099064)) (node (node (lf 13624254603) (lf 139648178307096) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 127557509644336) (lf 134702322458773) (lf 134702322458773)) (lf 1810643) (lf 3309867)) (node (node (lf 10403094675) (lf 1008898681950650408) (lf 10403094675) (lf 10403094675)) (node (lf 4362543153) (lf 134149814779916) (lf 4362543153) (lf 4362543153)) (lf 1876165) (lf 3482023)) (node (node (lf 12819112079) (lf 13690830906) (lf 12819112079) (lf 12819112079)) (node (lf 8634004080183119200394) (lf 458800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856897103) (lf 819749693805658147))) (node (node (node (lf 13221798021) (lf 7379472327789397770256) (lf 13221798021) (lf 13221798021)) (node (lf 3288703019) (lf 8265096221399022469198) (lf 3288703019) (lf 3288703019)) (lf 9002984002601856041108) (lf 17114816755)) (node (node (lf 112709673787531) (lf 7600923333064909127704) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772813353) (lf 720654014831771656) (lf 31339772813353) (lf 31339772813353)) (lf 6241820701) (lf 3506497)) (node (node (lf 117110136316053) (lf 131952938975276) (lf 117110136316053) (lf 117110136316053)) (node (lf 125908377247941) (lf 1044925284241702948) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 3408255)) (node (node (lf 303139) (lf 113263388508236) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 1071971067906097208) (lf 131405532684431) (lf 131405532684431)) (lf 1657386792259289136) (lf 1597498))) (node (node (node (lf 22541666230281) (lf 1080943082922786832) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416605713) (lf 1044951121422778380) (lf 35737416605713) (lf 35737416605713)) (lf 2023635) (lf 3162371)) (node (node (lf 13892706439) (lf 12214255644) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 1044909887320358920) (lf 66524816023577) (lf 66524816023577)) (lf 1585320401457315920) (lf 3342667)) (node (node (lf 1237127) (lf 1144008871808286764) (lf 1237127) (lf 1237127)) (node (lf 57729796874309) (lf 747687701318516772) (lf 57729796874309) (lf 57729796874309)) (lf 136905372803273) (lf 89620398440472)) (node (node (lf 1368103) (lf 7379562419573154644020) (lf 1368103) (lf 1368103)) (lf 62127843434513) (lf 136905641320629) (lf 954870335466537012)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 918839882200645690) (lf 31339370061861) (lf 31339370061861)) (lf 114912724066449) (lf 17114783987)) (node (node (lf 110512261243017) (lf 6715389545532692463640) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579221) (lf 116009617195046) (lf 31339638579221) (lf 31339638579221)) (lf 15101272265) (lf 3473689)) (node (node (lf 114908697043081) (lf 954875276826345500) (lf 114908697043081) (lf 114908697043081)) (node (lf 35738356244535) (lf 93467883945996) (lf 35738356244535) (lf 35738356244535)) (lf 1925315) (lf 3473761)) (node (node (lf 972865490711117960) (lf 139650057355316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8560262142083443769540) (lf 97867943788586) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974501) (lf 107215269134364))) (node (node (node (lf 2483134469) (lf 83572547584016) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 8265060184905422045248) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1728707) (lf 1121531563521933528)) (node (node (lf 11476885643) (lf 9150395792063801491480) (lf 11476885643) (lf 11476885643)) (node (lf 134152566636692) (lf 116010422566962) (lf 134152566636692) (lf 134152566636692)) (lf 1728715) (lf 3359031)) (node (node (lf 15944596496403) (lf 8855301938875533361192) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581216) (lf 936826793187803150) (lf 1581216) (lf 1581216)) (lf 15369543845) (lf 3375481)) (node (node (lf 104464343285902) (lf 16107044922) (lf 104464343285902) (lf 104464343285902)) (node (lf 12249052440094493458500) (lf 1044949469739221040) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 140203907735759) (lf 918828887084204067))) (node (node (node (lf 9597689991) (lf 9371720687753653223440) (lf 9597689991) (lf 9597689991)) (node (lf 3288703013) (lf 950350789967396872) (lf 3288703013) (lf 3288703013)) (lf 729111) (lf 16779215068)) (node (node (lf 918813498284261508) (lf 7822320290746845429784) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737953558553) (lf 10738532360) (lf 35737953558553) (lf 35737953558553)) (lf 1843421) (lf 3195205)) (node (node (lf 954862087250813074) (lf 8264952087519248678956) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8412670170696942895236) (lf 11409817642) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642341) (lf 878285499884830736)) (node (node (lf 1351843) (lf 123159127523406) (lf 1351843) (lf 1351843)) (node (lf 1071971074416623758) (lf 16375513144) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16175145169) (lf 13826023502))) (node (node (node (lf 79791760605864921497911300) (lf 8265006115321614434320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 14161133582) (lf 62126769446953) (lf 62126769446953)) (lf 2023575) (lf 3326211)) (node (node (lf 26939175854093) (lf 13690830876) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341811) (lf 107761266884616) (lf 4228341811) (lf 4228341811)) (lf 123709823844512) (lf 3359055)) (node (node (lf 31337759285257) (lf 8265060173910305767468) (lf 31337759285257) (lf 31337759285257)) (node (lf 99135754527527676485877828) (lf 93469494558756) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063176) (lf 878301993096364056)) (node (node (lf 127004935774343) (lf 8855301945472603127860) (lf 127004935774343) (lf 127004935774343)) (lf 62128917192781) (lf 16712114389) (lf 107214597996598)))) (node (node (node (node (lf 1204359) (lf 1144019869408149568) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 1008918473160097850) (lf 57728185999397) (lf 57728185999397)) (lf 123709085524113) (lf 16577781943)) (node (node (lf 7379454317793767399558) (lf 9371720692151699734552) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 64324987412501) (lf 950373881725190182) (lf 64324987412501) (lf 64324987412501)) (lf 14564270233) (lf 3391773)) (node (node (lf 936828446616682632) (lf 94569274638376) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953575607) (lf 936825693676175372) (lf 12953575607) (lf 12953575607)) (lf 7047258181) (lf 3162467)) (node (node (lf 3959660571) (lf 113261912113206) (lf 3959660571) (lf 3959660571)) (node (lf 8560262142083443769480) (lf 8560172049193664806954) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1876173) (lf 123156241842204))) (node (node (node (lf 10000343173) (lf 900799095143366672) (lf 10000343173) (lf 10000343173)) (node (lf 10994520700901422022666) (lf 8265069192104676802624) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 64327135043605) (lf 8523833459)) (node (node (lf 15944059559947) (lf 864774695634288664) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 127557509644344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1663131) (lf 3178813)) (node (node (lf 46731190509573) (lf 100067101294636) (lf 46731190509573) (lf 46731190509573)) (node (lf 1663171) (lf 9932505108) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3473785)) (node (node (lf 15100813465) (lf 112163071557696) (lf 15100813465) (lf 15100813465)) (node (lf 13758980237) (lf 1044932977064607794) (lf 13758980237) (lf 13758980237)) (lf 1080995317913796814) (lf 1008913530458210348))) (node (node (node (lf 11208351879) (lf 116557896908816) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 1044951121154342920) (lf 95119232770189) (lf 95119232770189)) (lf 581655) (lf 14093884496544365527102)) (node (node (lf 918828891648401540) (lf 864783491727163420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 66524279136281) (lf 8560036922513145774088) (lf 66524279136281) (lf 66524279136281)) (lf 794719) (lf 3342661)) (node (node (lf 1677910035) (lf 7379517379178834346028) (lf 1677910035) (lf 1677910035)) (node (lf 98531217785703672605851654) (lf 104464342564920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500509225) (lf 9664225296)) (node (node (lf 88253503491431971867082756) (lf 139653010145376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 53331750412365) (lf 130855843250256) (lf 53331750412365) (lf 53331750412365)) (lf 16577880243) (lf 15033983072))) (node (node (node (lf 92918464454791) (lf 756688302966538264) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466419) (lf 116008409235476) (lf 1466419) (lf 1466419)) (lf 8120901717) (lf 3178761)) (node (node (lf 26939175837705) (lf 16107044892) (lf 26939175837705) (lf 26939175837705)) (node (lf 8254873651) (lf 720654015100207116) (lf 8254873651) (lf 8254873651)) (lf 876579) (lf 3424597)) (node (node (lf 84628054252196339615170568) (lf 9371900847131911159852) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 99135754527527676485861384) (lf 97867541135396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9150666052578913616040) (lf 107212584730648)) (node (node (lf 8486322021408760414342) (lf 900819985864540214) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 53331750363153) (lf 136905641074869) (lf 112155286781987)))) (node (node (node (node (lf 1335435) (lf 954873085252239432) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1080980466318344250) (lf 57728185999369) (lf 57728185999369)) (lf 8265082710607389065360) (lf 13872496543863466164312)) (node (node (lf 5033271307) (lf 105563317338136) (lf 5033271307) (lf 5033271307)) (node (lf 3557072917) (lf 116010422517808) (lf 3557072917) (lf 3557072917)) (lf 1007691) (lf 3162407)) (node (node (lf 3422724115) (lf 139649252048936) (lf 3422724115) (lf 3422724115)) (node (lf 139650863194294) (lf 8560226075896518934540) (lf 139650863194294) (lf 139650863194294)) (lf 16443580645) (lf 3285391)) (node (node (lf 10478164980977407000588) (lf 136351656640566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291179273090748661770) (lf 127554758180906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999) (lf 139651063988252))) (node (node (node (lf 11074117765) (lf 8855193839290336739344) (lf 11074117765) (lf 11074117765)) (node (lf 1053936882281627786) (lf 8855446067257749012544) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 134704470204565) (lf 8255266875)) (node (node (lf 80999653353768227677749252) (lf 1080947480969297944) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107986125593821334) (lf 1071972723750453328) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510321749) (lf 3375425)) (node (node (lf 117108257235091) (lf 112161729380396) (lf 117108257235091) (lf 117108257235091)) (node (lf 97926681079912863791333380) (lf 127553281785876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3219847)) (node (node (lf 106113677861009) (lf 131954281152576) (lf 106113677861009) (lf 106113677861009)) (node (lf 8117504253868195217548) (lf 114361155321906) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856913457) (lf 13087703092))) (node (node (node (lf 7305658333200028598407) (lf 819734300911386640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 950350790235832332) (lf 95119165653132) (lf 95119165653132)) (lf 1777863) (lf 140204511772862)) (node (node (lf 9731956871) (lf 94561892663324) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 93467615510536) (lf 31339638497305) (lf 31339638497305)) (lf 12986944728738600517712) (lf 3408201)) (node (node (lf 1253527) (lf 9150404810258172526636) (lf 1253527) (lf 1253527)) (node (lf 13893165191) (lf 13154648132) (lf 13893165191) (lf 13893165191)) (lf 128108608430249) (lf 878307490117713936)) (node (node (lf 125906229469349) (lf 7084369478396991160372) (lf 125906229469349) (lf 125906229469349)) (lf 62127843434569) (lf 66528306045013) (lf 98966985719860))) (node (node (node (lf 110512261111943) (lf 864774695634042904) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031319405306755432466) (lf 14161281072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6510288921) (lf 3293453)) (node (node (lf 10035389090457605750796) (lf 100059450884124) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3959857181) (lf 6567707499954620760076) (lf 3959857181) (lf 3959857181)) (lf 1990885) (lf 3424599)) (node (node (lf 88520954929289) (lf 9150666019036560490540) (lf 88520954929289) (lf 88520954929289)) (node (lf 114912455614601) (lf 127554355527716) (lf 114912455614601) (lf 114912455614601)) (lf 2056427) (lf 954870333587488792)) (node (node (lf 31338833174565) (lf 1144014369366425654) (lf 31338833174565) (lf 31338833174565)) (lf 123709085573325) (lf 8523817079) (lf 139648916504634))))))
set_option maxRecDepth 524288 in
private def p17244 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xdba346c4d7189e1c4438687130e6a1ce43468ce698fb135c63e40db81b6037c0134ce7890a0ba4036855719cd138e26b84e2986f30dc1944cef825a319a676c6450c861452370c7350dc133ae2e4862a99d3120c0bc444188820dba673cccf02f1339649d8ce385fa24e2397c6250e5e1d0e3a284db0e861952670cc390c49337e3068cdd8be218b266dc63b09b60c54302865499b317c43154c6b86b210146354cd785aa3356301862499a7155c035833b06ed32262468c8898570c7461546dd816a0eca220c6ef0db910ee214843a868b11041a083450b3933460998c44999f11643124ccd85ca2e9a665c35506e932ae2648caa9993171c391c7330e6a1c8a60bc5ef182d31fe2458c7e998f0b341378328998b073c1554cc38c6214f42384cc18c1218b2383c2ab19820ab2336c0090e0e19b2644c5fb1911300e0e98c02888b10b426984449983010c0f046cb8aea2d92341c6cb0d051bbe3a286ee997f09bc136884a997b133c65dc1b7181b124c277417b83a630320b8c17b089e05c265ccc750d8531fe2168c7e8bc310a423b81390bc2131c21e4341885a0d02616c42d18591c963938724996f056c63c4caf89ae32ba65ac6090cbd1aae21684d30bf61aaa4bbc5db0be217bc4a9897702623112659ccb30c5931fe2f78c7e992711e46494c89885a134c6444cb182be06cc0d4818d0312036c6584ad383662d6a10fcb87043e2b4a659c58f0b1231ca658c13d194132be62c8c8e985312146144bed899202f43468bed033d32b66518622828305240a08026995702f40cf4c2982ea30a43114ca98e3e187a653c615193132960458bf499472fc43984ca1810201d401346af8e8a1aba37ec7450dfa116a309c60f0c26145262ccc59065111162468444993f105464ec48f09d51b2636586c899371d2c379c7270de53266320865e992f01a40bc4c958bf6305a649c13302e9324605e8b04991f11f426184e2991b135c301863b062a195462a84e29917106c2784c89828e1112643c4810aa2189214ec29d02e5137e23d83f509bd3216321864e8e3f11541ba471b899a104427546b58d6a13ec38f871a990701a40b94c8188f60fdc2704c7f89a6111263ec4c3189d307e2168c1e98f7133420984ec96ef12e432742a185422dda358c7350d6131e6261847f189e05d463bc70d18eb1cd43464c738c16181c28a4c37986e1d0a638c31b035612e432f4c6f803a0352636c4310c8e1762635c0e3079531a621684d10889319e216844486830d042204b5796ae0c9c5a94c65885a1102612c7130e21026626a857d0b92309204bc09700160262631c4cf0c9d31862f385f50a2916b630485e50bda190432e85ab8b5616b428a4c5f8932062262ec2c9056930fe24c8c3e98b7066c06d81a8988b11e42148c4498b31c4438986c698af12542b3863098ab1c24629c7450e85314626d860506261952627c47f09c531361ac8396989702f40348ac298930ddc37ac6f50dbf1d0436f4c47885211cc21e8bf305b5311621e817518871bd43a0868a9883124461d4c3f82c6062261ec5e50bda145234bc7410d2d30ee26784ee98731c443898738986f1d1435f4c358c1230ce2fb8c31891618b2617c19b035530b626883410885151e173848502f115162a3854508e130ae30a865e98531ce4348c7130d21309e28e8570984b14742ce42418b06029412d824081af02bc25d40d381a6003406b4c238b0608f235dc71f0d75308629c85b48d371a6c39f86b2983f132c2224c1d8c1a306e24a856d0c5d3066055823e982f134c32743b589762f641da80d48dab1c1c36a4c1586b60e5a04dc09b01de02fa5fcc48908e118ce0228bf88c5718ac23086328cf71cfc33d46a989aa193a333c66700111a7e0ce88dc84eb1a7c39e86a904e90d4619983bd06a11aae24484448d271cf435546758cea1a4a609c33306a1304602e8470981714e42b8472b8e3e1caa2c0cc0b0611015e02b81f48a83073c023852f03c50f1e19a8059078e15041b0457f8afe160425d4c0f813a092411b46a58d421cfc3524c0d8b0608fa183c19d013a0934183823718171a8c35b4c098666011c297834c980f0ccc023852f069d1a8e39e86a2980b1a84356c73f0d5919fe383867e8cfb19f4368c72d0da11c660e780470a5e0782334c6690e3213ea601c585047d3006265848709d9220e17282d105ce220a371c2d505d222ca299c0490a6607a2339c0ab0b06090a338c3290e661cd436141778e6e1ce433886730dc61a441ba845702ed2ffe39386e28aef123c20b84ec8aeb15dc27e857497fb0ffc1d083ca870f0e1c1bc847097f716142db4bdf97be06c41ccc19b004d0e4e1cc845f07252fe6199843f0a560d425fbc49703152fd624b818c97e71c2c5f8c7410de92fbe0cd80b28def131c21d819f0dee2fb639a869897d7130c0cf84e10d2e1d043854be9873a0ec25f3c3a507a108be0e781d1045d2f961ac83a107fa0f2a5f1c40b17c313342754ad395a62b841058ae68b77161412145b98b7614142dc418f893206320c2c18f08c606125efc165033206c24f8c51f0add165e2c585970a2927862c685990a2922be24282d70c450b6e26b8473097e138a162c2c505b6282c16489f0858b232c45a82c5115d0b6e16d82cf13c12f7626b83fb08fe139a5edc47f09bd2f6605180a70975) (q (ReplayFast.packedGroup 6 0x258207cc93b11ba224c07c866f862e0caa07cc4c7037219bc44a895b0266056c07c85db0be235a462240f992b6056c0998d7512fa181426d8849098e10a44b1819719b61d1c3a4874b0d2e2fc463a845b0e4a067c21d817306ca03e4695896a8cdf35d426382db0e121c2c6298bf10cde10f409988968cdf0b6c3848c531aea176c3378897911e225c66d8890908f1474315466f9aea24dc16d870b17e2131c099843b0e1e1c943868c750d2e1c2426b842902b6313c3378c9302e6245c0cf8d290c56211c2a583fb1aef03dc2e34d758636329a372c5a10dc919be0ca8193094604cc2638c7d0e162fc421d8331087a176c3868c750e12314c26b842902b6313c3938173122e00ac694884700d2018c4b687ad0012181432986fd0b4a16a43374847909e211c30283650df935ce32085ad0c1233ac32e4d178e161c345f886e118ea345a6b8c1351adf0b240ba4d6d8076304a6b5c4bf09a117b632086090cba330431885ed0bca14e46b04d698592253a686c31b065519261fd8d0c8c8f197c3318cc10c62192432385390a3e1452368c6d1067d359e2ff86229acb157c2b285149a5734ac3154d638a4a35862be85148da31b441cf46d58dca1b5419f4d2980c205bc6948cfc9abf08445d3497582b606e442148939abe224c23f89749abf11e423988949abb019c3994b37975a10dc59b4d5b8a4e0d326acc0271aaf066c07281a886c30d842384ca39946187a374c6bd0dd1355639c8d53984a138a6a8c1630319353e1ac83c89a9b127c1d94d4b984a13922c4c58f0b110d2e020834a88df11bc0c44cd98ad233626a4c3551845351e25f847307d20cec36f4d458ad218aa116c22d0879350e293834e995301ac2ab8ca89a8318243184d3f8112061269ec6411a77182432e4d3981120632342c6850011158e2b185149a6f12640c54d358a5e304a699c6f30e1d34c60af818c9a5f0f5c6114d2d86b2108a695c54b0ada171c13889169a530ce421d4d278afa1672692c0bd1a2534360348d0c9a47056c16b8c929a430c740d54c4986761314624843a995b32b421e4d1f80820d3268ec1d91936194a647c46f03551aee647843c8cd71aec33546658c2a0c743324d158bfe345268dcced0975345e21e81730bb6115c68b862a9a3318bc68bc54b06e934562d4865281fb036407e4d1389921a5c36d819f09420ec22eccc4302e10a0e30882830bb11cb6243872c9a2317fc3294d0f803a052a601c0ab18050dc62458c7f0bde04b463281730672115c1b84d0d88fe15441bb837508ae11540b984370c3d342e31d8d098bfe1952677c5db19dd335616b8cd49a0f056c16b81789a0b028406a4d03892213aa37acc5509c508b65f8870b09c5079e0f3822c8dbf10ec5f8870b09a10ebe262833b0dea10ea1b7c36f0dbe0eba680c165004d33fe23f827c99fb12542b68cfb8e8a0e5267cc54b0c5d33ce295834c99cf0e841e44bf389a22fcc21e412b82ca04aa669c44918120aba17bc2f70d79198632086608e7f13240998c9306761cfa667c521069932fe63a86e7090a333c6494c8f988605ca084c10901062f7a646c0a501a9320630f845506dd31e6320865c988f339c32e4c23873a0762607c2a304460afa5f5c4c309c11d16235862e8e833194633814906991cfe621843a8e7b14841a447358c1a18ba399c2d319e5015602a84708e5b132c275413f891a04fa1a2c42d06891c9e26b8c7882ef120c0bb430783960c1a37bc4290ded1c7626b8bea8e2f11d46694705897e311a381c47d19191c061308cbe8dff135c64046ed89ae323a371c1d31845196e17286e28a67083429944e78396303a13ec4d709cd07360e6827c84ff073413f427b839a09ea0f4c1c903d108e60e58238846f072c11b423b839608ea19fc331067d10f6214843c887310a421c44e589ae139232ac4db0ca9195e26d86568ca7136c32943c389b6196a1e0c4d90785076626c83c0838f071c0ec41d7838e075a1abc72d06ad1b3e39f86ce8dd71c9c37646818e4e1a0222dc73508b51b9e39a87328db31d0436c41238e82048a36dc7410dd51af63a286da8d0b1af4342466f8d7a19ba36bc6bd0dad13ee39e84fa8ccf1cf433344fb8e2e13ea372c71d09f5129638284a48db71c0425246d98e06129222dc6ff08b50e7e372839e8d0b1b9c1cf43578db20d5a337c6db06ad048e3428122801319bc004466b8cd6002226fc4d709bd138623f84d189ae13821a0c48909a20d0267bc15f0355196626d8658915f180c4574c1983a6306202bc1d100ad19ce0e9867297f7150c5fd45bb83a616ea0f2c1cf03c9078e0e781e286930ccc1a4434f86660d3a2ecc4310bb104ae219812a83c3073c0f041f783a207da0fcc1d103f107d60e881f483e707440f941f183a207c2224c42d0891110e2168442888f10b422343a7866e0e9a1a5c33306950d36199834c86c30cd41b0424383a6090a11ec1d3047908fe0e9823e850f0754143428983aa0a22142c1d5050932d60b1818e994f190465a43198632329a636c60f18d909060e9824097c7123c5f14cd387da334a67ac35b08e133ce0ad8bdb88fe135c0bc8c7717b533c60ad82b699cf17e42f485aa9857190461545898b12184a65bc35908e104fe0c4818d027e3282627c4d705a632da36fc6df0dd51c4e29185728e23058c0c546f58dea) (ReplayFast.packedGroup 6 0xbcc5c9484388e62fca3ddc6830e291ee605e81028f4b0b543ad458587fe13aa0e0c1c118750a6e14d8624847b161411e475b88fa154c67084e281771e943c480bb0eb51ed623e84e282cf190426981668f6713041f784d08f63039c07280268f5f028406747ad88fe0fdc034827d18ee341a3d5c043008e110a2dbc5090a1e16da0b3c1670c9d1e9e5d8811116291cce3738c750e65064e2448341185a176c09681928ea712140ba4743890e132c2774733890a1ccc457473f893e0762399ccef02e9064e3018192873331941cc8c668b13319c6328129073301140a541ad89120e5a06dc6d101b5059e3208589188d036e06d86d1035e06b40b3839886cb00fc1b246ff814203a2372c3e3073d1b5e231846d0729079e2a581e68b4302342d046d1833205940d5422d897e08b2095c19902550a8623984c707e202f4268871d0e16128415046cf82b61c9a359c035019d19ee0b38d008bc313342f0467988ee1204467466d8cda13bc230846318e119b625684ab0636323c32fc31b0cbd19ae2cf865c8c93121463a8d0682e313340b8461b891e105c27945ed898e056c66845e1882613c2286c50d0b3916ae339825e8b4315ac20c83928ad315a4127824b04aa2c322b4c569161209345b64569848e094c583438b8cb23154268437d87160df4238453d8a7a14ec2384567897e10f227bc3eb18910a8636d83b2852b092c1278b8c832b065414a82a0832b06545c043fd8c0a0e7e02584d086cb14a412e81e486af038c0d442ed82b605d2164c33b08750a6e61c84d0852312143738c750c4a11640ba41f9801a08fa0cac2911781064e0ad8c2882e310442784159891e13ba0abc36b16bd054e57b8ac701ee2ca20a7c3fb09c9000e001894281fb025c56240f99ada0e3a04fc5890cbd01960988d6e800724ec0de80031119012e3a187088007224c46e893b00ca000c337804a80df054c007814e809704cc263893b0096256c037897b1a461a2c34b81b90b2221244b780bd033e065c4b1406f82b601bc16482d3129e336448b406f8266131c62285db0c56159c4b5873f0b2225ba025c93b009606e4037815b01f901be099809f00de03e407ec95f0bfe0b6c3848c5306560c3432a863b12a903e616b859112ca25cc0cb80c187e202f438e409f92a61c9a037c1330e4d012e09984c7037203040ad89750096027c2ed843d17e21c2c26883f100dd030609984c71082012c04f85db087a1aec5f8806100ce1c2c48b84d10ad20f4c1f8822f0ba208c42a1857d0b221ec461e409f8c5615a42b3891712ae019c2c8873307e225a2037c59112b1000e001894680cb2374449800312760194037866f0266131c04f87b70f6a256c4bd897d02b60b5c3018d230c82311434485db0d5e163c2c48c990cba0c342d582b504ee31b204fc32b0636225c63a870d05b501be49d88dd0006224c0328133098e027c03783190c1a315c4b6804b0372213a04fc7b70f6a35cc4be406f92762374001889300ca04cc26381b91aea213c4b0804b02b625b42b3862b0be222544bb40658266131c4bc8981063219044ae815b1aea25fc16b8d23188a31d42ed870d09a2193c26a897107e206e4425404b80d21bfc1fb8d16805712542b3838e801314fc0fc4003927606f40014007892217b2001c943111a251449d88dd11261e9c18c81b900ca131c09982db0e162fc421e843b0a3217740b8861d05d2186c2f083310e2a1a0c3868c750dc21b9c34b870918a6135c0b4893b062e10a4004802b02ae05640b6804b032e18ec04f819f0d7a194c001800709ee1d4c05e85a90c921b42025c8450f560fec025819f061202e40ca404b832201bc0d880b901f900ae263813305b61c2c5f8843b06621c3463a86970e12314c26b842902e61bf41b2804b005624e40cb863b033e1af432980bd016e16a42d285a106ae0e7a037c4a3032603e42d28652805700ac26384290ea601bc4228679032e18ec04f867b033e1af400283ab01810026263813305b61c2c5f8843d0876146438787250e1a31d437086e70d2e213c4b383fb0c92065c0cf80b90b8e03dc0b9815702b200220b8c2db0e162fc42f0870d18ea1a5c38484d702661c9c0b88cbf08b2055c0ac80610056152c2a8854d06720cc462984c700120a6c0cb863b013e067c32987530f5a02f42d483930f5e0ff43d9429b908a1eac07c819f0612065605b866a81f3128c0ca86530cda1b92004c331109e1eec4b38197033e02f405b833f0dae0022032c8dd0266224c26382db0e162fc421d8331087a24ec07c87a7063206e44c1884d00ca0bb414d895085db1ee4263813305b61c2c5f8843d087614643868c750d2e1c2426b82b1051625940cb819f017202f4176817308b2055c0ac809e85db019c03482ed067e1b3c35940658372213418c89830f720b6c3868c750e161a5c38484d702661c9c0b8845902ae05640328d2912c91a1601f80cc813f0cc462984c70852065c31d819f0d7a194c018809f07561a123d3c0f911262374446893b128a1e9c49b82d712911e9e0dc82db0e1a31d442181331a1a225c263870b17e210ec19886970e12135c0ba817108b2056c0ab815900ca1e9c4aa8d2998a6131c21481970c76067c35e8653017a02dc342c5a90b421a12421c8431a4621324a9c84305ae213244bc9831a46258244ac9530592))) (q (q (ReplayFast.packedGroup 6 0x12fc21c4d93886610c41444d918ad60e3a13bc2770e19328e651843c9b1f0d742384d8d9312362e17f89a29b130c0449d4cd78aa6335a6c3c13308793616008802302952f665ec80d48d5704b4355409f8c82027a6c1c13313753606633844909123022513c3f507de289a6bfc04302a135f617e89ac9af70bf44d74d7987ea09f26b9c45f079535be181898e9aa70bf44d946c79aa61b1a6aac5ff0e5e189424d8d548e5f17fc3974ce5860a164c6724d6d85fa22726b5c2830b2d35a647a8d4d8606263238ec12d0e3926161818984858707540e882c29a930bf417c88e49a87269417e88ec9917133c6454b618bf62d8269cc5db16c13356102804899a7149c6094cd189a6334a640c5510aae24ba164c3eb05911bde05e833b0ded31366a183be810b0214444c143030920fe27d87288e031c0466a8cd1107d21e60ea888890ef21e40ed887687ab0f546a44929892613b208ec0a1023922a618182f911d113161f584c491332394099889885bb0b4416e82e711511bee2a98551125119c634186fa85ab280416a8928898b131419d85510ce1307e30b8cf481a3095c0684671890219c2602c06103091d4e0478bf681f30d64200848f0ea603e236ec6dd04bd19c621c86f917e22ffc3988c808c4719c43114be987b62fa2358c33b0d6110ae2a8842a96c3121c60f42e185c20b5c4ef42c9898a154416483af17e211543988c8696bb33b469c40f988020d6424780f918991d4e293851d071d1cf636183288d632d7439e8b6088a3114436c46ad8c060b4431145478a3a15ba0e4c6c305ce1b9c63a86b1085622bc3a98547056a0adc2e9811f04fe30140e446a18d421ab413f42978c06121435f86c30d5e1b9c63a82b5115e0a5c0ba4d398c9e17a44f04d35811a0e5a391c6210e461702699c4af07a134b628085090ae116d628483350a1e0cdc2da4cad88ee32b2444c1cf087d20ce444806b106534ae62986589a53011c69a4d2180d22b3a1a4c527069109de0968276909b04b4308c1db055d07ce42682aa83e3185c30889e080b707c40f9805b0a8902c605882428a1b13fc2864bb9839e074c12f49f1846635944f8429385262ee2669c5fb19a527c611982290a7e27c2667c383199d078e29481e29a3b160c12141eb88c6118415f879503d5346e02780908cc718543314d17974e2f342df8bca9a0f1494293844883cb14a40f240d1814a03425b7c52d03c509de16b86030dce1ac445782b50bb609dc156424f971a093c5b74d0386be0f420f5c1eb004d34064fb806910bd33ee1ca8d2d072503761ac80dc99df0f341e88359084d334e633848919a533860e782a8868b12241a24c4d891e1004626466b8bfa19aa66ac70104ce245a664ccc90c4933461378269122d323e24d8d4c98ef0c4461b8b9298e31214173862498db0e741aa8c46984f180c2ff8a0c979f076c1144bc3866a10bc238422f8a06142c2b7822e977f309c28e896c88df1184237479583aa074415f478d979e2cec21b8bc28f1714846094627973a0bcc5df40738f261e5401340718f1a1e2c013400180e2000403946218c4211343134c5782c634e2624c2af055217541444c478bfe18ec2d48d1c987b101c276845f08c60f2c25b81a8985b131416447a58c061e92032c15b00c913de23a84f6985311d462443af88ea0eba421c4bf108510ae2428cd4824710ac0914585899a16124a8c3a512a1225605288948cf3121433c4bf9892233025f9c1691a412fbe23984bf0dbd25e624389788383124c0e0466d837a19b25e0c4cf1a052e4e31d83111a112db62d4873f0cad2d5e2168bf896a306cc0af818d18b63282594c42f066a12643048470830f18ec0c347c38f960c3c3e14b0d96ae0c8c1928b50883b0f4420e4b0b811215ca584c0e307a12c1e24384cb18c92bde2078ac48b6b16d41e84ac788322b12410c333066a125c1ca481d80ce2f6a1ebc3d30056164441083d707d22072410c82107ba206a562c333066a022c24b839080570ccc19a802a9453126466f4983893210bc19a860d02c611c2098c13502621e524c0c169058125fe2f88499198125f6403833b10111d4e173875292f7076c15540dd81ba0e941e549798996110a2b1c55d0ac5191e24886090c8d25de2498c3a92eb31f4299cc5519b50d46020852706a1040e030810283930724299405380a602424b9c01101a9212601f884892e300fc0f0496f8a46089c112c03903c107de11281f692db14142ce41f78a7e014c0fb496b8dc2332a4b4c54303e5259e2d488f092cb00dc04a496380a607d24b0c53f03e90bde1b1841c85eb0bd417b453588f628a2024c0490a6907a607580ce809b01340f445358a6a07a24afc0ab0b752576384895b88e635aa025c04b09c9015e2a1805692b31264318443f855610fc154495798120d3401d823292ab0e1460447af806a04143d749538916134c2f78c6492a303945f7474b89aa346a379c49519f502a609380a9004d076623d827c830f0f8c2d481870ca6113422a84d11a6607620c3c74b0e9a1bcc61281d9089613420a2c48d010205140c3494f88f60fd41cf4389807614841c4834c912f160c29482590b39225612b803f01a9224e392870e909f134c26a8c1284ab213c5ba82551629213e12782531615213615781290511212e00580170299212629481e0908b) (ReplayFast.packedGroup 6 0x23b4477819311e51aa626186a913421ed44cf46a992ea276c13b898e854306d4150887b0b260c0444642a183720c5c354885111ce1f04637899902660a842c889948d5311fc0dc831b02b61aa447d8785106a181463788f3097e21e46238d7111c921e62f885911a8a23bc5f988d08d5306d46358c6f12a621e43544c6b836a0c842c98301000530ce186885313221f1c3e288e9113a31544d88c33135604cc6354c5584ee01923dac63b1a1231543da48a59136229c43d8da91149311e18686890d5e311c4724c6f98660ccc4a94c6b854216444d3406598fa263c386897518ea01944c3498f931e26ca13bc15b05ae31f413b87268e0f3314383498f85fe263a4c6c98d05fe23d20dcc1b9065d0026114800904651b4e0af86d297ff06a425b8c6a8e5f15443974bcd865232e464b473f8e7a05e20e4c2d702b6180c1898c7703920ca239cc49119bd1cde2d48bcc8d9b0d541ef85a90e7e3442348c0690aa20fe464387370e722ffc34886cc98bb07fc5d242838bd60a0a5bccb79172a20fe28c883e988f056c13c8c5c928b25143174c31828e111a456c14711592db662986ef0b520f9c5b64c11811e063a228cc4708a21d1a01ec03d18de05325a6c4831905198e18e866286c330441b045ed859e17b2338c13300d2161c33887b896872d3410b8b428d53134c21689530bde31fc3158c31066614840228d850c16181c093857f0a29143632186a90a1930ce24585ef196530a65c4821317052fd60368ce880cb11fc03244038806353a5f9c3f11ab905c60348170876b01041da4be9891a3192582c03b1ab524f63958733960a2d541248b4e8e57091406946d38112063a14bc26d1a95072614b81c88d9b113c64b429782b60a5a210c085004d06260af8085127a06340c4842100f604f46ac466782b61cca332c2e718ed0f865f984b90cc90f061aa83e1078113e631d865682470cc428c833f0d9a1b4c39585e309f2174c0918666951f2a8454f82b3151d0a0e3218282972b04cc21d466b9a5631f222dc4d71a5e19ac22d4b79898e361a456c5f711592c0e2638133033d2b6e0de8c3a9597132405e8be892ef134c25d4949893232c24a3c12d195503fe07f84e48e7b31d439e494588e20e040c649438bfe196249fcb9506d62b6a49ec08f17e921060ae813d18bd1c062b4825f12751aee59488188d1f0bcc558467d82be06a2132c86b04e228c2131c7011276098c497826b1075098e131826510e102b605680e881db2c0c0768aca818719f406145e182c20152220c15912890f563068c3282e30d5426c8483085204cc26386bb02e6176c344868f0dfa2ffc2fe8cf9199505660ac81bd1276338c46e415992ee22340ac84cd02e2251c2f084ef108212444a48b79127609cc5aa4159888224fc4bb888d128e31044a483d510820fcc267874302b2250c49e855100d2369c614434f8a7614f41c3834f091615d2683c48b09a618b20cdc19b0351303618b8288878f1264304815f036e303425384ab095a11c469d83c7035113ce0db84f2857b183415e4cb587de13920a8cc3f196a00dc0a841f58922133c2f888750c59017602e81f4972711f437a8b928c5b193c315862d0a7633b2633c16100fa2fd20bac15b05ae05d2467c46908ba062a43ac5f5108d1b5619886d4907b0bf46c444499a0e112463383bd0912347a419c833107a01b40338874906720cc46744f3892613ca650c25912dd0bb616782ec992f120c64b488981b632844444dad809e1bfa30dc199035117662ec85868277101c30d411f823e04ea69cc35b072932461d183d0921f12fc26084c3121d1eee0e781d104510a6e23e829a837f06fc1974577837615da32ec65d01ff1eec07f4c3988fa154426f8c390c3d02a60c68189009e00dc0544c6d976618745da444f889e115c1ba4c2d80d60fb4578416d8906115c0b6837496f319b40de894b16f205c44a34b798e86250c23b84cf02b224f42a889390c760cb449b82d7062a1cba0b8c17108812dc65b88c5517252dc623e827c928304b469c432d862e0cb205fc02d033a02fa358cb7116f2081c5b443618a8a0d8233cc64118c50b7619082dd05890ade30282b68cbb13041f884e4824f049c0a5461b81c630b40dd84a9095a0f2c23681a88883322c420893f11ba034c64843d5899e251c1ea894b127e15dc49e83eb0aa211044a084070d6111061f58c6d12710f564a3893f12ee30ec32084cf0e86186c33c846109e2250c49e865d07a6101c2a8833b0b3e25041ea835508811ac649e893f18021ac44a14cb1996206645a84dab8b0630626d4c4c30e05369e09988dc8fe71fcc654c163187b18343ca4c2d837630f22b3c4730acd10e623984388b0f11d461640b18b0e02c21b8c4d306e11cce16b8732903b1204654419385ae064a35dc4790d750b7e16f881c9b4b156c31443418bde0d02421c1351085368e3058630926b158c119483d907a01a449a429d853a05e26a5c2cd065120fe41f85e296db196422a8b6c98d3018467e43a18742340a456c48b18d10b866a5874c85970b8445682cb1165167629481db0b39037620280dc81a300fc068491f9296076c48f4da184e626ba6cfc181046136761fd827c9a5734ac3844d999b3221a41fd8a2a9b3715442e04d9987ee0fd44384ce183aa33826cbc07d17ed365617388b08873)) (q (ReplayFast.packedGroup 6 0x1f3c23e801307c613443848c53004234343ee406385d2018a039c49706660cd41c78391011e34b2010c63b1a29004e00987d880371f5c32481a6802700843eb81a703721d643c381a700260c0468685930f79004e039876b0f0e1f3c1f28301004201cc6d481a70026006c190859300060cb43d4401b8912048a009c0130036024c05d412389a60ccc00980250296110a05dc0bb00d21f3205dcaf10b22107a039c1a7036a09e2010c1a70382069c01081c3191500860d387cf09b2048c05d80210ed21df43bd874f032e132433681bd073a1e043a1863b0efe10a419d81308043048c009801b012602ec01080cf034e0a740de80130036024c199802500421d0c0a682a10f2201cc3a8833b00d22b32150c2a110ae312c40f42a1866604cc59a8afd067602f43b0429d90361d8c0de8d2084f30cbc0d3417184e60ca2091c33300260cd400d848f024610540b8423f8366057c652414b829631920dfc333002600944bc8b07029717ec0a541a7862e1f2a0b8c091072104c63748aca82470ccc19a848f082a364205dc013066e0084266871b17c610442438c4d0b2a0332015c02b062e35d43e5402b817600ac19989530cde048a015c131037e0c5c3bc802b0f9e0f940b881a70666254c404895b0e12314c66d839f0fe904c605d87cf062e05c40df802b034e03ac28880250a0220342f8813110460f6c11f882b0656164c6a28c0d0e0d08fe3e7850f0a1216f42d485b308462f5a098c7cf0a1e0084284859b0b2208fc3db85b310560f9c2d48bd717420eec1268b24817705c405d83dd0fd102ee0df80bb0eda0bfc3b440bb8f9e00ac0b88317054202ec3f182ff0f1d02ee1f2833312a609e4270870b0d2e0094288828701d604c43c48197160604cc65580bb0b361f92098c3e500260094010801b05fe04c4421829d02aa056c038804b05790a762ed84e10e1a31d423f833305be2d3414e878318d21e4213cc013004a008400d807305fe1f9a0d3c781105a0f943cf819717d60bfc38587eb0d2e069c65588250602166c3de402b858e00ac13c81b90ec9069e199812d0266069c4144279805606fc17a831904f10bd6009802505ea30d40a54279837e09e40098025029a1efc0128511051217c41564279837e00ac1eb827887bb0bfc3cc42798516009428882870026052c17a83190ede1dfc3b4827902722ce21ebc02b051600940df801302960bd418c813105fe0094288828b050e004c010801b00e209e459c42f58c120ccc24584430956197a015c2c7062e1d7c40c81bf062e1de40b8880d0f9e1e3c17a8805005616dc69e42f586660f744a982f4858f06fc0b883170f9e0ccc31d82c7101a1de43af847f087a1fd430283150f1e0a84372881107ae00ac4a982f5100910f6406839f82d2019413b8495100a0f743c782f5901204cc5f7897d0b3620f2163c1b90eb106fe0df82f500960b1a17ac3170f9e05c417a81bf0ebe057c35d880d07ca0a84170c2e119b50bd618b82f513061fd217ac04b037e0b1e010801b036a057c07481ae85430e7c3cc84c7087906fe3e7831702e206fc199880d12a620242148473097e0a844028ac501162bdc56383d31042201c408856d073a1e8c0c3895b0d762064384870d02aa058c653864112fe1abc377845b0fea0c343f18455058d0a8619989530542314c24c806502be1fd466d86ba854320341ee895d101105c60b881b7188105c63e7831702e2124456d417189221de403282a10f1e1fd440482f5100e05c43af81bb18f505c60ad844710220f9c2488bc1081605c440242f58542202421487790f1e04cc26381970922019401285110512004c0a684d900420ea41ce85330ebe033c05e8cab15fe0bd434a45338376310224ec1b30da50e7e26184bf073d114e0af8b28888f124438d402b883200aa0abc15716c910f61998953104d0e7e1998013004a008400d895300e50c6e18e8ca6862f0bf43c342a18666004c0128979160e17dc0a54277891618345e141a7891617dc22341938bee12346184123804a144414480130be20ab40a680b7836a0cba032c60d02d22f0a031c4c30eb61164393404b862e0c6c18681b903260cbc0de81b5034e012c4cd89ad13ae216447a88a1131a056c17f819719b60a843a3874918ea2fc434b89d50fae1f4c2f888751a0e27442638133160611e4655843b087a2d340b980b9016e018c091404b89ae1bac025899d13222684473889b07f618ec261819708fe3674180839f0e121c2c49b845318a62db42cd86d90cae265c1cd859f19dd012e375804b1366276447d88a707f6263c5f5870b0d2e130c6ae8197060209dc4a5891f13b6166c2f889cd128e0aba025c6eb0c0a019444e887b114618ec26183fb0095019630286eb09ae11fc0ad8533135e23a462a83fb17ba130c03289b10e120e7c2f88c5316da127431a865913521bf4327859f06a612a41e8453392ea23dc2998bdc8dd7214442d8853106a25d441742c784f20b1c15a46a981de2b0a1d8c6eb0761064e0c98649837a0cba0c9c1b9062e0c6c186832f036a069c0c9899b135a275c42c88a1131a0a844ea88590fae1f4c2f885911a8a32cc31589cb123a12542e789c5012e30b2150c2d71a162e9c598874901e619220c9c32f036a06e418b831b061a30cc15088a50d5223e447d88e7106a1c0c3d684c1097e) (ReplayFast.packedGroup 6 0x18e45bc405782c618543ca831d078e06cc0d7805701c6004c02f447588ea1bda032c065057113ce2d384fb0ced13662638c9318860c5a1e3c615063a260215cc2fd136102be2dd895f015d039e21a80e6851b0c1426c413985fa0c142c9889080cb04e403286411a7616bc00982fd06061f7c2d68cea80cb019414684990c12057c1e384f31976129c15c428d851a04e4229428d8a3e11cc26384e30e1e1c941468065093204e4281827307f634f42cf85c50a963502281c2fd06062172081c12d033a040c69b4483825a34da229c2fd06062792146c06508a607440ffc2fd04a107460d9849d093232c469885030a1607440e7848303fe0a3228fc1391ad1144625981a88a1f12b40d4413992fe019609c806505fa0c0c33c85f111550ae61be863080cb0ae4248860902d20c7403282c30c8d0ae617e83030cf2176c2f885ed13b907ae17e88bc82db2d341fc816c827335b418d8479026635f463e870d18ea0bf4176899081cf04e41fe40df8be22fe2042cd5701ce009a02fc1b318ae117c69f808902c6316c042813d01b607ac01382b901be017a284c2fd1439008631d84db004114065fd86dc89fb16c44f044f185fa26aa08ec11d0235138658a8afb01ea2c8207ec83301f913662c98158845b02f411644b5895212d432744cd92d606d213cc5a904f112fe23088f2895732a44c189488937130c0a7448381162c2a230c9ab00360bf44dd442182be30bc21044518a4614b4317444384aa0904127441f8606262a197c313059e11fc19740498c6e08143508048865f0a64194849b0d8d0a6662882cf186d02b626784f0804300841ce845080b3016423284bb065e02b20ecc3e903b10a3617e87a0843b0a3414c8b38841f083c5bf8ad1043a2dd2204cc6d174d0cde19b8408852b110c126c41f049a2e3210ac20f16f62dd410c8ad0841f0854576820f15d1085610a8d5e849f093c14a824716e90cd619a83370792004a22dc45f0e8907e60fc81e08887164c371443d89a6190c2f4864e88130cd42048012885f007c4b9424d849a2c5220fc24704a62c3a208c42d12ed102620483ca87fb22644c540af815e06a21f0c57d0b923082105c60318710806291857083ff07fc5a18b4a83ff08045ac81ff168d0806100820b168906e60dc8c3a80af0f8402b81ae86c303945f3434f82c2365a196c60318e10c1e0998bed19250aae0468cfc84eb0c4c1fe42518606261a11bc361057d01be037832d055508d646982e5120d084e0fe888305c60b3445a42118ac618aa103c49919b902ae05580e883fb07f44438883111507f60fe892105ae24c20fec2cf1106248a0ebc4fd12d902fe0068d0e8137122c01685f30c5101361a78572805b148428f8c6480070a2c0fe8003005a013410380bf153a075c34e867f14f6067404d867314dd081e0018a8c809b000c1288a8c8007094c10981db0966013410380bf153a10b4232846708d208f42a48dab044208444678327000606a2109c1fd017e2a741298259122d084653c819d04a62372026c0bf153a08f429f8ca104b2119c2348253009a0a944678a9b14b22af453d8ab3057e05bc159888e809b02fc54e823d0a7e14c465082590b0607f40e98431085e10b412989170ac635944678c07042229d453c8c1900990846216819d11c2238c43b823702de0b9c20841fd840e02fc54e846508ce0844109820503fa08f412c854912de29620fec21303fa2a32109ca9b042308d4108853f04262a2c10d8a888427083c1098ab6842308d40fd89630422293410c8a888423083c1088a54846b02fc54e8235047b074c218842f0b0614a428a42358a7e08d410c821d156d08d629f823514ae086c52a423589fa07ec05f8a9d007209640f0420794f602fc54e81d3046a08f41e2819d1536081c11588d0840f07f4103423d8a86107c157404d94da0c9c0778275009908d605f8a9d04b208f205fca7b017e02d411a825f060d02fe05f82a5005f129c258864e805b00bc0168a72869310b4232845d19a60d2401d8396817f02fc559430784921a7a11bcabb086e2ad205fc235016a0bcc124809d051608dc353867f14f6067418380bf11be09b412f81db11a9107e218842f1ac5081e1038a8a882b1a8c11b44118006292a1f2ccd5040a09d21eec03b19a50f5e1b18096878b14e4218842f0a3a35821e0c42d086600dc0c0814c873f29dc0b78a5086e3117425d432f88ca0f1425d42398af601243528238865b04a40a641a78036069c3e3432b8f961f641398758863311f46aa413188e604c20bac48502e90c5e23c8b9485eb16d400942df84ba2122164c93513e10b1e2418370857b11dc65142a188ee0b2214ec47b1af109e63298c9b078108b61f8865c828b057c0a280da835b01041a883bd035a356a10fcb3717690836106822d043e086c10c8ad6845b083456a8b83043a2e22106c22d041a08141038aea841b08b4570820d174908b6101820b04122b9a0e1c22d03861ac4101820b16e508b61168c29041e085c5c3422d96d22d9c10d8b6a838707f41008c5c83831a6c17540b9898e02e409b819e837b0c140ac41b988c231e20dac6f10e921b320a5c437160104c6099822c817704b462740938b962c840778bb0809712541ca401380261f1a015c13305d9004e01580130fb5006e025832a80271e1c00d81a70986)))) (q (q (q (ReplayFast.packedGroup 6 0x26ba05fc0bf037d03e62c689e11aca34e205fccbd0276133c17e80bf0aee269205fc0bf097e01246b681eb05fa0b9c09d828d08ee17fc4d2885304e606f40ac859b134e03e41f9854b1991056632889a90b721cda09dc1590276012405f84bf1ada0b9c17e81eb0aa232fc0da89a882b30a3405f84bf009235b409982e705fa07444338305054205642cd886283a302fc25f80491ada0bf41738133051a17fc34880690bb206f42cd8a188247154409141bf9aa632f417e80bf097e19e42ed81bf113907261688d9480df01bc30841bf898e012409982e7188a116465640bf85fa0c0c05f8c89130d048e2d485c50e421bbc62986cc817f0124265848703fe2d840968d6d03d6048c0e482fd037e10b405f899102d2307c0de82830f8a278205fc1ff16c205242fd81d1037602fc60041d1809235b40f5812305fa17fc17381d0839317fc24281c90626199c17687490cea196439d85bf18e1048e0ff81231aa507ae17e828d135d074642986911349054e0d981d0829f0c841094145995e012209cc4c7062d04be3768048824f1eec16440ed82a603b407986a8824717ec33c41038c82325207ec6171b1d03a62fd86108093012415c40bf960e105c2098d5a809b0e1c026409b93c231cc6d24065861a0b0202cc4990bee051c4568193030a11bc081404980ca012402c809b017e2f0206fc1d5198902fe63f8953008a17bc05f8ccf0c5502fe1dc89528137026c39c841e813732f404d8cbd017e037c20f409b883e215c22389c9017a133c64f859319b2026a05fc145083e215c2f884cf05fa193c45d8a1f13f618d413983130531026e06980fc80b3012403281eb0136016427882fd10a6322463f812d05fa254c19c84c306061f7c1828c6f129a27941fd814f0e1634942cd89e280b3026c19081c508c210b424584d30bde31fc4a98123008a03a41cc80bf1b0a049c00b81250352016463f812d130a0bf418182db115503a663f812d05fa254c19c83d501d204bc45887ed18fa1c2c38686e118ea31bc4ce83fb1a4a27e41a089f71a020b1a097c2fd09860b6c1828139112222fc1fd814f0e1634942cd88b881d3217c16d8830813704bc6a6405981d21834238835d00b2026c676412f825e27441ea82fd13f904be15a850905fa04bc0ad82cf18fe04b418982b704e62f3414c83291426128c36083410d2e32ac50b42b78ff231bc51142b585fa2192033c06705c605e20f5c06509e20e2c0f58c891add07ae0f5838b056a0f546b742b5871631fc096835683d70e2c4eb414585fa2882081c3890c5d01262998048805b17dc3a0802d0e6901261d7806509e201240f5814505fa35b40af81b318b604fc081414583d6254c199865106420ac417e830311561f7c0d9831f028907ae17e8c89113904be64481ea809301941d784f105fa0c0c6be8049130e0f544c8404998fa1c3463a870918a61abc23f860506260b3c0ad832f05b60adc628866b056a05e40978048875f0ebc6a9413f9952260c09f435786ae12921d7c06509e20e2e3208c1686af0b6c17e89fe85b70b3c367427588c606a211bc50f09d9019603282b883a3022469841898b3606220a8c4ad16ed02160af8d57010a0f0c0134121834e009a081c30313b90196032832119c901960818cbd00ca114c081806505161ce4090899c80cb07fc08187390a6632f40328151046e20bc42887550eae0f1a0a8c533197a054442d41039af6040c0ff412982be12640d98b51025206641ab410384ea057c6be82db0e1e1c942f8849900ca069c0e88d5307160bf4429827307f6040c4c8860d0c5e152c2e3438b860a338a13ac1ff04ea35b214bc59b134d09d613a8d7d05fa264417e8133060a24e42cd89a71a8e269424a8cde84eb0a2c0328275098e0a5c17e8305117a0ffc44842e18106002214bc133059e056c39387d50fa20f1a13ac8a702660b3c0ad872713ad0486032827505fa0c4c30284db085222fc3fd87fd08f200ac16785ed02b61a243458c7509b21abc62986fd17e2146415a82b70a6e048213ac2fd1449054626782730be20bf40de864f0c86163428188c282070a2c13984c70c0a0c4c14b847305b60fec13a82e107161c5425186390c6e1694341859b020611cc2638bef01820cc43fb8150852f0c4c158849904e6131c17e859b142e02f41f983af124e0a5c35f86c10d8a314c34b868118a21ee425180610906067a1d7c5f10b36285c0ed861103e604b4218860708e2306c31783531426152c1d74237899e12442f8823705fa06f43b987770b3218b211bc7390be22f041e984cf092209cc17e81bd0c9e1914321859b0b32140c11b87ef0fda27e44f08c730ce218a42ad89f68a0716642cd85f117820f4c24888010ffe286c4f08c730ce218a42ad8a14894b0bf446143ff85b61c54364870918a622ac2f887750ee218141898c51198e196431c8637110a1694308812d02a10f0e28885e08337066c013427f87fe339a02ec4710a8a0172090c5d308f2136c263842916f2178c31c872907861a4c2bc827f024212921e3c4db0852056c23c860500561a2437e8313059e1abc15b85370bda0ad42e9868b17e2314c2638303078e314211bc31300560b3c39e415185b61c2c5f884730e0a20fc21d412982be126430684ab187e054411f8433025208da27dc1ed045500ae23c802a878f) (ReplayFast.packedGroup 6 0x1c0c46640498036012407f404d8056201c655875e809330ac16e8593005a006c26e819702d20b74015807718fa020c384870b02a2314c34b859b009207140d5830d05ea0134668812d19562152026cc7d0e161a5c0cb802b097e0d1c0998cab10e50126015801b05ba01dc3e48013009a134c00980830b36166463e870f0e4a12d41418169005627840f880490e82117c0318a43148a28b45138d9b0b3e2c240844063898600ac4e083330f6a07b4032404d8b3631f43858bf1050600ac25f8347026604e45218817148a2734031833b13c224cc516855f03b613ea016c2dd003600b4192804d01fd040e0ed85f112f607cc2eb8c1a809b17c4015804d18fe254c081812d029207fc5068c4f1266076c4bd81f30bae166c27f8c1b069907fe0158975132501362f8859300560d1c026859b1b0631f438787250be200ac69e859f09ba330431584950a9607fc51385c0809b31f43868c750e162fc43848c5308fe00ac19b8a0d026604e40ad8c4f02e60ce449980610b3633f41768d47145900b616e8593003600ac0b4802d06ae268a016c60d085a31fc4a98305005a0524290804c86af0b7418d8325003600ac4e18347805626ec31d8c7d0e162fc434b81970986135c0158429160604e436c83ab067f166c4db43378056281c4ba8a3c8667246c4da868d138109de63e870d18ea00ac4c98d23138102663208d3d0c9e0264315402d8be23074306879509a6254c13b8305005a0d1c2ae8ced1ad50cbe015892100c6282a192c01b00ed0b7600d802b12760c0407f4141834e0502163cb231636187459342c587e21ee2084c5bd0211039e21a80e685730b5c15c42c385c60b1a0f5c2dd0589034e1dd80d2836f07ac6044191836e0b0a029c22100a506261de819082a7054c0c443238da2108209fc163027d04a665481288643182c661402d891600b211ac02b0469012621682830091021e24b8086863318ec18c431d9022203c4a4431987ea137c4a7870d0bfa11543708d18862f1bd466d419b82be21040cd40a982be02a467b431388e614d2182c5f709161cd2181c99d1402154450542d197622eb41d68b14846b08d416682d111b5021e0b18143010e062a0dfc6f909420ec2014c029037d0bf6015885480d301a41fc8af085eb28d45198d0b141d0bb651a8cdb14050b862a883df09990b6e01588e885a700ac47242cb90c2335c41d42c990d200ac41b42c585960b12163c16b0cb60b4c50542c3892634c2084c109138505de1fc855100d205dc64342c189021cba15cc60319e10ade01588ee856b196c0fe42a1805623e214cc02b11a10a5e1f7886a826b0a5c3cb4105820a36b2073c3fd01ce04d443d42978056202a0b2c1650c350a362f2850c850314944234279821a1aca12bc0a504ae1a120dac363084d02fe42a802b1069015605f88f680a3014402a40cd848a03320d8c03903620e342128095036a0e82132c5410bf634a2128c92f00562362121c9bd045b00ac47a4031813a00c20c1c18302fe11c20a2c14511ed084e2918c0a80a700e402941ff946228ec5158d47147d07ae69483830e59025e04a8097093217820eec3f113a507461b1834c837f05bc08f41b5809e06d20d8c38d0361034e12e810f01a506f61c18c08836317340d840c38b96349a018c03101860cfa0dac10b012906c629c82270e25035e06b825e8323149c68f415591d623a418888fa828b23ac1398834825f259c47d40d78b0602c406b8242824b0994495412394560cec51840a9815206ba010c4c907b20082084c9bf0b5226e207fc02b1345002e00581dd05c103ce092839881b7154424083f90bfe09e40da835502461b840798374817f00ac4df409f8056262203bc89f00570c140158ce28093122460f89e08057012405f802b0b2605a404f848505ce05ac0ff8283037a130c097870b0e1a1b6c63a80ff0c2a198c18e859b0586036c084814504de069c27e82fd034e24644d389a903b601dc5e783ef073a14020a2c5931af5042618e8321038a2c3207fc1bd0b26036c192812f0e12314c04f804905ce0bf44d98319128616fc4d740db8092027c1738ba680570bf401540838bb617ec09884be8057094407f8991025e1c3463a809f05b600ac09684bf0b363342037c1db00dd01de030808300ee05e406d8155021104ee30182d10c49027e6b6809f037a01242618b93028a04ec17282d10322069c42987c51232017c4c8419182760c8c024812f0e161b6c3848c5309862e4c6848305093e24e42c989af0b360fec4d380bd076504ee0a2804909862e4c0af819102760c3418981a710a61f144c881b318b604ac444413b809204bc38686e708fa17fc31287150d921c2462984c317260ca44a183050b7e04ec49c419182be0644192804909862e4c097847d0e1a1b9c1868d670bb60c1449c81510362036411682968323012409787150d92130c5c98329060a36842c98938828b01242618b9304a1004e00980e3066e0bd2095c13d050204aa07fc0bf1359027e18281bd1aa635b417e809f01fe214c02b825081ff027c024885313220b44569409f85fa30ac49c8991013e164c6d0409f825e1c34373804908fa1ab42ed81ff0b36269c05e83f105a21f140d384c302be051407f830d01b2027c0d889af03221e94060884d123106f605f8d7c82b30df42b7413b8b26)) (q (ReplayFast.packedGroup 6 0x20c06b8083005626fc009802d001e125c1b1801708fa18640cb808302be05ac26184dd0056322425f8027025a013c0fd808f0dda1c14384870b0e1e20f42ed85dd0bbe1bbc629869717e21c940ed897b01be067c21d83310672166c00e804d19f6152c2b2855f00ae07cc6c980250c1e32dc0ac847115e20d4c6bb875d10d621b40008d2f0b4613ca02bc28301f1013e013812d002e004c041804f08fa065c015830109360fec060893b0e1e1c942cd892b024a154c2e3404f8026015a013c02b0106005c23e8013005a057c0078753004e1bb438686e705960c0449d8bf700c2166c48d86ed0e2a1a0c38686e708fa00ac66b8271058a280a013c02d02be003c3a98017010600ac01385531235009e015802d0106005c30c800f002604ac043834f19c2013c24b86ed0e1e1c9438a86830e1a1b9c388806102be1d4c23e806500ae0c0449d859b00b2009c02d85db0c3e17fc4e1405b855e096412e89510212170202cc02b0f46201c13882c480af020c17e404f87a60fec1f1801d00e621b401380e517c900761fd8296802700b411f800f801e04b400b84c308fa00ac04180131b3213443858697032e21541808cab067e24ea009c02d003a005c30c8089045e004c02781db016d013e041883c8027015c009805e803b00b40158083002e186402781b30d95003e00b847d010600b4261802b00b23664268870b17e201ec64484bf001e0c0449d86110bb610e42cd8122801f005c0168c89097e10a402d864100f607ec261847d0056020c02c8d9909a21c34373870b17e21b6c384828b032e05ac26e84d700c602142ed8567087204dc04a83011276076c1548c491b2600740078199012e1af41cd84bb09aa109c067819d1641025e015863d0c7e025c2a685510a9e200c36a80bd191d025e19886210c3e180c30087f114020bac19e86b4812b130c01582c904162182042c07b0056020c3088d8880f7130c00b847d0056020c02c8d9909a21c3c392870d0dc21b9c02d8619005a13742ba804f191212fc03d8065010a176c30f86210c060b54430881d124102160428427167a2f4c21b819d17a20d2c58f40858b36098c2e3406580ca198a03dc4c308fa00ac6cc84d10e1a1b844388a2b125e0c0438b893b0b3628c2032c59f0b81016600b808300b200b202dc083005626fc0168083002e186426e8059098611f40158d9909a21c34373805b00c6309c180893b0c22176c30f8c3906061c0c516406389ba020c00b847d005a01640158d990986134402d81fb0e162fc434b828b032e05ac1588855060224ec0ed86110bb603a425f80b90872018c2cd842680c72df45e4851b0382071a02dc619005615d40278b3f17aa067421383bb1645016630c802b036634fc2ba8b65009f1bec6408a2a802f020c01589c101fe005c015808301ad005e05d8016804b065c015806500c5005e0168059002e013c041802b004a04b40c0883d020617c406f8c890932016c2ad82070c0e01de0d389e080b718bc379846708d60ce402d8397041a0f4c5f7892c804b17c4016849902be34dc67082af055a364c03b802507020e344b781830c0e0f8419a89e0804b00b40af84990be20ab46c9807719c2020c3178607051200944f0883c802f00b4041815f098600ac6cc84e50e121c2c629869700b217c4031807b060204b449d82af03b6005a03dc197005620f4655859b05d9018e4398cdb10c1005e24c8d37055e0ab401c8095002e0a2421886070bc10166514802c809f00b424c808302be130c0158c5f031a00dc2f8804f1822319c031805903e6073c041802d063e02a419587c316a5016624c815f031a317c01b8841130618346548735010a066c4b0810501560afc1518700809f17c402c8d99062613443848c5300f60c7c24c815f031a317c0d78129009e336c4b2881710320c8a03dc49902be063462f80371082260c3068ca90e6a021404b807b181e066c37f80ab0e01025e01b8965012e013c288412989321fcc3fa80a88177020c01589c1017603fe0168083005625fc06bc2ff131102ee041802d005602ec0e78513102632a417f87e10be207ca05dc08300562704016815f0366020c261802b0176035c17f89df13de27cc66d8605062a18ec3a6894f184a279c07f89eb01c62ffa07fc18707c60e744ad89e9068227b206bc15f0366316c09f8983025102ee24c81b300b212ac2f8831d1292202411f8d310fea2064402847300c20c5418c40b7801208cc11481ef0a8d020e05b802c80c710c43038063012d01de3058cf480c712642f38607128900b600d802d0056362a016c01b005a027a024c02b1b1900b600d802b13460c9463e870d18ea012401682dd0036020c13b84bf0b36018c05d817480c70b74031802d003601240cb832504ee12fc2fd85930c82166c269842d08fe00ac501899d07de01dc06b832f017704b4668408380c61904192847f032e012401682dd003600ac4098815010610b42fd84d302ce166c5208a3307de01dc05d80d783b6035a05dc02b141624c405d8cd0810700ac505815b18fa1c3463a847f097e04c409985db189e05cc49880610c22076c425800880ef02d438e844880cb32ac1764063809200b416e801b00c6164c63e870d18ea1b9c01581ff14862834522842b1a4605d451686ab097d018e016801b0092130c01588cb1166) (ReplayFast.packedGroup 6 0x53c1c6808b0302353c494823504a20894541407d80361194233845d072a0e3c31780b3029e060411a883b024a24c446b80bd150a18745344053829a000c151802902ce2a740c381cf086201dc04a81590036010c232845d0a7e150c1ca838f0166014c0c08a85043609442df868f00f900ce54b82f3075a283a017c02f14ca2a845498a55157202741028238805f006c019802f14c500ce179803300560c9c54788fe806724944fa8a8f05660864527402f953e294c5488ab101ee0c9c1f240298006098c233845d029a00a4232838f072a00bc05c8a9d0062077c110824b047900be001803108ca11740148395071e0f0408780d1127900a60018263029a0a8c018846708d2303c2b58223112e2a741238a9f151e05ba001c14d08ca119c234845d005e14b4152800300660e545fb8029021607d40fc8a9d15422a7c111856d00360e7c17982bf1182072445b410b80521174232803307220e5401880b904922a72014c14d02b2006c017846900662fdc00182a50516047c0fa8a9d154229dc54f8a51073e0bcc45b888500560b340858028823f059c0a6802f08d200cc5fb8003054a2a745508a77153e29841cf82f3033a21f2019c003029a00bc152828b154229dc5518a9f006607dc0ac8167030e2a7453082f3033a047a0fbc14d005e0a940018a9f0a5a00c4232846708d211740fd819f04420e3c15f8a8f0186152411e8a9d02df0bcc4c8411f8036242c46a82e3059a047c085c0050d0d000e13e8a9d03ee000a03ec32704362492001c14d005e0a9413e8a9d02de000c216846708d2298c5328a5b01720bcc193801b02b2284448589250266042c10d88b7057e299c03e896084fb05bc017852d00621194233845d047a059c65081fb071e0884125c0c30a9105be018846508ba0e541c8816f0493173c44b416f896212cc0a6802f054a2a742348bf7000612bc253824702b2092c5318a6514b60924179821902de2212125ca9d03ef091c0c341f580622252085c00314ca086c1018a6703ee297a059c4b3095e10cc03c810b016604820d8c8f704de23aa0a6c42d086635fc2188433050e00960128098806302dc13e840b081a103c1b1846508ba053429481b1072a07ec047801b006106c629480b9153a08f42c1855f03e905361dd827c80630714540842d086600e40d8814d150a29c428b824b030e2a041d48a5d02ce2a740ce80308497092c13d427d895e1194253845d077e0e441c7819f030d09ee52e825314fd092e1258257153a091c53f424b8496090454e427784a61022138c3ef07f620e20cacb7b170218745bf4091832a0262028c0510121092e1258a7c84c714a4021815284bf06bc126425d85a623f212dc2e317e909661678c588477130465a413f815604fa02cc4af00b1078e0f18148844f157427d4029851e00a20d8c227036104be0978054829309340a441fd8a7a30520a7c2b5029e07f416188ca80b7016c5888b2b01e22e8a0e6c2e505c62202002c6a30d2609ec0e6800509ea08ea124ca490975091655384ba847f2824000890083c3078408b422f9392215c1f883db148d08a6114886f07e6274a114c3f107de21c2112c225146e0f9c437422587f60f8c436421d8056242204cc01b01310846185802b0611082e015820a841b171c449827c8247048c0d4420b85f623a2039c6070c1601da022c04500e5002e005807280af015c039407b848a01ea103c5ab00e507fe122828c83f7091411241f9848a25c2061c245018500f6122803c80df01bc039412b825601ca0fac24503f107ce1228bd883e3091468241ef848a10ba0ebc24503ad0796308807282f709140bd41e1848a36aa0edc2451a4d071e12283b4838309140f241af848a1b8a07fc0ff00e506ae5e78072834f09145df419f848a25ba0cdc245180506661228718831b1634039418784ba01ca0b9c25b00e5059e12c807282b3076c0394153848a078206ac24501a9052e2cc80728293097c03940c5818a01ca064c0c900e50116321864b0291007639684cb090e31fc2f78953087a052c63180450c8a0ee46ad801d068905460b48c1e80ef01dc039414b8a4e17e458340cb819601ca02ac01b00a905262cc801c827f04a43174139953a091c1258a86826f14fc1004057834e015a00ec1a7003904c60d387b08257069c0a94129834e31ca093c1a70421048e0d3867a820b069c0fa4103834e049a07fc1a703e1001e0d3800681fb069c3a540f9834e359207ac1a719d903be0d38c6081d3069c30940e5834e2f7a06fc1a70b2d035e0d38514819f090456e40c186c615ca05dcb2702962c7205ccaad049229aa011cb4904962d3a00cc0230022007c00c876700e232a43cd40ab815600ac3c240b78b3601ca055c01b0f9102a6015879c813f074c0e78bb90ad201ca04dc1d3039e093a04cc09f11c9025e0d38281099e124431640958b2601ca043c90f09c9021612d8c8c810717d422882ae80f717c404c407391ba00042204065945e00ac488406387c60fbc4e3405f8532246a02dc05b01de03d458b405b965e03ec57c40598a0a03f41d3405789a62d72027c48d0a821eac5b78be8809b32140f9402d84362bca013c55d1b45009610e8293167500762c6809a802f21145dd401395ea2bbc21b8ac8801f17c406f40018056020c4d180830002164c41e40018056))) (q (q (ReplayFast.packedGroup 6 0x86457240a186ce0db457140938726024c0e5406583420192049cbaf15ce0da45d540858a4603e40a9402381260214063817b010a024c1de8023021e053416f819f011a047c0e540858126008c0878035010a093c29482df011a067c4ab81fe8047024c05080a5004502860d881ee807b00fc2214023812600f40c481cb00460eec09340238142024c06a803f004502861278093018e02e40eb811d01460284053801305be0d94294859d018603d42bf837101ce087a05cc11d012600f40c48157039500f6049803d077a0d44020852703de035405380a3023a106408a403d8126029405c8093007a1914321824f039e03e416f403d8172147404980130046073c16f8365007a157c06f40b98026024c1c986d7020e0eec12080b9007a008a05cc4b9035100f6001803c816b09740ee40a5814a05ea049c1af0e6501960d181a501c900f601f81f2803702fc11480b90056019413880f08027134c26a84430036133c254864d007a02fc39580b5039602fc69483d3049a225c04985d10806067c2b58263002608ba049c24d0336024a05ac3f707da019201ec4430c9a135400d803d049a225c12e81dd016a067c11040b5849a0f4c0f0403d888614a426984d51a52006c26784a9007e22540f8803d01a2072c1e98125033e047a01ec3d300aa076c1e680628037006c05a8255003600f405a84d50176092412640bb8036094c32680b509aa093444b825d0812077201ec01b04a62ec200dc0bb01a603dc26a872b099e134c2568111020e19f40d4864d04820d440b4823f003600f4395810b049e072416f82ab03ba12fc16b878c81ef090407b40d389aa2c8412682550c9a092444b825d058e077205dc4d5017602fc3958267162902ee05d81f709a613542218d29112a03440e580f70222034c0abc5cf02ad02ee25e802b03ee08b426a80bb050204b4108833904c2072c6a388ee845b133c11642618b42106402f8261162502ee05d828083ef015413481f68503134c25f40bb8c9a134c26a82551a5202ea13ec4010395097604a8443052a0d9466c82de8457125c0e5415782ae2b3a107c20f00bd070e11581c2843f1194001841c8097012c0e5421997520dac5d7412f91e200ac10f4109825e00ac084411583ae03d420840e9872a072a031c06301d100b610c802c81db045407680be829f04a407f814e80ff01fc0e5425986b2072a128c48f039508f633c85db0c460ca42fe86c30d8a31e437387250b3e18842e1855107a632740e542298452096412883fb04b900a633c8525193200a433040fb85e608f2078c91300560972049c4e1012603c407d8b2c8127024c599424b922a00ac1254053856e08d200dc01b00a5012600d8048805f006c017423f803608fa0a7c01b029d08a600d8228826b006c09a4065803601920f5c01b03d5042600d810882ab006c0aa427b8036283213bc01b1405097600d8a3084b3006c5174251803621aa125c01b1471090e00d8a04847b006c45b42398036205a11ac01b136d089600d889e8447006c4e1403187da00c20ffc1ff0395088613b82c6843f006c4dc41f5885a000c60341c9839207d40e5421b8116072a108c4730dbd08261048219170908161c981ca83ff2d945b1836716bd07ee04781ca83bb0a840ee41f98bf62c1a0fbc7a716a9070e0e1805e83eb0cec25f41dd803627020a2c01b05b6268a059c01b016502fe00d80be8017006c320830f00560be412e85f10c9e12f427187150d920ca40a2800b0165073612c8cfe812f02ac04b41cb9a86006c4da41c580360712018c1330061017e00d805e82c7006c4c9415d82c6057414241c9803624340008064827b057409e818a838f006c12141bf803623aa0d8c1cf03a605320cec0f50c9d0666120814c81df18ac318860b01dd05be32584ba81bf135407a80df0bd6193a0a6c24f016d04e601581cc826f12fc26382bc824f03dc092c10b06d22b7c1238ae8823f03dc08583671766091c5cf410b975a091c5cc40f79762091c5ce40e9939e0f644e540e789d6044427740d7886204e40e9858301ad03462c88095007e0354051872b05be073c2c780030ad616840468419109e06b40e3835b01e902e61f981dc816706c44684013843e004c07b80ba813b162c0ff85f1024d01f62f485f901ad00e601c81c080f7039c479400b80f612741c585f10636002c037405390fe00044644045844604da021c0450c9d00ce2ed81e4806302f426484750b0e0cec0df40278922009c04b85e500ed00be45188c707b22312014c57d01d1003e1418076800f02ac0034005801e0412001c005005e000c21680b71a510016001842d1a5200cc05b846508ba0e5c001842d1a520664002808f0052095c5f0801b006100ce2168003077234a2018c1c504f500be00181990052157c11e4029885a2a741a880b8800b119422e840f1a69000e014814d00060a8c1458167030e2a740028aaf14ca0bcc04e8211082a1ada002c029029a000c1538167153a072c0e7843100ee14c40ac82a3051600bc5558aa3153e174c198851905e6084435c86b70cd200142bd82b1151e25a4554402f829a000c1518029054e059c54e8187039e10c403b809502b2006c021803100a600bc10d82190406293c52f8a91152a2a641c68327006500be2338469057e2a7400d84af094e01f41e2855b005e) (ReplayFast.packedGroup 6 0x21405880a480db02ac037800e805b000400580c30056133c07b8225007600b402a406981120092026c0550002030c018c3f3002900b6275806904a1002e01580011856088c07b822503ba00c4005804d18750086016827d004101366908250801707742ff81450002133c001802b044a121400580d500aa154406584ed180202bc09b806d0bb6017c02681590152081c06840cb832e000401580cd0192008611a8021025d00c601580011856088c26780f7044a121403080310016035402a82e1015e032c09740d5818e02b2057c02b0002121c25f845f05c2154427b812f046a02e45fe403180c200ac0008c2b0446000c07b8225090a05a407c845f090e094425f80d50062056401d8235029a015405782e104fe04ba07ccc3b000103de65e800080eb058403a818e8103210409081430102061207ac02f046903ce1f780f180760152000c001038d03ae17f82f9037d039e1dc81d081cb027400980a081c701b414e83f50aaa1c343708c75089e096a005c2510015032e06484ec816709641e7400b807e13b2004c2db01c6082c00480cb061e11fc17c82d3059e056c015805500a61ecc26083ef062e07345ed88fb01660184005815901ca0772004c47f00aa0b3c0ad800902f231d438687b3002900261878055001207341f78015805e014a004c06105f20b4c10582b1005602cc0ac81491a3a005400440e58e121c3435786e70572079c19640e3805601541fd8273039a0c3c474409b81421e2c04d40e180c203a206fc2590795037607581b481af03ac21140d581d60f5a069c0eb038902fe08c80be81a3046c05f4091812202fa045c08b017d033e10d80be8197032c05f40cd882602fa064c407017d031e20d80be818b044c05f40c3837602fa05dc0e1017d02e607180be816f031405f40a9819202fa03ac075017d029e0d980be8103020405f40a5836203f2007c003001d009e0018026803b31bc00e40a38006052a050c397039502761c781ca81370e440e540958706072a049c3850395024620281ca811f0dfc0e5408d86f2072a045c08d039502262af81ca810b0d0c0e5407d8ab6072a03cc381039501de2b081ca80e70e340e5406f86b6072a031c2770056240a02dc2430056241202bc21d04f501460548238809f000c095404d800601ba023c1cb0aee02fa022c4651a65010e2b681ca807f072c20b80be804f02ac013403d811202fa01dc003012900e60ee8039115e25040ba403983ba348c25f402f800602da016c40b039500960018076803734a40128c090036099429781cf000600b2012c01b0a5e302469481cf000600942a0802d8abe015a012c00302b234a4604848900be006c0de80470a5e213c0e78043036e12d404a8045042601546a7806317622f241018b8a8037006c6948c090912011c297884f039e004c001802500ae00e404a802f02b201540ee805f0aa62f2c0168bb2805f34a4604848903ea1504118802f0a8900e6604852f1a52073c00180570912009400d801304ca17ec11881ed0a8607ac04a8d1700a900d608b80be804b000c2f780730c5d008e08480548037004c0238d29181214bc427801b1b0217a4644848903160574012401b803605f46948c89008e14bc427804f181212240fa81cf0006008c1c18d9f0a8a015a011cd29039e14bc00d817d181207d40098003091207f402b401b9a5230242448d31002700ec009801b0a5e34a4604884f1912023c027401b80260e2401d8003006a14ac6798c130116023c1c2805f012a1cb400d802316f900d60098389000606340a5809507ba2c14222848d0116023c1c2818100be00e460081dd00360654011cbc9042e2f52009c3dd160a008c1bd803b0006052c4278013071202ac21f803501fe2d5c15d81c2806b17ec0264023960a00ec001814b109e0f740c680130156008c31985ef00fa00f40f58034807b12242168150806b2dec59d829f0131008e24485890121004e1c4803b0006073c29781f51a5230244aa848906f606340098023006a00e40f580ff02d22d5a01cc5ef027d00d600180950e5a006c5e4402f81e63602011c0bf030e073c0ac80511a36053c02d40138006059c0c38095031a30246948489007614bc4278955039e0e24046807904ca078c6c0828b0546050409f805500be03740ee85530026008c58c8b91174a2edc13782f30b02139a011c1dd05d204e4017401383ba2e6c5e28bbd05d204e407d400384be090401f8035004602fc009803d036216440a683bb077a0edc0cf803905be000c06680a3013a05bc0ee805504d61022001c19f00062a740e58247096612c45518aa506ce091201fc443004600fc12b825e807f093416f803f0382073c01181df0e560eec1de858b01be049c28381cb010a0e4a01ec72b0047097c01e81890396008c08681110482049a01ec093007a156c2af855905be06640d3403d8126147401e81b10136037c1b2409b833200f6049851d0142026c01e40a18006035a01ec03d0141026e049851d013603d2050c01303e5024e011825f022204340498189077a010429381ad06920d6c0f7801301ea07ca049c02304be04340888093048e0e4c0e580a1014a029c1b482411735029e1208b96814b043412380ce8143043412381110726072c050836706da090456c40a1821a0444120893e81270e4c0e580930142)) (q (ReplayFast.packedGroup 6 0xe8c01a85d500d100d600f80150172037c25480470026082c0b98145008a189a00dc01f0172037c1058013030e0e94065821500bd004e00f80350036004c02f80950085007600f820b015202dc00e8165026a04840208122807f007c046803f1761011607981c680870b4400a403f864e2f2201dc0bb1a0500ce0678d308063033400a402f802a03cc5b140298ca200ec27c401d817200a425b80c91ae60072014c0c9017209d400e402780e22d8a00ccc4103b9005e33c80ad0372176c1e9859f015d004631d80c0800f007c002c0a1000e00640c88007002e07ec008820b0032133c24980050bb607940c0804f125100160038019000a07746448015016212fa00bc01700ca017a00bc01900be001c0028bc10132003416c80ab099e124c00b802700d62bb2013c027010201dc03e819c804f009c074401781563104249817f012e2af419085e50049001e0158019002e1244003854b015600a463186290c8a028c0944029802e006405580070a9612442f28da30049009e22d806f0bca00fa00bc019000e152c0ee8089004e005404e82e7090a005c1288031028a199401d80bd0d7e00a41a9845701aa1cfc00680e08053092c37780231845009e128827d00e9001e0a2801904160274013802f00be001c0ee8d4900560b9c242801700760ca436186e7052218840968032802f133c068830d002e00a2003c00700a204146a4402f80ca00640028d48804f0064017802700be011416c8042808b009c02f83110c76027419486bf0d86314c63a865508b21134033802a804f00bc01380188087001404c402f813a0774332802a803302745d3804300be00642a5804d01a60b940ee82cd12b2183401b4019809a034c021805f05ca077424c82d9013205ac166801902be071c045809d008a01840c0802f0096020c5608183175e016403c404b811611ac306860900ae018c06687150e1e1a0c3928101010a03642cf8093079e016a017c0610932022c036802f001a023c0398193010e1c5438786830e4a040404280d90b3e32440774045809a034c021805f05ca077424c82d9013205ac166801902be071c045809d031604f40a18147010e1c3c39280850b3e0174036802f00960964098804500ee3244029847080bb017c572806b013611ac232805c8087010c0e3808b013a2ec2021c02f00da0964026800d01a608ac0fd80e90a9602740e3808b02be010c0ee80a588fa031a050c8a90131013604e8b54809700bc02540438932010c0fd8d3700960284102846b08ca0294026404b80da003412c804a80eb096406a405980b203c2029c05301e100be017807501e101c6078802f00e101b6078802f00d90046017801081af038c0784009801203c2011c02301e1035601780e4813700bc04d4013805e004a031c02f00c5034611e80f0819b08ec07840cb805e09e2063c20d01e1021e017808681830b04078404f809e03c205ec17101e102d66cd80f081670a7407840b1898a03c2057c72301e101a603480f0814b00bc319409f8aa603c204ec27301e1025613780f0812716a4078408d87d603c2045c3fb01e102262a880f0810b171407840818bca01f40124031806203c203fc47d00c2033c01e81d907d2017c38682e50aae1b8438f829a808312dc020407b81d6026202ec05d0411019603281dc80b316f402c40538b7a014a03ac5bd01b901c62de82f680db16f406b40098b7a0022011c5bd0045013e2de804e80d316f4081406584da333202cc53d0181015603a808080a704a429d857080830d7c05d83ca8037022c01a400d801a010404a80930036083a020c00d0126006c04a8232801b014c006801b00820522006cd1d001a014e29380e6803700bc00d404d8c5e0234238404986e6112c1bb403f81560092000c00100f500660008018807700040aa4039800201c201bc00111cd00b600087928057000443d4021800223ea00bc1d503a6051400b82f105de2e3a00bc1d503a6005c0a2401f800206fa005c5550aae02d402a40018092000400580c31882002c000801f007e077424080c700aa154406480cd07a600ac11a812f09920e741aa836f06720cec0fc84be803f002c00080c30159007606184ed095202e41e5846d046d002e017802b046a007c000800b025a0082005c00b01e203dc1f9801f0002007419c81f9003e12fa00ec4bf017a000468987310d1602ac00e80010056089401c8162803f00bc029800b000200ac00f816302b600b418382d7000a0772016c1970289007e07b83248023007c00881e9013d002e000873901ee00ac112800b000204b4099802196c212fa005c145032e00ac0008c2b044618ec07b822503ba002c061802d09d200ec02a80210bfe000401581770aa2036c01b812f0d3216146558234805b00ec000800b018605140cb802b1856088c0ee80f700aa0134128802c809b17fc015822502ee154401b869900b100de3708c7502d900b601680010016030c0a28197005630ac111863b03ba01b401b804d0b3e34443a3869700b332ac07a404d80020a0c00180ab02d209fc05983c906c203943d7805900d208041034037800230ac005804d00aa00b40618145032e077401582230c760a0c00180f7044a02ac0b4812f004616e468a8b41178e2afc3a3803705d211c434b805f0c2e32ac0ac806900fe08d404e8065029a) (ReplayFast.packedGroup 4 0x18001000e005402380c3003200d404480170042000c0038001002a030c00c8035008e051400980108007133c000c009002a00740e3801b028a001c00081dd006a011402880eb0132000c02f802f013e0292001cb5b1792031401240018016005400381c702d230f40118005003e0034026895300be00040018159044e003a011c145038e00c43848c53003a008c0148020804b000c14181ab03da009200ecc2b001300540e38009006d0056015800b997a051401981c702be001c0538027000a02e40058d57001a19f40b284b7002a254c016805500f5005600180b30e1e1c9438686e708f600fc00e800703ba0054044804b01da02a401c859f016900e6003803b07a200e422f8d50804f007400380a7004d002e059870d0dc200740208043025a00f402f800b180a012201ec043025a001c01e81848067001c11580a70065007e0488004802b005403f801e809b035c00f40098012007a025c13b003d01165b8801e8087351c00a40418676005201fc4c1002900d6173801e805f025400f401d811a005200dc0f30029004e188801e800b007c0028012800300540e384bf0002351a009c015007e02e400980bf005e0072009c01f0172037c1d280130196006c1058187096a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17244 : (runProg 6 (evenMask 217) (s17244,get4 s17244 0) p17244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h79 h87 h88 h92 h93 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s17244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4552 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z5663,Z993,Z993⟩,Z2080,(R u43 Z3007 43)⟩,⟨⟨Z178,(R Z4918 u78 78),Z178,Z178⟩,⟨Z1283,(R Z6266 u16 16),Z1283,Z1283⟩,(R u43 Z2250 43),Z3395⟩,⟨⟨(R Z378 u16 16),(R Z5128 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u30 Z1527 30),(R (R Z6916 u64 64) u128 128),(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u113 Z2509 113),Z3733⟩,⟨⟨Z602,Z5505,Z602,Z602⟩,⟨Z1873,(R (R Z7488 u64 64) u128 128),Z1873,Z1873⟩,(R u118 (R u113 Z2713 113) 118),Z4120⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5742 u93 93),Z1018,Z1018⟩,Z2098,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4974 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1325 30),(R (R Z6454 u88 88) u92 92),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u45 Z2310 45),Z3500⟩,⟨⟨(R u1 Z423 1),Z5353,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1625,(R (R Z7026 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2551 113),Z3826⟩,⟨⟨(R u79 Z751 79),(R (R Z5531 u23 23) u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u109 Z1918 109),(R (R Z7631 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2789,(R Z4270 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4799 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1093 u93 93),Z5783,(R Z1093 u93 93),(R Z1093 u93 93)⟩,Z2202,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z270,(R Z5009 u93 93),Z270,Z270⟩,⟨(R Z1411 u92 92),(R (R Z6670 u64 64) u128 128),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨Z495,(R (R Z5424 u23 23) u87 87),Z495,Z495⟩,⟨Z1768,(R (R Z7291 u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2613 113),Z3875⟩,⟨⟨Z822,(R (R Z5548 u23 23) u87 87),Z822,Z822⟩,⟨Z2017,(R (R Z7732 u64 64) u128 128),Z2017,Z2017⟩,(R (R Z2861 u54 54) u64 64),(R (R Z4374 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,Z4839,Z141,Z141⟩,⟨Z1212,(R Z6054 u88 88),Z1212,Z1212⟩,(R u107 Z2229 107),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z333,(R Z5096 u78 78),Z333,Z333⟩,⟨Z1429,(R (R Z6819 u88 88) u92 92),Z1429,Z1429⟩,(R Z2457 u16 16),Z3654⟩,⟨⟨(R u107 Z547 107),Z5453,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1833,(R Z7383 u16 16),Z1833,Z1833⟩,Z2668,Z4016⟩,⟨⟨Z932,Z5595,Z932,Z932⟩,Z2056,Z2962,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5667,Z997,Z997⟩,Z2085,(R u107 Z3031 107)⟩,⟨⟨Z184,Z4946,Z184,Z184⟩,⟨(R Z1306 u93 93),(R Z6310 u92 92),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u107 Z2270 107),Z3432⟩,⟨⟨Z384,(R Z5137 u78 78),Z384,Z384⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6934 u88 88),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,(R u113 Z2513 113),Z3758⟩,⟨⟨(R Z614 u92 92),(R (R Z5511 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1879,(R Z7526 u92 92),Z1879,Z1879⟩,(R u126 (R u118 Z2762 118) 126),(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4692,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5755,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u45 (R u43 Z2103 43) 45),(R Z3099 u128 128)⟩,⟨⟨(R u65 Z231 65),Z4979,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6482 u88 88),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u109 Z2315 109),Z3545⟩,⟨⟨(R u65 Z440 65),Z5373,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u118 (R u113 Z2555 113) 118),Z3842⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R (R Z5535 u23 23) u87 87) u93 93),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1943,(R Z7667 u88 88),Z1943,Z1943⟩,Z2795,Z4324⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4808,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1098,Z5954,Z1098,Z1098⟩,Z2206,(R u109 Z3145 109)⟩,⟨⟨Z285,Z5016,Z285,Z285⟩,⟨Z1416,(R (R Z6763 u64 64) u128 128),Z1416,Z1416⟩,(R u45 Z2338 45),Z3619⟩,⟨⟨Z505,(R (R Z5428 u23 23) u87 87),Z505,Z505⟩,⟨Z1778,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1778,Z1778⟩,Z2626,Z3883⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5560 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2043 u111 111),(R (R (R Z7758 u64 64) u92 92) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u118 Z2867 118),(R (R Z4382 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,Z4859,Z159,Z159⟩,⟨Z1216,Z6094,Z1216,Z1216⟩,(R u107 Z2234 107),Z3322⟩,⟨⟨(R Z349 u87 87),(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1433,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1433,Z1433⟩,Z2479,Z3671⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z5473,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1850,(R Z7401 u92 92),Z1850,Z1850⟩,Z2672,(R Z4052 u78 78)⟩,⟨⟨(R Z959 u23 23),Z5609,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2060,(R u126 Z2978 126),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z5711 u93 93),Z1001,Z1001⟩,Z2089,(R u107 Z3041 107)⟩,⟨⟨Z188,(R Z4955 u93 93),Z188,Z188⟩,⟨(R u30 Z1312 30),Z6358,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2274 107),Z3437⟩,⟨⟨Z394,(R Z5167 u78 78),Z394,Z394⟩,⟨Z1576,(R (R Z6972 u88 88) u92 92),Z1576,Z1576⟩,(R u113 Z2518 113),Z3762⟩,⟨⟨Z618,(R (R (R Z5521 u23 23) u87 87) u93 93),Z618,Z618⟩,⟨Z1885,(R Z7592 u92 92),Z1885,Z1885⟩,(R u126 (R u118 Z2774 118) 126),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4740 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5764,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u109 (R u107 Z2140 107) 109),(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u65 Z239 65),(R Z4991 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,Z6522,Z1360,Z1360⟩,(R u109 Z2323 109),Z3575⟩,⟨⟨Z471,Z5379,Z471,Z471⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2575,Z3859⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R (R (R Z5539 u23 23) u87 87) u93 93),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1965,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1965,Z1965⟩,Z2830,Z4340⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4814 u23 23) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,(R Z5982 u88 88),Z1107,Z1107⟩,(R u43 Z2216 43),Z3211⟩,⟨⟨Z296,(R (R (R Z5074 u23 23) u78 78) u87 87),Z296,Z296⟩,⟨Z1420,(R (R Z6792 u64 64) u128 128),Z1420,Z1420⟩,(R u109 Z2360 109),Z3635⟩,⟨⟨(R Z510 u78 78),Z5440,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1782,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1782,Z1782⟩,Z2645,(R Z3980 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5572 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2048 u111 111),Z7818,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R (R Z2891 u88 88) u128 128),(R (R Z4401 u23 23) u87 87)⟩⟩,⟨⟨⟨Z166,Z4864,Z166,Z166⟩,⟨Z1220,(R Z6170 u16 16),Z1220,Z1220⟩,(R (R u107 Z2241 107) u111 111),Z3335⟩,⟨⟨Z357,(R (R (R Z5108 u23 23) u78 78) u87 87),Z357,Z357⟩,⟨(R u30 Z1468 30),(R (R Z6873 u64 64) u128 128),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R (R Z2485 u111 111) u128 128),Z3683⟩,⟨⟨(R Z586 u16 16),Z5484,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1859,(R (R Z7424 u88 88) u92 92),Z1859,Z1859⟩,Z2676,(R Z4077 u93 93)⟩,⟨⟨(R Z983 u87 87),Z5614,(R Z983 u87 87),(R Z983 u87 87)⟩,Z2064,(R u126 Z2985 126),Z4473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,(R Z5728 u93 93),Z1006,Z1006⟩,Z2094,Z3052⟩,⟨⟨Z193,(R (R Z4966 u23 23) u87 87),Z193,Z193⟩,⟨(R u30 Z1319 30),Z6382,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2278 107),Z3454⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5329 u23 23) u87 87) u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1605,(R Z6996 u92 92),Z1605,Z1605⟩,(R u49 Z2530 49),Z3769⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z5526 u23 23) u87 87),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1889,(R (R Z7617 u64 64) u128 128),Z1889,Z1889⟩,(R u126 (R u118 Z2778 118) 126),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4760 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1065 u23 23),Z5773,(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2176,(R u45 Z3119 45)⟩,⟨⟨Z258,(R Z5004 u93 93),Z258,Z258⟩,⟨Z1397,(R Z6558 u92 92),Z1397,Z1397⟩,(R u109 Z2327 109),Z3601⟩,⟨⟨Z478,(R (R (R Z5420 u23 23) u87 87) u93 93),Z478,Z478⟩,⟨Z1731,(R (R Z7247 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2602 113),Z3863⟩,⟨⟨(R u79 Z811 79),(R (R Z5544 u23 23) u87 87),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u118 Z1981 118),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R Z2837 u87 87),Z4357⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4821 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1128 118),(R (R Z6026 u64 64) u128 128),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u43 Z2224 43),(R Z3236 u64 64)⟩,⟨⟨Z300,(R Z5084 u78 78),Z300,Z300⟩,⟨Z1424,Z6811,Z1424,Z1424⟩,(R u45 (R u43 Z2393 43) 45),Z3645⟩,⟨⟨(R u43 Z521 43),Z5446,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1815 107),(R (R Z7357 u16 16) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2660,(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z907,(R (R Z5583 u23 23) u87 87),Z907,Z907⟩,Z2052,Z2942,(R (R Z4408 u23 23) u87 87)⟩⟩,⟨⟨⟨Z174,(R Z4906 u78 78),Z174,Z174⟩,⟨Z1255,(R Z6194 u92 92),Z1255,Z1255⟩,(R u43 Z2246 43),Z3352⟩,⟨⟨Z366,(R (R (R Z5112 u23 23) u78 78) u87 87),Z366,Z366⟩,⟨(R u30 Z1520 30),(R Z6891 u92 92),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u49 Z2503 49),Z3712⟩,⟨⟨(R Z590 u16 16),Z5499,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1866,(R Z7448 u92 92),Z1866,Z1866⟩,(R u49 Z2693 49),Z4084⟩,⟨⟨(R Z988 u87 87),(R Z5655 u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2068,(R u126 Z2989 126),(R Z4534 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4553,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z994,Z5664,Z994,Z994⟩,Z2081,(R u43 Z3009 43)⟩,⟨⟨Z179,Z4940,Z179,Z179⟩,⟨Z1284,(R Z6270 u16 16),Z1284,Z1284⟩,(R u43 Z2251 43),Z3399⟩,⟨⟨(R Z379 u16 16),(R Z5130 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1531 30),(R (R Z6920 u16 16) u88 88),(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u113 Z2510 113),Z3735⟩,⟨⟨Z609,Z5507,Z609,Z609⟩,⟨Z1875,(R (R Z7502 u88 88) u92 92),Z1875,Z1875⟩,(R u118 (R u113 Z2714 113) 118),(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z5743 u93 93),Z1019,Z1019⟩,Z2099,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z225 65),(R (R Z4975 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R Z6466 u88 88),Z1341,Z1341⟩,(R u45 Z2311 45),Z3517⟩,⟨⟨Z429,Z5360,Z429,Z429⟩,⟨(R u30 Z1626 30),(R (R Z7030 u64 64) u128 128),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u113 Z2552 113),Z3828⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u109 Z1930 109),(R (R Z7646 u88 88) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2790,Z4276⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1094 u87 87) u93 93),Z5785,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,Z2203,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z272,(R Z5011 u93 93),Z272,Z272⟩,⟨Z1412,(R Z6715 u16 16),Z1412,Z1412⟩,(R u45 Z2333 45),Z3616⟩,⟨⟨Z499,(R (R Z5425 u23 23) u87 87),Z499,Z499⟩,⟨Z1769,(R Z7293 u16 16),Z1769,Z1769⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨Z823,(R (R Z5550 u23 23) u87 87),Z823,Z823⟩,⟨Z2021,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2021,Z2021⟩,(R (R Z2864 u54 54) u64 64),(R (R Z4376 u23 23) u87 87)⟩⟩,⟨⟨⟨Z146,(R Z4851 u93 93),Z146,Z146⟩,⟨Z1213,Z6058,Z1213,Z1213⟩,(R u107 Z2230 107),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u79 Z335 79),(R Z5099 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1430,(R Z6822 u88 88),Z1430,Z1430⟩,(R (R Z2458 u16 16) u64 64),Z3656⟩,⟨⟨(R u107 Z548 107),(R Z5459 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1837,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1837,Z1837⟩,Z2669,Z4020⟩,⟨⟨Z933,(R Z5600 u93 93),Z933,Z933⟩,Z2057,(R Z2968 u62 62),Z4432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4570,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z5669,Z998,Z998⟩,Z2086,(R u107 Z3033 107)⟩,⟨⟨Z185,Z4949,Z185,Z185⟩,⟨Z1307,Z6330,Z1307,Z1307⟩,(R u107 Z2271 107),Z3433⟩,⟨⟨Z386,(R (R Z5138 u78 78) u93 93),Z386,Z386⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z6945 u64 64) u128 128),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,(R u113 Z2514 113),Z3759⟩,⟨⟨(R Z615 u92 92),(R (R Z5515 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1880,(R (R Z7556 u64 64) u128 128),Z1880,Z1880⟩,(R u126 (R u118 Z2768 118) 126),(R Z4142 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5757,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u45 (R u43 Z2115 43) 45),(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u65 Z232 65),(R Z4980 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z6486 u88 88),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨Z455,Z5374,Z455,Z455⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R Z7108 u88 88) u92 92),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,(R u113 Z2556 113),Z3847⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R (R (R Z5536 u23 23) u87 87) u93 93),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨Z1950,(R Z7668 u88 88),Z1950,Z1950⟩,Z2815,(R Z4325 u93 93)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4809,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1100 30),(R Z5966 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u43 Z2212 43),(R u126 (R u118 Z3189 118) 126)⟩,⟨⟨Z289,Z5018,Z289,Z289⟩,⟨Z1417,(R (R Z6767 u16 16) u88 88),Z1417,Z1417⟩,(R u109 Z2356 109),Z3620⟩,⟨⟨(R Z506 u78 78),(R (R Z5430 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1779,(R (R Z7310 u16 16) u92 92),Z1779,Z1779⟩,Z2628,Z3884⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5561 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2044 u111 111),(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u118 Z2869 118),(R (R Z4384 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,Z4860,Z160,Z160⟩,⟨Z1217,(R (R Z6098 u64 64) u128 128),Z1217,Z1217⟩,(R u107 Z2238 107),Z3323⟩,⟨⟨Z353,(R (R (R Z5105 u23 23) u78 78) u87 87),Z353,Z353⟩,⟨Z1434,(R Z6843 u92 92),Z1434,Z1434⟩,(R (R Z2482 u111 111) u128 128),Z3672⟩,⟨⟨Z565,Z5476,Z565,Z565⟩,⟨Z1853,Z7406,Z1853,Z1853⟩,Z2673,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z970,Z5610,Z970,Z970⟩,Z2061,(R u126 Z2979 126),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5720 u93 93),Z1002,Z1002⟩,Z2090,(R u107 Z3042 107)⟩,⟨⟨Z189,Z4960,Z189,Z189⟩,⟨(R u30 Z1313 30),(R Z6362 u92 92),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2275 107),Z3439⟩,⟨⟨Z397,(R Z5168 u78 78),Z397,Z397⟩,⟨Z1579,(R Z6976 u88 88),Z1579,Z1579⟩,(R u113 Z2519 113),Z3763⟩,⟨⟨(R u45 Z625 45),(R (R Z5522 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1886,(R (R Z7611 u64 64) u128 128),Z1886,Z1886⟩,(R u126 (R u118 Z2775 118) 126),(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5765,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u109 (R u107 Z2141 107) 109),(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z244,Z4992,Z244,Z244⟩,⟨Z1362,(R (R Z6530 u64 64) u128 128),Z1362,Z1362⟩,(R u109 Z2324 109),Z3582⟩,⟨⟨Z472,Z5381,Z472,Z472⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7162 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2579 49),Z3860⟩,⟨⟨(R u79 Z808 79),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R Z1967 u54 54),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2834,Z4341⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4815 u23 23) u87 87) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u30 Z1109 30),Z5986,(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u43 Z2217 43),(R Z3232 u64 64)⟩,⟨⟨(R Z297 u78 78),(R Z5076 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1421,(R Z6794 u88 88),Z1421,Z1421⟩,(R u126 (R u109 Z2361 109) 126),Z3637⟩,⟨⟨(R Z511 u78 78),Z5442,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1784,(R (R Z7335 u16 16) u88 88),Z1784,Z1784⟩,Z2646,Z3989⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5577 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2049,Z7835,Z2049,Z2049⟩,(R u49 Z2902 49),(R (R Z4402 u23 23) u87 87)⟩⟩,⟨⟨⟨Z167,Z4867,Z167,Z167⟩,⟨Z1221,Z6174,Z1221,Z1221⟩,(R u43 Z2243 43),Z3337⟩,⟨⟨Z359,(R (R (R Z5109 u23 23) u78 78) u87 87),Z359,Z359⟩,⟨(R u30 Z1471 30),(R (R Z6877 u64 64) u128 128),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R (R Z2486 u111 111) u128 128),Z3684⟩,⟨⟨(R Z587 u16 16),Z5485,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1860,(R Z7429 u88 88),Z1860,Z1860⟩,Z2677,(R Z4078 u93 93)⟩,⟨⟨(R Z984 u87 87),Z5616,(R Z984 u87 87),(R Z984 u87 87)⟩,Z2065,Z2986,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,(R Z5731 u93 93),Z1007,Z1007⟩,Z2095,Z3056⟩,⟨⟨(R u1 Z195 1),(R (R Z4967 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1320 30),(R (R Z6398 u64 64) u128 128),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u45 Z2300 45),Z3489⟩,⟨⟨(R Z404 u88 88),(R (R Z5330 u23 23) u87 87),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u79 Z1608 79),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u79 Z1608 79),(R u79 Z1608 79)⟩,(R u49 Z2532 49),Z3771⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R (R Z5527 u23 23) u87 87),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1890,Z7618,Z1890,Z1890⟩,(R u126 (R u118 Z2780 118) 126),(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z5775,Z1067,Z1067⟩,Z2177,(R u45 Z3121 45)⟩,⟨⟨Z261,(R Z5006 u93 93),Z261,Z261⟩,⟨Z1400,(R Z6562 u92 92),Z1400,Z1400⟩,(R (R u109 Z2328 109) u111 111),Z3602⟩,⟨⟨Z480,(R (R Z5421 u23 23) u87 87),Z480,Z480⟩,⟨Z1742,(R (R (R Z7256 u64 64) u92 92) u128 128),Z1742,Z1742⟩,(R u113 Z2603 113),Z3864⟩,⟨⟨(R u79 Z812 79),(R (R Z5545 u23 23) u87 87),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u118 Z1985 118),(R (R Z7711 u64 64) u128 128),(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R Z2838 u87 87),Z4365⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4825 u23 23) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1131 118),Z6034,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u43 Z2225 43),Z3237⟩,⟨⟨(R u79 Z328 79),(R Z5085 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1425,Z6812,Z1425,Z1425⟩,(R u45 (R u43 Z2394 43) 45),Z3651⟩,⟨⟨(R u43 Z522 43),Z5449,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2662,Z4000⟩,⟨⟨Z920,(R (R Z5585 u23 23) u87 87),Z920,Z920⟩,Z2053,Z2946,(R (R Z4412 u23 23) u87 87)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4907 u23 23) u78 78) u87 87),Z175,Z175⟩,⟨Z1275,(R (R Z6230 u64 64) u128 128),Z1275,Z1275⟩,(R u43 Z2247 43),Z3373⟩,⟨⟨Z369,(R (R (R Z5114 u23 23) u78 78) u87 87),Z369,Z369⟩,⟨(R u30 Z1521 30),(R (R Z6900 u64 64) u128 128),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R u49 Z2505 49),Z3715⟩,⟨⟨(R Z591 u16 16),Z5500,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1867,(R (R (R Z7452 u64 64) u92 92) u128 128),Z1867,Z1867⟩,(R u49 Z2694 49),Z4088⟩,⟨⟨Z989,(R Z5657 u93 93),Z989,Z989⟩,Z2069,(R u126 Z2991 126),(R Z4537 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4556,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z995,Z5665,Z995,Z995⟩,Z2082,(R u43 Z3018 43)⟩,⟨⟨Z181,(R Z4941 u93 93),Z181,Z181⟩,⟨Z1304,(R Z6274 u16 16),Z1304,Z1304⟩,(R u43 Z2252 43),Z3403⟩,⟨⟨Z380,(R Z5131 u78 78),Z380,Z380⟩,⟨(R u30 Z1533 30),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u113 Z2511 113),Z3737⟩,⟨⟨(R Z612 u92 92),(R (R Z5509 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1876,(R Z7506 u88 88),Z1876,Z1876⟩,(R u113 Z2720 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5749 u93 93),Z1025,Z1025⟩,Z2100,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4976 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R Z6470 u88 88),Z1342,Z1342⟩,(R u45 Z2312 45),Z3519⟩,⟨⟨(R u65 Z434 65),(R Z5363 u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1627 30),(R (R Z7035 u64 64) u128 128),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u118 (R u113 Z2553 113) 118),Z3829⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u109 Z1931 109),(R (R Z7647 u88 88) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2792,Z4320⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4802 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5787,Z1095,Z1095⟩,Z2204,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z276,Z5013,Z276,Z276⟩,⟨Z1414,(R (R Z6730 u64 64) u128 128),Z1414,Z1414⟩,(R u45 Z2334 45),Z3617⟩,⟨⟨Z500,(R (R Z5426 u23 23) u87 87),Z500,Z500⟩,⟨Z1771,(R (R Z7297 u16 16) u92 92),Z1771,Z1771⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨(R Z829 u78 78),(R (R Z5554 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z2035,(R Z7754 u92 92),Z2035,Z2035⟩,(R Z2865 u64 64),(R (R (R Z4378 u23 23) u87 87) u93 93)⟩⟩,⟨⟨⟨Z152,(R Z4854 u93 93),Z152,Z152⟩,⟨Z1214,(R Z6062 u92 92),Z1214,Z1214⟩,(R u107 Z2232 107),(R Z3263 u111 111)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1431,(R Z6823 u88 88),Z1431,Z1431⟩,(R (R Z2459 u16 16) u64 64),Z3665⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z5461 u93 93),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1841,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1841,Z1841⟩,Z2670,Z4048⟩,⟨⟨Z934,(R Z5604 u93 93),Z934,Z934⟩,Z2058,(R u126 Z2973 126),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z5671,Z999,Z999⟩,Z2087,(R u107 Z3035 107)⟩,⟨⟨Z186,(R (R Z4952 u23 23) u87 87),Z186,Z186⟩,⟨(R u30 Z1308 30),(R (R Z6346 u64 64) u128 128),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2272 107),Z3434⟩,⟨⟨Z390,(R Z5149 u78 78),Z390,Z390⟩,⟨Z1572,(R Z6959 u88 88),Z1572,Z1572⟩,(R u113 Z2515 113),Z3760⟩,⟨⟨(R Z616 u92 92),(R (R Z5516 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1882,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1882,Z1882⟩,(R u126 (R u118 Z2769 118) 126),(R Z4144 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1038 u88 88),Z5760,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u65 Z233 65),Z4981,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z6490 u64 64) u88 88) u128 128),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z7117 u64 64) u88 88) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R (R (R Z5537 u23 23) u87 87) u93 93),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨Z1956,(R (R (R Z7672 u64 64) u88 88) u128 128),Z1956,Z1956⟩,Z2818,Z4333⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4810,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u30 Z1103 30),Z5970,(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u43 Z2213 43),(R u126 (R u118 Z3201 118) 126)⟩,⟨⟨(R Z294 u78 78),Z5020,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1418,(R Z6772 u16 16),Z1418,Z1418⟩,(R u109 Z2357 109),Z3632⟩,⟨⟨(R Z507 u78 78),(R Z5432 u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1780,(R Z7315 u16 16),Z1780,Z1780⟩,Z2633,Z3885⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5565 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2046 u111 111),(R (R (R Z7767 u64 64) u92 92) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2872,(R (R Z4388 u23 23) u87 87)⟩⟩,⟨⟨⟨Z161,Z4861,Z161,Z161⟩,⟨Z1218,Z6102,Z1218,Z1218⟩,(R u107 Z2239 107),Z3325⟩,⟨⟨Z354,(R (R (R Z5106 u23 23) u78 78) u87 87),Z354,Z354⟩,⟨Z1435,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1435,Z1435⟩,(R Z2483 u111 111),Z3675⟩,⟨⟨Z573,Z5480,Z573,Z573⟩,⟨Z1856,(R Z7411 u88 88),Z1856,Z1856⟩,Z2674,Z4072⟩,⟨⟨Z971,Z5611,Z971,Z971⟩,Z2062,(R u126 Z2983 126),(R Z4470 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4580,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z5724 u93 93),Z1003,Z1003⟩,Z2092,(R u107 Z3044 107)⟩,⟨⟨Z190,Z4961,Z190,Z190⟩,⟨(R u30 Z1314 30),Z6374,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2276 107),Z3451⟩,⟨⟨(R Z400 u88 88),(R Z5177 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1585,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1585,Z1585⟩,(R u113 Z2521 113),Z3764⟩,⟨⟨(R u45 Z627 45),(R (R Z5524 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1887,Z7612,Z1887,Z1887⟩,(R u118 Z2776 118),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,Z5767,Z1042,Z1042⟩,Z2155,Z3105⟩,⟨⟨Z247,Z4999,Z247,Z247⟩,⟨Z1383,(R Z6542 u92 92),Z1383,Z1383⟩,(R u109 Z2325 109),Z3585⟩,⟨⟨Z475,Z5384,Z475,Z475⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7181 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49),Z3861⟩,⟨⟨(R u79 Z809 79),(R (R Z5542 u23 23) u87 87),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1976,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1976,Z1976⟩,(R Z2835 u87 87),Z4350⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4816 u23 23) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1112 30),(R Z5990 u92 92),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u43 Z2222 43),(R Z3234 u64 64)⟩,⟨⟨(R Z298 u78 78),(R (R Z5077 u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1422,(R Z6796 u92 92),Z1422,Z1422⟩,(R u126 (R u109 Z2363 109) 126),Z3639⟩,⟨⟨Z512,(R Z5443 u93 93),Z512,Z512⟩,⟨(R u43 Z1789 43),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2647,(R (R Z3993 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5578 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2050,(R (R Z7836 u64 64) u128 128),Z2050,Z2050⟩,(R u113 Z2928 113),(R (R Z4403 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,Z4870,Z172,Z172⟩,⟨(R Z1222 u23 23),Z6178,(R Z1222 u23 23),(R Z1222 u23 23)⟩,(R u43 Z2244 43),Z3339⟩,⟨⟨Z363,(R (R (R Z5110 u23 23) u78 78) u87 87),Z363,Z363⟩,⟨(R u30 Z1472 30),(R (R Z6883 u64 64) u128 128),(R u30 Z1472 30),(R u30 Z1472 30)⟩,(R u49 Z2499 49),Z3708⟩,⟨⟨(R Z588 u16 16),Z5494,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1862,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1862,Z1862⟩,Z2679,(R Z4079 u93 93)⟩,⟨⟨(R Z985 u87 87),(R Z5653 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2066,Z2987,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,(R Z5738 u93 93),Z1008,Z1008⟩,Z2096,Z3067⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4968 u23 23) u87 87) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1323,(R (R Z6446 u64 64) u128 128),Z1323,Z1323⟩,(R u45 Z2307 45),Z3495⟩,⟨⟨(R Z405 u88 88),(R (R Z5335 u23 23) u87 87),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u79 Z1617 79),(R (R Z7021 u64 64) u128 128),(R u79 Z1617 79),(R u79 Z1617 79)⟩,(R u118 (R u113 Z2549 113) 118),Z3773⟩,⟨⟨(R u30 Z688 30),(R (R Z5528 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u45 Z1892 45),(R (R Z7622 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u118 Z2783 118),(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1090 u87 87) u93 93),Z5778,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,Z2178,(R u45 Z3124 45)⟩,⟨⟨Z262,(R Z5007 u93 93),Z262,Z262⟩,⟨(R Z1409 u92 92),(R (R (R Z6566 u64 64) u92 92) u128 128),(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2329,Z3613⟩,⟨⟨Z488,(R (R Z5422 u23 23) u87 87),Z488,Z488⟩,⟨Z1745,Z7278,Z1745,Z1745⟩,(R u113 Z2604 113),Z3866⟩,⟨⟨(R u79 Z813 79),(R (R Z5546 u23 23) u87 87),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R u118 Z1988 118),Z7718,(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z2840,Z4368⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4827 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 Z1140 118),(R Z6038 u16 16),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u107 Z2226 107),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z330,(R (R (R Z5088 u23 23) u78 78) u87 87),Z330,Z330⟩,⟨Z1426,Z6813,Z1426,Z1426⟩,Z2435,Z3652⟩,⟨⟨(R u107 Z542 107),Z5450,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1827 107),(R Z7377 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2663,Z4009⟩,⟨⟨Z921,(R Z5587 u93 93),Z921,Z921⟩,Z2054,Z2949,(R (R Z4420 u23 23) u87 87)⟩⟩,⟨⟨⟨Z176,(R (R Z4910 u78 78) u93 93),Z176,Z176⟩,⟨Z1276,(R Z6234 u16 16),Z1276,Z1276⟩,(R u43 Z2248 43),Z3375⟩,⟨⟨(R Z375 u16 16),(R Z5117 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1522 30),(R Z6901 u16 16),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u113 Z2506 113),Z3716⟩,⟨⟨Z592,Z5502,Z592,Z592⟩,⟨Z1869,(R (R Z7478 u64 64) u128 128),Z1869,Z1869⟩,(R u118 (R u113 Z2708 113) 118),Z4092⟩,⟨⟨Z990,(R Z5658 u93 93),Z990,Z990⟩,Z2076,Z2999,(R Z4539 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4560,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z996,Z5666,Z996,Z996⟩,Z2084,(R u107 Z3028 107)⟩,⟨⟨Z182,Z4942,Z182,Z182⟩,⟨(R Z1305 u93 93),(R Z6302 u88 88),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u107 Z2269 107),Z3412⟩,⟨⟨Z383,(R Z5135 u78 78),Z383,Z383⟩,⟨(R u30 Z1540 30),Z6933,(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨Z613,(R (R (R Z5510 u23 23) u87 87) u93 93),Z613,Z613⟩,⟨Z1877,(R Z7507 u88 88),Z1877,Z1877⟩,(R u113 Z2726 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4676,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z5753,Z1031,Z1031⟩,Z2101,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4978 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1353,(R Z6474 u88 88),Z1353,Z1353⟩,(R u109 Z2314 109),Z3524⟩,⟨⟨(R u65 Z437 65),(R Z5368 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1636 30),(R (R Z7036 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u118 (R u113 Z2554 113) 118),Z3830⟩,⟨⟨(R u79 Z758 79),(R (R (R Z5534 u23 23) u87 87) u93 93),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1939,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z1939,Z1939⟩,Z2793,Z4321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4804,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1097 30),Z5838,(R u30 Z1097 30),(R u30 Z1097 30)⟩,Z2205,(R u109 Z3143 109)⟩,⟨⟨Z277,Z5014,Z277,Z277⟩,⟨Z1415,(R Z6732 u16 16),Z1415,Z1415⟩,(R u45 Z2336 45),Z3618⟩,⟨⟨Z501,(R (R Z5427 u23 23) u87 87),Z501,Z501⟩,⟨Z1774,(R Z7302 u16 16),Z1774,Z1774⟩,(R u113 Z2617 113),Z3882⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5559 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2041,(R Z7756 u92 92),Z2041,Z2041⟩,(R (R Z2866 u54 54) u64 64),(R (R (R Z4380 u23 23) u87 87) u93 93)⟩⟩,⟨⟨⟨Z158,(R Z4855 u93 93),Z158,Z158⟩,⟨Z1215,Z6082,Z1215,Z1215⟩,(R u107 Z2233 107),Z3317⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1432,(R Z6824 u88 88),Z1432,Z1432⟩,(R (R Z2460 u16 16) u64 64),Z3670⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5463 u93 93),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1849,(R Z7399 u88 88),Z1849,Z1849⟩,Z2671,(R Z4050 u78 78)⟩,⟨⟨Z936,Z5608,Z936,Z936⟩,Z2059,Z2976,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z5709 u93 93),Z1000,Z1000⟩,Z2088,(R u107 Z3037 107)⟩,⟨⟨Z187,Z4954,Z187,Z187⟩,⟨Z1310,(R Z6354 u88 88),Z1310,Z1310⟩,(R u107 Z2273 107),Z3436⟩,⟨⟨Z392,(R Z5166 u78 78),Z392,Z392⟩,⟨Z1573,(R (R Z6970 u64 64) u128 128),Z1573,Z1573⟩,(R u113 Z2516 113),Z3761⟩,⟨⟨(R Z617 u92 92),(R (R Z5520 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1884,(R (R Z7587 u64 64) u128 128),Z1884,Z1884⟩,(R u126 (R u118 Z2771 118) 126),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4737 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u92 92),Z5763,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 (R u107 Z2139 107) 109),(R Z3102 u92 92)⟩,⟨⟨(R u65 Z237 65),Z4988,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z6494 u92 92),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u109 Z2322 109),Z3572⟩,⟨⟨Z460,Z5378,Z460,Z460⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R Z7131 u92 92),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,(R u113 Z2558 113),Z3858⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R (R (R Z5538 u23 23) u87 87) u93 93),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R Z1964 u54 54),(R Z7673 u88 88),(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z2821,Z4337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4812,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1106 30),Z5974,(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u43 Z2214 43),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩,⟨⟨(R Z295 u78 78),Z5023,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1419,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1419,Z1419⟩,(R u126 (R u109 Z2358 109) 126),Z3633⟩,⟨⟨(R Z508 u78 78),Z5438,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1781,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1781,Z1781⟩,Z2639,Z3976⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5567 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2047 u111 111),(R (R (R Z7768 u64 64) u92 92) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u118 Z2878 118),(R (R Z4396 u23 23) u87 87)⟩⟩,⟨⟨⟨Z164,Z4863,Z164,Z164⟩,⟨Z1219,(R (R Z6166 u64 64) u128 128),Z1219,Z1219⟩,(R u107 Z2240 107),Z3327⟩,⟨⟨Z356,(R (R (R Z5107 u23 23) u78 78) u87 87),Z356,Z356⟩,⟨(R u30 Z1467 30),(R (R Z6868 u64 64) u128 128),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R (R Z2484 u111 111) u128 128),Z3680⟩,⟨⟨Z579,Z5483,Z579,Z579⟩,⟨Z1858,(R (R Z7422 u64 64) u128 128),Z1858,Z1858⟩,Z2675,Z4076⟩,⟨⟨Z972,Z5613,Z972,Z972⟩,Z2063,(R u126 Z2984 126),(R Z4472 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z5727 u93 93),Z1004,Z1004⟩,Z2093,(R u107 Z3045 107)⟩,⟨⟨Z192,Z4965,Z192,Z192⟩,⟨Z1317,Z6378,Z1317,Z1317⟩,(R u107 Z2277 107),Z3452⟩,⟨⟨(R Z402 u88 88),(R (R Z5313 u23 23) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u79 Z1604 79),(R Z6995 u92 92),(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R u49 Z2525 49),Z3765⟩,⟨⟨(R u45 Z628 45),(R (R Z5525 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1888,Z7613,Z1888,Z1888⟩,(R u126 (R u118 Z2777 118) 126),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4759 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1063 u23 23),Z5769,(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2175,(R u45 Z3117 45)⟩,⟨⟨Z249,(R Z5002 u93 93),Z249,Z249⟩,⟨Z1385,(R Z6550 u92 92),Z1385,Z1385⟩,(R u109 Z2326 109),Z3598⟩,⟨⟨Z477,(R (R Z5419 u23 23) u87 87),Z477,Z477⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2591 49),Z3862⟩,⟨⟨(R u79 Z810 79),(R (R Z5543 u23 23) u87 87),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u118 Z1979 118),(R Z7692 u92 92),(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R Z2836 u87 87),Z4352⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4820 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z6010,Z1127,Z1127⟩,(R u43 Z2223 43),(R Z3235 u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z5078 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1423,Z6801,Z1423,Z1423⟩,(R u45 (R u43 Z2383 43) 45),Z3641⟩,⟨⟨(R u43 Z516 43),Z5445,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1807,(R (R Z7354 u16 16) u92 92),Z1807,Z1807⟩,Z2648,(R (R Z3995 u23 23) u87 87)⟩,⟨⟨Z904,(R (R Z5580 u23 23) u87 87),Z904,Z904⟩,⟨Z2051,(R (R Z7841 u64 64) u128 128),Z2051,Z2051⟩,(R u113 Z2934 113),(R (R Z4404 u23 23) u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4905 u78 78),Z173,Z173⟩,⟨Z1254,(R Z6186 u88 88),Z1254,Z1254⟩,(R u43 Z2245 43),Z3351⟩,⟨⟨Z365,(R (R (R Z5111 u23 23) u78 78) u87 87),Z365,Z365⟩,⟨(R u30 Z1473 30),(R Z6885 u16 16),(R u30 Z1473 30),(R u30 Z1473 30)⟩,(R u49 Z2501 49),Z3710⟩,⟨⟨Z589,Z5498,Z589,Z589⟩,⟨Z1863,(R (R Z7443 u64 64) u128 128),Z1863,Z1863⟩,Z2680,(R Z4080 u93 93)⟩,⟨⟨Z986,(R Z5654 u93 93),Z986,Z986⟩,Z2067,Z2988,(R Z4521 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R Z5739 u93 93),Z1009,Z1009⟩,Z2097,(R Z3073 u64 64)⟩,⟨⟨(R u1 Z201 1),(R (R Z4969 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1324 30),(R Z6450 u88 88),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u45 Z2309 45),Z3498⟩,⟨⟨(R u1 Z414 1),(R (R Z5339 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1620 u87 87) u93 93),Z7022,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨(R Z693 u16 16),(R (R Z5529 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1913,(R (R Z7626 u64 64) u128 128),Z1913,Z1913⟩,Z2787,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u87 87),Z5779,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2201,(R u45 Z3125 45)⟩,⟨⟨Z268,(R Z5008 u93 93),Z268,Z268⟩,⟨(R Z1410 u92 92),Z6662,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨Z489,(R (R Z5423 u23 23) u87 87),Z489,Z489⟩,⟨Z1754,(R (R Z7286 u64 64) u128 128),Z1754,Z1754⟩,(R u113 Z2605 113),Z3868⟩,⟨⟨Z820,(R (R Z5547 u23 23) u87 87),Z820,Z820⟩,⟨Z1991,(R (R Z7722 u64 64) u128 128),Z1991,Z1991⟩,Z2847,(R (R Z4372 u23 23) u87 87)⟩⟩,⟨⟨⟨Z139,(R Z4838 u93 93),Z139,Z139⟩,⟨(R (R Z1142 u88 88) u94 94),Z6046,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u107 Z2228 107),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u79 Z331 79),(R (R Z5091 u78 78) u93 93),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1427,(R (R Z6817 u64 64) u128 128),Z1427,Z1427⟩,(R Z2456 u64 64),Z3653⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z5451,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u107 Z1828 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2664,Z4012⟩,⟨⟨Z924,Z5588,Z924,Z924⟩,Z2055,Z2960,(R Z4426 u93 93)⟩⟩,⟨⟨⟨Z177,(R Z4911 u78 78),Z177,Z177⟩,⟨Z1279,(R (R Z6246 u16 16) u88 88),Z1279,Z1279⟩,(R u43 Z2249 43),Z3378⟩,⟨⟨(R Z377 u16 16),(R (R Z5127 u78 78) u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1525 30),Z6906,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u113 Z2508 113),Z3719⟩,⟨⟨Z596,Z5503,Z596,Z596⟩,⟨Z1870,(R (R Z7482 u64 64) u128 128),Z1870,Z1870⟩,(R u118 (R u113 Z2712 113) 118),Z4100⟩,⟨⟨Z991,(R Z5662 u93 93),Z991,Z991⟩,Z2077,(R u43 Z3005 43),(R Z4550 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17244 ok17244)
