import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s36698 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 206715971502168) (lf 6789149506826970382372) (lf 90117)) (node (lf 10671579275) (lf 116561319460892) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 918821190502776862) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 122608701145156) (lf 761931) (lf 761931))) (node (node (lf 22541666230281) (lf 3227925) (lf 1044949469739221054) (lf 22541666230281)) (node (lf 31338833174565) (lf 1144019869408149568) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1008918473160097832) (lf 1646665) (lf 1646665)) (node (lf 9445746397715736690848) (lf 127550328823870) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10671497359) (lf 3293511) (lf 10671497359) (lf 10671497359)) (node (lf 130853293572238) (lf 1143993478645350416) (lf 130853293572238) (lf 130853293572238)) (node (lf 130305886822541) (lf 8265096210403906191418) (lf 130305886822541) (lf 130305886822541)) (node (lf 7047258185) (lf 1153022668803866632) (lf 7047258185) (lf 7047258185))) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 116558433779736) (lf 134702591025317) (lf 134702591025317)) (node (lf 8265082710607389065360) (lf 1004393985495842824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773452495) (lf 1098966279941685268) (lf 140203773452495) (lf 140203773452495)))) (node (node (node (lf 1204363) (lf 1720444884832075870) (lf 792724798043455526) (lf 1204363)) (node (lf 999887088878043278) (lf 10603749406) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 141300197695665) (lf 7822257243650597011486) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056413) (lf 1044957720103157796) (lf 2056413) (lf 2056413))) (node (node (lf 900803497552822404) (lf 3490079) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57728186064937) (lf 1080980466318344227) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035271) (lf 17046683688) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892547) (lf 1099008066416705644) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3391829) (lf 26939175837705) (lf 26939175837705)) (node (lf 16174686353) (lf 109960827043856) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 113262583201856) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960491) (lf 9003083039456151584776) (lf 7449960491) (lf 7449960491))) (node (node (lf 954862087049461892) (lf 3539327) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639449) (lf 109955994943516) (lf 3825639449) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 1004380791624548364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1153035863748902932) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 9463472261) (lf 141303419248833) (lf 9002812845468741419056) (lf 9463472261)) (node (lf 1008911880453079184) (lf 1597480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 116558836432926) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1004403883382341674) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 3244331) (lf 13624500363) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 17047249022) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 8264979113515059462196) (lf 5302231115) (lf 5302231115)) (node (lf 7852564549) (lf 7674512142180183867400) (lf 7852564549) (lf 7852564549))) (node (node (lf 97317584773261) (lf 3440993) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376486105250) (lf 900803493189877784) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 62127843434513) (lf 131954818023496) (lf 62127843434513) (lf 62127843434513)) (node (lf 1639370194860933196) (lf 6789194529629104635916) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10330428896601853558792) (lf 10939924496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 1008908577555300380) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827033) (lf 1062972117002059788) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 140748898172970) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1153049059767681072) (lf 4764852231)) (node (lf 10773348927598900822020) (lf 1144013272338382900) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172896167502018) (lf 927843783054671912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 1071979318672736304) (lf 1843297) (lf 1843297))) (node (node (lf 918813498284261508) (lf 3178813) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062946280693858444) (lf 1080943082922541072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928551661581) (lf 8855392017465150701620) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (node (lf 3825639445) (lf 11543969816) (lf 3825639445) (lf 3825639445)) (node (lf 132505178595529) (lf 131955220676686) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897103) (lf 936836692953399310) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 101715631349897) (lf 10200834072) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260109995) (lf 1008919572671741980) (lf 138001260109995) (lf 138001260109995)) (node (lf 729173) (lf 140752454795278) (lf 729173) (lf 729173)) (node (lf 7852679253) (lf 1098979474886524984) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 155659) (lf 206715166064696) (lf 6789194542823244169252) (lf 155659)) (node (lf 1946329101) (lf 1597468) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 1080950779504033822) (lf 69823350956063) (lf 69823350956063)) (node (lf 778315) (lf 129757338665068) (lf 778315) (lf 778315))) (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 8560226106682844512324) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 1008916280780783688) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1008919572671741992) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 17181696062) (lf 827427) (lf 827427))) (node (node (lf 113810124955787) (lf 3424585) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695639569) (lf 98965710602256) (lf 62125695639569) (lf 62125695639569)) (node (lf 8707800064226900869260) (lf 123157785346106) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047028777) (lf 1098953083654225928) (lf 7047028777) (lf 7047028777))) (node (node (lf 83418980840616371656237060) (lf 3473785) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098979476296319140) (lf 131951596797976) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609772716176) (lf 1004403881100640264) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 1597587) (lf 141304358985975) (lf 828753595062485030) (lf 1597587)) (node (lf 106113677910169) (lf 107214866432040) (lf 106113677910169) (lf 106113677910169)) (node (lf 140750441873584) (lf 7822284265248361283614) (lf 140750441873584) (lf 140750441873584)) (node (lf 1826971) (lf 1004396186532397094) (lf 1826971) (lf 1826971))) (node (node (lf 1006739467) (lf 3227941) (lf 1006739467) (lf 1006739467)) (node (lf 1342104577679573002) (lf 14228414548) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 128107668906181) (lf 13423181896) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 6124949611188743929864) (lf 1925283) (lf 1925283))) (node (node (lf 10035389073414974177288) (lf 3408215) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 132504104607889) (lf 8855364976076177129488) (lf 132504104607889) (lf 132504104607889)) (node (lf 8781650092566125265038) (lf 131954281152576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 720657313635139596) (lf 15906726091) (lf 15906726091))) (node (node (lf 204823) (lf 107212047613968) (lf 204823) (lf 204823)) (node (lf 532537) (lf 123151745089564) (lf 532537) (lf 532537)) (node (lf 9003002018649834406084) (lf 122606285062156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 90170691403812) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000375941) (lf 1157564758318907584) (lf 9002839867066505691184) (lf 10000375941)) (node (lf 319523) (lf 1409187) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9372026940224896368670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 1044957720505810986) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559941) (lf 3211569) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 7526956208386795044880) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 7822320306140008218676) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 882793497022201864) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559497) (lf 3539297) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 10200776728) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 113263388508236) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307900154029) (lf 828739301411323916) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560988168) (lf 878288798956634136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12886417560) (lf 954868679756480540) (lf 12886417560) (lf 12886417560)) (node (lf 1728711) (lf 122606285078542) (lf 1728711) (lf 1728711)) (node (lf 9445818463007429755056) (lf 1044931881311469616) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 882806686598283320) (lf 10134560903)) (node (lf 125906229436549) (lf 1008908582051905594) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 1144016568389681192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348688) (lf 122607895035960) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 11879637135) (lf 7084261372214724771856) (lf 11879637135) (lf 11879637135)) (node (lf 100344827885064449117683724) (lf 123157382692916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 7674611221371986198536) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013756563) (lf 3162479) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 98966247473176) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178595473) (lf 9371954912317672259668) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503521126143666995278) (lf 7674674275065304383502) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7969714099905612644488) (lf 1144021517937393688) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 137451504222362) (lf 14227767324) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510288921) (lf 1004403881905946644) (lf 6510288921) (lf 6510288921)) (node (lf 13724904574675183108148) (lf 127554087092286) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138821) (lf 8523833403) (lf 6789203550022498926628) (lf 1138821)) (node (lf 10551960982613777399830) (lf 878300893987373086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 954857689606422558) (lf 8523341855) (lf 8523341855)) (node (lf 679963) (lf 17181179999) (lf 679963) (lf 679963))) (node (node (lf 110511187370119) (lf 3375389) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1008922871206674472) (lf 57729796874249) (lf 57729796874249)) (node (lf 106994141370981130044981282) (lf 1062972121565462608) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13892706439) (lf 3440973) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660448272) (lf 7527136352371890192400) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 61028331806735) (lf 7600959383852160712768) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 8560226073697495678984) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228325427) (lf 918821190502694940) (lf 4228325427) (lf 4228325427)) (node (lf 1745107) (lf 950373879711924232) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 1153018271562596372) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483101701) (lf 9445881521099734106334) (lf 8560226090190170095654) (lf 2483101701)) (node (lf 123708011454623) (lf 116553870237736) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 7822320294045380313118) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 2056395) (lf 1004410480183771174) (lf 2056395) (lf 2056395))) (node (node (lf 5033517067) (lf 3162407) (lf 5033517067) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 1144030866671910996) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 13825835086) (lf 128107132035209) (lf 128107132035209)) (node (lf 8929278100447367282850) (lf 8559919828922833928200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3539287) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959840787) (lf 131951059927056) (lf 3959840787) (lf 3959840787)) (node (lf 53331750412365) (lf 8855355999663247949896) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 87970325970956) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671562903) (lf 107212047712272) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542169) (lf 112161729380380) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 1004399483322499084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 140748495519780) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 1062946276330946608) (lf 13221666949)) (node (lf 1368227) (lf 837768497676632116) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 837768490630152232) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 140752455024682) (lf 794719) (lf 794719))) (node (node (lf 95117487743115) (lf 3195187) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577765) (lf 83572547584016) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 7822338320538517733428) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 140748226887688) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638247921714299016) (lf 3309923) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864371) (lf 810731499300388888) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750363153) (lf 123158993305676) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 8560172032700990390284) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929289) (lf 878304192119652376) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341803) (lf 1008916274136809500) (lf 4228341803) (lf 4228341803)) (node (lf 2023647) (lf 1004399483456716814) (lf 2023647) (lf 2023647)) (node (lf 16577896691) (lf 936846589766008882) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208351879) (lf 3260685) (lf 140749836894264) (lf 11208351879)) (node (lf 1026919682161262724) (lf 13087752250) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899528711) (lf 1008911876090232872) (lf 4899528711) (lf 4899528711)) (node (lf 141302345474209) (lf 1044936275599712312) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 43432789811215) (lf 3473729) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419495) (lf 837748699420753936) (lf 16040419495) (lf 16040419495)) (node (lf 130305886871749) (lf 105565599039546) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831))) (node (node (lf 46730922074131) (lf 3457393) (lf 46730922074131) (lf 46730922074131)) (node (lf 64324987297813) (lf 105563317338136) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 131956428636256) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 738678309751390228) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822190145161560200) (lf 107214463729692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362559517) (lf 1144037459110920220) (lf 4362559517) (lf 4362559517)) (node (lf 15101272277) (lf 1062972117538930708) (lf 15101272277) (lf 15101272277)) (node (lf 134706416615604) (lf 140750643003460) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 1138823) (lf 16846315707) (lf 8560118002699601379364) (lf 1138823)) (node (lf 88521357615247) (lf 1008895937332641822) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356228145) (lf 8264952079822667284510) (lf 35738356228145) (lf 35738356228145)) (node (lf 104576584825608356753915930) (lf 1004399484933111844) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3359007) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833158153) (lf 954876383787122766) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 1080987063388209192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 1071984269629177960) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3440975) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 7527172381168909221904) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 7600977398250670227520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957033566408) (lf 1153035862943596552) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 810731505810817156) (lf 3408255) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1396149973103820822) (lf 1144001175226662940) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 1744981) (lf 1062972116733624328) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 9002839851673342902292) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630618117) (lf 1148555360443678942) (lf 792726997066711082) (lf 4630618117)) (node (lf 123708011454609) (lf 131952334995496) (lf 123708011454609) (lf 123708011454609)) (node (lf 614467) (lf 112160789856286) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 1071979318001647654) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3326247) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 16107044931) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 16107536496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258149) (lf 8781289765007005958152) (lf 7047258149) (lf 7047258149))) (node (node (lf 88520417992841) (lf 3539291) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 83565568294936) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843434569) (lf 113263120072776) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 1071944681640542220) (lf 1941613) (lf 1941613))) (node (node (lf 711652314142883974) (lf 918841536031588368) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737953443865) (lf 1080962874132037660) (lf 35737953443865) (lf 35737953443865)) (node (lf 679959) (lf 122604942245900) (lf 679959) (lf 679959)) (node (lf 141303419347121) (lf 140748629737510) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1006706695) (lf 3260675) (lf 8560226095687728234544) (lf 1006706695)) (node (lf 10773132748219717271556) (lf 954870335466537012) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 125907571875973) (lf 1080962874132037672) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 122607358165040) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787525) (lf 3408183) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907620) (lf 837748699420655632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551710733) (lf 7822347327737772490804) (lf 59928551710733) (lf 59928551710733)) (node (lf 15369543845) (lf 7674584199774221926408) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 954846689523728408) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573325) (lf 116562057658446) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080994218401956012) (lf 1153049057351761932) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 101715631349909) (lf 927848735823216664) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959775259) (lf 1008918473160097820) (lf 3959775259) (lf 3959775259)) (node (lf 2023575) (lf 1004417075643023374) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 936849888300892216) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 3457297) (lf 1153049060304551992) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 12885426211) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13490512007) (lf 1008916274136809512) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005191888) (lf 140752455139384) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 9731956875) (lf 3178821) (lf 9731956875) (lf 9731956875)) (node (lf 130853696258214) (lf 954842291477217296) (lf 130853696258214) (lf 130853696258214)) (node (lf 114912724033677) (lf 8265060181606887161914) (lf 114912724033677) (lf 114912724033677)) (node (lf 15503777959) (lf 828737102388068360) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 3195253) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 112160387203096) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 1004380791356112904) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114734831) (lf 882793497827508244) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080595979) (lf 109955994902556) (lf 2080595979) (lf 2080595979)) (node (lf 173727132631092) (lf 810734797835272222) (lf 173727132631092) (lf 173727132631092)) (node (lf 15101272217) (lf 122607493185586) (lf 15101272217) (lf 15101272217)) (node (lf 17114783987) (lf 140751448309840) (lf 17114783987) (lf 17114783987)))))) (node (node (node (node (node (lf 155653) (lf 206715971502136) (lf 7674593222366639472676) (lf 155653)) (node (lf 12550660251) (lf 123156241842204) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 927828389891735582) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 122609506451536) (lf 1007709) (lf 1007709))) (node (node (lf 40133852274697) (lf 3277077) (lf 140751447654462) (lf 40133852274697)) (node (lf 22542605918217) (lf 918844288233209928) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 13690830888) (lf 57729259987013) (lf 57729259987013)) (node (lf 843877) (lf 127558314950718) (lf 843877) (lf 843877))) (node (node (lf 113810124972175) (lf 3342663) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 918828891647868944) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 116560715481146) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584161865) (lf 882780298319216648) (lf 7584161865) (lf 7584161865))) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 9371900836136794882072) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855378520966094717072) (lf 1004396184519131144) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 140748226986004) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1335435) (lf 1720444884831944766) (lf 8560081975002093977638) (lf 1335435)) (node (lf 999887088878010510) (lf 13087522846) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197695649) (lf 102265185058846) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810587) (lf 1062972118612672548) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3522847) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727649128457) (lf 1080980469741125716) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147913) (lf 12081004596) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892515) (lf 140753327874156) (lf 1892515) (lf 1892515))) (node (node (lf 44531361882121) (lf 3424597) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 7600977371862391160848) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 8265096213702441074752) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7181262891) (lf 720654015100207116) (lf 7181262891) (lf 7181262891))) (node (node (lf 954862087250813060) (lf 107212584542232) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466997) (lf 112155286634524) (lf 466997) (lf 466997)) (node (lf 102762974726248130400632852) (lf 1004384090159480844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1153052356423565332) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000343173) (lf 141304291786976) (lf 828759092620623920) (lf 10000343173)) (node (lf 8265006124671624741008) (lf 139651063988264) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734412161093) (lf 9371900839435329765406) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 122606955511850) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3260715) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 684626310076760080) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 8855274923874838855732) (lf 7181279307) (lf 7181279307)) (node (lf 7852564517) (lf 9002677715489687502856) (lf 7852564517) (lf 7852564517))) (node (node (lf 114909770817677) (lf 3473761) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089970077883973778) (lf 954846689523630104) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750395977) (lf 139651399532616) (lf 53331750395977) (lf 53331750395977)) (node (lf 1639371844329701452) (lf 792710504392294412) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 10330573011789929414664) (lf 13087408144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12886417588) (lf 1080966172666970140) (lf 12886417588) (lf 12886417588)) (node (lf 1777863) (lf 1071979316256817164) (lf 1777863) (lf 1777863)) (node (lf 8892402629997261095088) (lf 828759099197292592) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 1153055656837546032) (lf 2617434119)) (node (lf 99517413499013) (lf 900827140340645946) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 954865381221548072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1099000916437008432) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891648401546) (lf 3195197) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879669927) (lf 9663905808) (lf 11879669927) (lf 11879669927)) (node (lf 59929625468941) (lf 116560312827956) (lf 59929625468941) (lf 59929625468941)) (node (lf 7047274535) (lf 7674593206973476683784) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 3260781) (lf 10403094675) (lf 10403094675)) (node (lf 7852204085) (lf 7084360455804573614104) (lf 7852204085) (lf 7852204085)) (node (lf 114912858284177) (lf 9372026966613175435342) (lf 114912858284177) (lf 114912858284177)) (node (lf 69826572574799) (lf 1071944681774759950) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119309428072601) (lf 10939990040) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816283967642) (lf 1080977167783411740) (lf 102816283967642) (lf 102816283967642)) (node (lf 5973385241) (lf 1004393986301149204) (lf 5973385241) (lf 5973385241)) (node (lf 7852679221) (lf 140749837697080) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 548883) (lf 2056315) (lf 792723698531827748) (lf 548883)) (node (lf 10478164980977407000588) (lf 86864103235614) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228341791) (lf 10603528222) (lf 4228341791) (lf 4228341791)) (node (lf 778267) (lf 130856850292846) (lf 778267) (lf 778267))) (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 1153035866970128452) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 1080973874818842696) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 1080977167783411752) (lf 57729796874309) (lf 57729796874309)) (node (lf 876647) (lf 1062972120760156228) (lf 876647) (lf 876647))) (node (node (lf 13892706443) (lf 3457353) (lf 13892706443) (lf 13892706443)) (node (lf 62126769446929) (lf 7822257235954015617040) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898132620) (lf 9371954898024021098554) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807456308923179341512744) (lf 140746615668744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516071190675) (lf 3506553) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319124) (lf 139648178307096) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 696403) (lf 74772361232392) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 9002758786880050085908) (lf 1974385) (lf 1974385)))) (node (node (node (lf 7158066364012550996100) (lf 141304358985967) (lf 7674674288259443916838) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 109964249595944) (lf 123705863954585) (lf 123705863954585)) (node (lf 140750441873568) (lf 8855301933377975222302) (lf 140750441873568) (lf 140750441873568)) (node (lf 1728715) (lf 1004399485067329574) (lf 1728715) (lf 1728715))) (node (node (lf 2885787659) (lf 3260709) (lf 2885787659) (lf 2885787659)) (node (lf 1342130966965346338) (lf 14228676692) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 119310502109321) (lf 1080976072298594380) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3424599) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564863632) (lf 113259361976336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8781650092016033906830) (lf 139650862661696) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 738678309214519308) (lf 15906726059) (lf 15906726059))) (node (node (lf 253975) (lf 878288798419763216) (lf 253975) (lf 253975)) (node (lf 3825541145) (lf 131948911853596) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 1004392886252634124) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363537) (lf 882795697656070180) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11074117765) (lf 1157564758318907584) (lf 1153022671488221232) (lf 11074117765)) (node (lf 352291) (lf 1409091) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 139648580960286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1062972119015325738) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3244337) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 7600743184681767469072) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 936836692550746120) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844690577) (lf 3162467) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825639475) (lf 1143997876691763224) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395921) (lf 8265096220299510841420) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 7231952416195958210572) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10330573028832560971784) (lf 107212584583192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532881048) (lf 12885426204) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023635) (lf 1004392886386851854) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1098975076840013872) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 936849882932035640) (lf 11208302727)) (node (lf 810742502000967812) (lf 12482723875) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 900825483422728232) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 1004410481391730744) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 17043571204107) (lf 3375425) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040468647) (lf 8855148803294062952464) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114947084) (lf 9371954894725486215220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 6789194527430081380360) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 7822257240352062128152) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556937) (lf 131955623329876) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584177088541573198) (lf 140747018321934) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7969822190145161576596) (lf 107212987154460) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126002723126591642) (lf 1144030862041055260) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 729161) (lf 122605479116820) (lf 729161) (lf 729161)) (node (lf 134706483601589) (lf 134151156957246) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1204357) (lf 17114816755) (lf 9002812838871671652388) (lf 1204357)) (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 11544018974) (lf 1581121) (lf 1581121)) (node (lf 1007691) (lf 17181696160) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432581) (lf 3391773) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061861) (lf 954875284275494988) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 1080980466318344232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892581) (lf 1071979320820219984) (lf 1892581) (lf 1892581))) (node (node (lf 13892837519) (lf 3457357) (lf 13892837519) (lf 13892837519)) (node (lf 1369155863667154960) (lf 7600923328666862616592) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 61028197523471) (lf 7822320312737077985344) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957033582820) (lf 8707800026287440527368) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825623079) (lf 1008893184392282140) (lf 3825623079) (lf 3825623079)) (node (lf 1728707) (lf 936823495659749384) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 6789203541226405904404) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 4630585349) (lf 1153061709118619870) (lf 9003056034351061729318) (lf 4630585349)) (node (lf 106113677861009) (lf 116561319460904) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 8855337962174994251806) (lf 1597507) (lf 1597507)) (node (lf 1663131) (lf 1004417077253636134) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3211559) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 1080987068958376032) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 1008922876307046484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876069) (lf 1152998479547695112) (lf 1876069) (lf 1876069))) (node (node (lf 88520417992845) (lf 3359067) (lf 88520417992845) (lf 88520417992845)) (node (lf 7718002739) (lf 9372026932528314974224) (lf 7718002739) (lf 7718002739)) (node (lf 62127843434573) (lf 112163608428616) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250155) (lf 882793497290637324) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893319) (lf 107213927612432) (lf 10268893319) (lf 10268893319)) (node (lf 4362543157) (lf 1409052) (lf 4362543157) (lf 4362543157)) (node (lf 729159) (lf 1004400582834143244) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 792724804620124198) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 1098975073886781488) (lf 13221798021)) (node (lf 1400995) (lf 900827139937992756) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 864790088797028392) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 1004400585250062384) (lf 778319) (lf 778319))) (node (node (lf 112709673787531) (lf 3227955) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577741) (lf 711647907975233552) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3557187621) (lf 837753097467265048) (lf 3557187621) (lf 3557187621)) (node (lf 62127843385361) (lf 131955086458956) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218402152652) (lf 1153029266142167052) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 101715631349911) (lf 878307490654584856) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840811) (lf 1080973869248479260) (lf 3959840811) (lf 3959840811)) (node (lf 1826967) (lf 950360685974847502) (lf 1826967) (lf 1826967)) (node (lf 16846332147) (lf 1098976176351641650) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 8560226100085774745656) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 900827140743299136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 1080969471201902632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709622460577) (lf 1044957721445335096) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43432789794827) (lf 3506497) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040419471) (lf 864770297587630096) (lf 16040419471) (lf 16040419471)) (node (lf 112713566560397) (lf 9371810782835944980538) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 1153018270757289992) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 7822320290746845429784) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 139653010145376) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058063) (lf 747685509006147604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269787) (lf 102265520603164) (lf 1269787) (lf 1269787)) (node (lf 3959857181) (lf 16107044892) (lf 3959857181) (lf 3959857181)) (node (lf 14564368585) (lf 122606687879206) (lf 14564368585) (lf 14564368585)) (node (lf 134706416484532) (lf 1044949473497514064) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 1204359) (lf 16846250171) (lf 9002839860469435924516) (lf 1204359)) (node (lf 88521357582479) (lf 1080971123556745246) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362543153) (lf 8855247890182446678046) (lf 4362543153) (lf 4362543153)) (node (lf 1827037) (lf 1004403882979688484) (lf 1827037) (lf 1827037))) (node (node (lf 684626317392527492) (lf 3408159) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 1008919579315667022) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 15033172008) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 1099005867393450088) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3457359) (lf 26939175854093) (lf 26939175854093)) (node (lf 16174686381) (lf 7600959357463881646096) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 8855355995265201438784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 9003056017858387312648) (lf 1925227) (lf 1925227))) (node (node (lf 954846693886673028) (lf 3441023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1396146674166186006) (lf 98959536488476) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 64327672045589) (lf 1071979315988381704) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488242360368) (lf 7674728321559367811092) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 2483200005) (lf 141304358904033) (lf 7674674290458467172394) (lf 2483200005)) (node (lf 864779649745617040) (lf 131954482479144) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 113260301500446) (lf 1614019) (lf 1614019)) (node (lf 6510321749) (lf 140752454991910) (lf 6510321749) (lf 6510321749))) (node (node (lf 10403045515) (lf 3457321) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 16107724912) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 17047060606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852630117) (lf 6051198663690790535176) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602810945683) (lf 810731499300290584) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523123217) (lf 116561655005256) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722662989) (lf 140748226920460) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1253401) (lf 954870333050617872) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 12080021532) (lf 4362543145) (lf 4362543145)) (node (lf 581655) (lf 1004410478438940684) (lf 581655) (lf 581655)) (node (lf 141303419314385) (lf 801734202898137130) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 9002947953457562779696) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 1008905283517022260) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125908377247941) (lf 12080021544) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827023) (lf 1004417077924724784) (lf 1827023) (lf 1827023))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 864770297587531792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 8265069185507607035956) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 8560027915313891016712) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 1008889885857480728) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178595533) (lf 9371900865823608832078) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994217999302828) (lf 1153055654421626892) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 119307817394325) (lf 954870333587488792) (lf 119307817394325) (lf 119307817394325)) (node (lf 8254873643) (lf 13690830876) (lf 8254873643) (lf 8254873643)) (node (lf 9076798002143725928598) (lf 1044957718626762766) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 1044936279357980728) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 3490065) (lf 1153051259327840312) (lf 1122313)) (node (lf 15503515783) (lf 12886237248) (lf 15503515783) (lf 15503515783)) (node (lf 15503843527) (lf 13422362664) (lf 15503843527) (lf 15503843527)) (node (lf 8302034753247350751392) (lf 122608700391486) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 87420906365063) (lf 3227973) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071953479747289230) (lf 1008885487810969616) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306155323533) (lf 112162668904506) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 46730922074117) (lf 3228021) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702322573477) (lf 113259898847256) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178546321) (lf 1004384089891045384) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194319) (lf 936836693356052500) (lf 16175194319) (lf 16175194319))) (node (node (lf 3959676955) (lf 109964249595932) (lf 3959676955) (lf 3959676955)) (node (lf 173726729928732) (lf 837756396002148382) (lf 173726729928732) (lf 173726729928732)) (node (lf 14564270233) (lf 122607895838776) (lf 14564270233) (lf 14564270233)) (node (lf 17114783975) (lf 1099005863165591656) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 548869) (lf 206715971371064) (lf 8560036937906308562980) (lf 548869)) (node (lf 12550627475) (lf 123158389325852) (lf 12550627475) (lf 12550627475)) (node (lf 4362592287) (lf 954849988058611742) (lf 4362592287) (lf 4362592287)) (node (lf 761883) (lf 127554087092307) (lf 761883) (lf 761883))) (node (node (lf 40134926016521) (lf 3375385) (lf 140753326932030) (lf 40134926016521)) (node (lf 57727112241189) (lf 927851487487967304) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 1144026463994478632) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 129757338239038) (lf 876645) (lf 876645))) (node (node (lf 13892722831) (lf 3375433) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 1080958478233501712) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898132676) (lf 9371900854828492554298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161833) (lf 936823494652968968) (lf 7584161833) (lf 7584161833))) (node (node (lf 83418980840614172431630340) (lf 3424633) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 8855446045267516456984) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609906966672) (lf 1004399483054063624) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 6567779561946705330196) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597579) (lf 1720444884026638398) (lf 1153018272770555942) (lf 1597579)) (node (lf 999886538786652302) (lf 1144021518340046878) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197630113) (lf 9371783745845017919518) (lf 141300197630113) (lf 141300197630113)) (node (lf 1827019) (lf 1071979317867429924) (lf 1827019) (lf 1827019))) (node (node (lf 900803498022609028) (lf 3178789) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57728185999369) (lf 1080980466318344259) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 12483657786) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 140753462091886) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398541) (lf 3473749) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607917) (lf 8855355968876922372112) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191291231262545068174) (lf 116561118134336) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 7674485122781442850828) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 1597475) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 113254932480028) (lf 4362543145) (lf 4362543145)) (node (lf 102762974708232082422267924) (lf 87970326142988) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 792723705108496420) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 11074084997) (lf 141304291786944) (lf 7674674293757002055728) (lf 11074084997)) (node (lf 1008911880453030032) (lf 109964250415176) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55530505183301) (lf 123155906297886) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241755165) (lf 1004410480452206634) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 684626310882066448) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996939) (lf 102266661453876) (lf 5167996939) (lf 5167996939)) (node (lf 6778560549) (lf 738678308946083848) (lf 6778560549) (lf 6778560549))) (node (node (lf 97317584773257) (lf 3490145) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929061900174174208146) (lf 1008889885857382424) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418185) (lf 8265069198701746569292) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 8560081960708442816524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560988180) (lf 1144021517400522768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881048) (lf 12482723868) (lf 105565532881048) (lf 105565532881048)) (node (lf 2023641) (lf 1099000914021089292) (lf 2023641) (lf 2023641)) (node (lf 9445818464107209818288) (lf 96767761170480) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 9002839868166017318962) (lf 4765048839)) (node (lf 125906229502117) (lf 954865386523361338) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1008908577555300392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517712) (lf 140752455073840) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 918828891447050372) (lf 3244349) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879669903) (lf 1143993478645252112) (lf 11879669903) (lf 11879669903)) (node (lf 100344827939109294114947140) (lf 9371900851529957670964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927751) (lf 8560036922513145774088) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3309933) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7822230218754297856024) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353743) (lf 139651802185806) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438291535) (lf 140748226936846) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 119309428007049) (lf 10201096216) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451504287914) (lf 13825064988) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510288969) (lf 1004396185324437524) (lf 6510288969) (lf 6510288969)) (node (lf 7852564565) (lf 107762877497406) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523833459) (lf 8560081973902582349860) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 107212987236382) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 1144001175226744862) (lf 8523341883) (lf 8523341883)) (node (lf 680011) (lf 134155385176180) (lf 680011) (lf 680011))) (node (node (lf 79791760605869319544422404) (lf 3490073) (lf 1153049061915164752) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 13423370312) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 13825065000) (lf 44535120437257) (lf 44535120437257)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183))) (node (node (lf 10671480967) (lf 3375437) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381381648) (lf 102264245534736) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 8707854107422429315212) (lf 131953878499386) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 7674728314962298044424) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 117108257235091) (lf 3539321) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098977826827436180) (lf 86864103194652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942163) (lf 122604673810440) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 8781442893991406600212) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1089541) (lf 141304358953199) (lf 8560118003799113007142) (lf 1089541)) (node (lf 106113677910161) (lf 112161125400616) (lf 106113677910161) (lf 106113677910161)) (node (lf 140750441808032) (lf 105563719991326) (lf 140750441808032) (lf 140750441808032)) (node (lf 2056403) (lf 1004403883113906214) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3309861) (lf 2885804043) (lf 2885804043)) (node (lf 1342130965958639626) (lf 1144030862041055267) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 128106595131529) (lf 13691617356) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 6789032397843495747592) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750792) (lf 3473751) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 116557896908816) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 7600977402648716738632) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 747685508469276684) (lf 16846282987) (lf 16846282987))) (node (node (lf 188423) (lf 79167521841168) (lf 188423) (lf 188423)) (node (lf 466985) (lf 327708) (lf 466985) (lf 466985)) (node (lf 9003002018649834406036) (lf 1004393985764278284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363505) (lf 1044925284241702948) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 13221601413) (lf 141303352131776) (lf 882802288551772208) (lf 13221601413)) (node (lf 417827) (lf 1597612) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 112161729380392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123160135106764) (lf 1071979318270083114) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 9887580933094851559428) (lf 3309873) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125901) (lf 7822104113566684741648) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 8855337974269622157364) (lf 15772278987) (lf 15772278987)) (node (lf 15638241445) (lf 1044923083607834632) (lf 15638241445) (lf 15638241445))) (node (node (lf 6493974569610265067656) (lf 3195235) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638579237) (lf 7822131139562495524888) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 116561923440716) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 7674674273965792755724) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 88520954929301) (lf 107213927677976) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 1144019866924613660) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1004393985898496014) (lf 1728663) (lf 1728663)) (node (lf 8255348851) (lf 140749300826160) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 1044936275599540280) (lf 13355786375)) (node (lf 1026919682631049378) (lf 12483584058) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302198343) (lf 927847081589604392) (lf 5302198343) (lf 5302198343)) (node (lf 141302345474257) (lf 950373882933149752) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 43431850270731) (lf 3408193) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040468623) (lf 86871082516496) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939107644646129676) (lf 131953475846196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 792708305369038856) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 102264782405656) (lf 7852171301) (lf 7852171301)) (node (lf 132505178579145) (lf 9372026969911710318676) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 8781587005880947834894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822186296669536392) (lf 13086556188) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126002723126591642) (lf 1080987063388209180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 1004410478975811604) (lf 5973286937) (lf 5973286937)) (node (lf 134705544077493) (lf 17181179966) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1335429) (lf 17114816747) (lf 828752495550857252) (lf 1335429)) (node (lf 10551960982613777367054) (lf 918841536971112478) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592313) (lf 7527082316872943042590) (lf 4362592313) (lf 4362592313)) (node (lf 614427) (lf 1004393987374891044) (lf 614427) (lf 614427))) (node (node (lf 110510650499205) (lf 3440925) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786647049) (lf 1080976073842098252) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 14227767336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925349) (lf 140751447679056) (lf 1925349) (lf 1925349))) (node (node (lf 7600770206283894702214) (lf 3359055) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124835161333628944) (lf 8855301925681393827856) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644900102929465414) (lf 8855337980866691924032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 128108541542600) (lf 8781587002582412951560) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228325415) (lf 1080950779503951900) (lf 4228325415) (lf 4228325415)) (node (lf 1990867) (lf 1004417075240370184) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 9002812830075578630164) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1409392645) (lf 1153061709118554334) (lf 1153049059096592422) (lf 1409392645)) (node (lf 123705863905425) (lf 123156241842216) (lf 123705863905425) (lf 123705863905425)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 2056347) (lf 1044957720237375526) (lf 2056347) (lf 2056347))) (node (node (lf 10403029131) (lf 3227943) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 15033983072) (lf 11611234443) (lf 11611234443)) (node (lf 7969930299079227113608) (lf 14228488276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315726437) (lf 720654014831771656) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015053) (lf 3391835) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319405306755432466) (lf 139647641436176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523155985) (lf 8265069196502723313736) (lf 44535523155985) (lf 44535523155985)) (node (lf 15772246187) (lf 936836692819181580) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 878307490117713936) (lf 10671546515) (lf 10671546515)) (node (lf 3825639465) (lf 864790088797028380) (lf 3825639465) (lf 3825639465)) (node (lf 729111) (lf 1004403881369075724) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 936839992696242214) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7231862348606289805445) (lf 3227907) (lf 140749300023344) (lf 7231862348606289805445)) (node (lf 1466531) (lf 918833290969448500) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 900818886352863272) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 950360688256548912) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835723) (lf 3277107) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 79167521783824) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162635) (lf 8855355988668131672116) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547845) (lf 6493992579054663139336) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252850312) (lf 3211625) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3557187605) (lf 864774695634141208) (lf 3557187605) (lf 3557187605)) (node (lf 62128917192721) (lf 139651667968076) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152620) (lf 8781587004781436207116) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715094462601) (lf 900827138058944536) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840795) (lf 13422362652) (lf 3959840795) (lf 3959840795)) (node (lf 2023623) (lf 1004403881503293454) (lf 2023623) (lf 2023623)) (node (lf 16443662515) (lf 140749435043890) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3375377) (lf 8707800052675719594040) (lf 11208417415)) (node (lf 1368103) (lf 918841539252813888) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 12885426216) (lf 13893181639) (lf 13893181639)) (node (lf 141302345441441) (lf 1062972119954849848) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 43432789794823) (lf 3522881) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040386703) (lf 918813493921382416) (lf 16040386703) (lf 16040386703)) (node (lf 130305886871693) (lf 7822320309438543102010) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911015) (lf 6789203534629336137736) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496389) (lf 3506545) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973740181) (lf 109961363914776) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 139654083887216) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 792721505279934484) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080612379) (lf 107214866432028) (lf 2080612379) (lf 2080612379)) (node (lf 4362510365) (lf 1144046255204073500) (lf 4362510365) (lf 4362510365)) (node (lf 14564368537) (lf 122606956314666) (lf 14564368537) (lf 14564368537)) (node (lf 1103514964915290292) (lf 1071971071261786192) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335431) (lf 1144052310303654074) (lf 8560226089090658467876) (lf 1335431)) (node (lf 8191075032088930599054) (lf 10603487262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 98966650126366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810643) (lf 122606552858660) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 13825761358) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1144037459110920232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925351) (lf 140753059438696) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3539279) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 7822320286348798918672) (lf 12953460881) (lf 12953460881)) (node (lf 100949364644899552838074382) (lf 112163071557696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813074) (lf 3473791) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1396149973103722518) (lf 102258474024988) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 64327135043605) (lf 1099000913752653832) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 8560226080294565445652) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 4630683653) (lf 141304358904001) (lf 1153035865225297962) (lf 4630683653)) (node (lf 1008894837821472912) (lf 327715) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 6510321741) (lf 1004399485335765034) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476787339) (lf 3162411) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 17046683683) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 7527109350565335220276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693637) (lf 6493920521460625080328) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417976457) (lf 3375457) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 837753097467166744) (lf 133603213598867) (lf 133603213598867)) (node (lf 62128917192783) (lf 8855446071655795523656) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639371844329750628) (lf 6494001588452941152268) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 31337759301641) (lf 1080971122617221136) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 864793387331960860) (lf 4362543129) (lf 4362543129)) (node (lf 12617996333166321254422) (lf 1004417075508805644) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 141303419314353) (lf 828755800662409258) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 1153035865627951152) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 12080930868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 864793387331960872) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 1044957720908464176) (lf 2089183) (lf 2089183))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 900799095143366672) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388872717) (lf 113261777895476) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3178861) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 10200875032) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 8855446074954330406990) (lf 114912858316945) (lf 114912858316945)) (node (lf 1957999) (lf 1153002877996924942) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576115755) (lf 1144026463994478620) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 1062972117136277518) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 1062950677867495480) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13745036271623) (lf 3522833) (lf 936856480001851454) (lf 13745036271623)) (node (lf 126455045701766) (lf 12885450816) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893165191) (lf 927853678659469352) (lf 13893165191) (lf 13893165191)) (node (lf 9445746397716005191840) (lf 114354779979838) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9731956871) (lf 3293509) (lf 9731956871) (lf 9731956871)) (node (lf 130853696258190) (lf 1080943082922639376) (lf 130853696258190) (lf 130853696258190)) (node (lf 130306960629957) (lf 7822347331036307374138) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584161895) (lf 8560117987306438590472) (lf 7584161895) (lf 7584161895))) (node (node (lf 46732801155093) (lf 3277173) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 8265096191712208519192) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353681) (lf 122606285029384) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773485263) (lf 1044923084413141012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3959644179) (lf 112163272884252) (lf 3959644179) (lf 3959644179)) (node (lf 173727132581916) (lf 864777994169024542) (lf 173727132581916) (lf 173727132581916)) (node (lf 1008925627771322520) (lf 10738098238) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139654554599654) (lf 140753058922600) (lf 139654554599654) (lf 139654554599654)))))) (node (node (node (node (node (lf 90119) (lf 1693417238545760312) (lf 1153012775078117412) (lf 90119)) (node (lf 12550627467) (lf 1335324) (lf 12550627467) (lf 12550627467)) (node (lf 8523358271) (lf 1008893184392364062) (lf 8523358271) (lf 8523358271)) (node (lf 778323) (lf 127558315409512) (lf 778323) (lf 778323))) (node (node (lf 40134926082057) (lf 3408153) (lf 1099009158747635774) (lf 40134926082057)) (node (lf 31339370061863) (lf 954873085252239432) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120453641) (lf 954876376337989672) (lf 44535120453641) (lf 44535120453641)) (node (lf 942181) (lf 130856849883198) (lf 942181) (lf 942181))) (node (node (lf 10671480971) (lf 3408201) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 11543904272) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117504253868195217548) (lf 8855446063959214129210) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129453998121) (lf 1044909887320473608) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 828761849185206420) (lf 123155503644696) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855446076609906933904) (lf 950360685572194312) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 6789140490831622602772) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 9002812839971183280166) (lf 1335443)) (node (lf 88521357598865) (lf 98966985670696) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115221553312) (lf 7527136360068471586846) (lf 106115221553312) (lf 106115221553312)) (node (lf 2056415) (lf 140752454975524) (lf 2056415) (lf 2056415))) (node (node (lf 1138699) (lf 3195173) (lf 1138699) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 1080980471888609364) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912455598217) (lf 12886310976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 720652915320127496) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398537) (lf 3359063) (lf 44533509398537) (lf 44533509398537)) (node (lf 132503030833297) (lf 112159850332176) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297806) (lf 123158187999296) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 1152999579327774732) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 878285499884830736) (lf 2080579607) (lf 2080579607)) (node (lf 4362543129) (lf 116553870016540) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 116009215295500) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 801730904363253796) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 13221568645) (lf 141304291655872) (lf 8560118009296671146032) (lf 13221568645)) (node (lf 303139) (lf 1409059) (lf 303139) (lf 303139)) (node (lf 42336097181701) (lf 131951999451166) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101305045) (lf 1004417077522071594) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3178801) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577771) (lf 7379382255796850196496) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 105565196386356) (lf 13893214411) (lf 13893214411)) (node (lf 15906709733) (lf 792721504474628104) (lf 15906709733) (lf 15906709733))) (node (node (lf 114909770817673) (lf 3514795) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376418857106) (lf 1080947480969052184) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535388905489) (lf 8855365009061525962828) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 1153018271025725452) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252196339615170568) (lf 107212584484888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416614552) (lf 1144016568389681180) (lf 12416614552) (lf 12416614552)) (node (lf 1777815) (lf 140752454778892) (lf 1777815) (lf 1777815)) (node (lf 9445818464106941382832) (lf 936845490254381104) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 1153022671622438962) (lf 9597689991)) (node (lf 125905692565637) (lf 954870335869190202) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 12482723880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348696) (lf 1004410480989077554) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 918828891648401540) (lf 3277117) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468651) (lf 711647908646338576) (lf 16040468651) (lf 16040468651)) (node (lf 100344237589254090412032012) (lf 8855446060660679245876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 8264952076524132401176) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085573265) (lf 123159530176596) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573222) (lf 1153019370671587342) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 6789122479188201341064) (lf 13087473688) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451504287898) (lf 1080980466318344220) (lf 137451504287898) (lf 137451504287898)) (node (lf 794713) (lf 1004399483859370004) (lf 794713) (lf 794713)) (node (lf 7852433461) (lf 114359947362366) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1106053) (lf 8523833451) (lf 1153018272636338212) (lf 1106053)) (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216705567) (lf 918828892587393054) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007699) (lf 17181179987) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432583) (lf 3522841) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 1144027563506122792) (lf 57729259970569) (lf 57729259970569)) (node (lf 942187) (lf 1044949469739245648) (lf 942187) (lf 942187))) (node (node (lf 113810124955783) (lf 3391821) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369155863667154984) (lf 7379562399781945344016) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8707854109071898083468) (lf 139650460008506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388489) (lf 9002893888271801679880) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 837756396002066460) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 679955) (lf 936823494854443016) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 9002803822876323872788) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1409359877) (lf 140204578889967) (lf 1098969576328642598) (lf 1409359877)) (node (lf 123705863954577) (lf 113260637044776) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 9371810767442782191646) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1728667) (lf 122606687076390) (lf 1728667) (lf 1728667))) (node (node (lf 2885902347) (lf 3326245) (lf 2885902347) (lf 2885902347)) (node (lf 10994736881380117200906) (lf 1144030862041055299) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668971721) (lf 1144026467081896012) (lf 128107668971721) (lf 128107668971721)) (node (lf 1597603) (lf 7674476113383164837896) (lf 1597603) (lf 1597603))) (node (node (lf 10035389090457605734408) (lf 3490135) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3959857203) (lf 123154966773776) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 8265060189303468556360) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 792721504743063564) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268893331) (lf 79169333821456) (lf 10268893331) (lf 10268893331)) (node (lf 466969) (lf 139646432772124) (lf 466969) (lf 466969)) (node (lf 9002984002601856041108) (lf 1004396184787566604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507191877809) (lf 1098968479770247204) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1044931877553029168) (lf 11074183301)) (node (lf 1351843) (lf 139649520787582) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 1409064) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911))) (node (node (lf 9887797112474035109892) (lf 3162419) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 97318390243469) (lf 8855121781696298680336) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 109963242962996) (lf 13893197963) (lf 13893197963)) (node (lf 16443613413) (lf 1098966279136378888) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674566190327676371080) (lf 3260771) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638579221) (lf 86871619387416) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192777) (lf 8855446073854818779212) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057627309) (lf 8707691942095406694412) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 101715094462613) (lf 878300893584719896) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228341811) (lf 954873077803057180) (lf 4228341811) (lf 4228341811)) (node (lf 1827015) (lf 1004396184921784334) (lf 1827015) (lf 1827015)) (node (lf 7852679219) (lf 97867272798258) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 1062950674377457720) (lf 10134610055)) (node (lf 1026915284114751620) (lf 12482797626) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 954868679756480552) (lf 6912811079) (lf 6912811079)) (node (lf 123709890896033) (lf 1004417078461595704) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 43431850270727) (lf 3440961) (lf 43431850270727) (lf 43431850270727)) (node (lf 11476983951) (lf 810727101253877776) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114897932) (lf 139650057355316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 7674638242969750470664) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 3441009) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852171285) (lf 7822284261949826400280) (lf 7852171285) (lf 7852171285)) (node (lf 114912724066449) (lf 139652204838996) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194347) (lf 1153035863346249742) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822190145161576584) (lf 98966985670684) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362559541) (lf 15033171996) (lf 4362559541) (lf 4362559541)) (node (lf 729113) (lf 1044957719029415956) (lf 729113) (lf 729113)) (node (lf 134706416615636) (lf 936856485370658884) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1597573) (lf 17114816699) (lf 7674674287159932289060) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 954870333990141982) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592305) (lf 7822230222052832739358) (lf 4362592305) (lf 4362592305)) (node (lf 1007643) (lf 1004396186398179364) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370117) (lf 3473693) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128485) (lf 13691805772) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 1144030862041055272) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990885) (lf 1062977070374420584) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3408207) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 105562780467216) (lf 12953460909) (lf 12953460909)) (node (lf 100948774286038799349235726) (lf 109964048269376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957033582792) (lf 9002947931467330224136) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 117110136283269) (lf 3383707) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228276263) (lf 10603446300) (lf 4228276263) (lf 4228276263)) (node (lf 1728659) (lf 1044957718224109576) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8707691946493453205524) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483134469) (lf 1153061708850118878) (lf 6789194546121779052586) (lf 2483134469)) (node (lf 123708011454617) (lf 123158389325864) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8265060166213724373022) (lf 581699) (lf 581699)) (node (lf 9224371956932425629850) (lf 1062972118746890278) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3309863) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 16107044899) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 15033794656) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852597349) (lf 7674485120582419595272) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059469) (lf 3490139) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816485367955) (lf 711652306021744664) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 8855365006862502707272) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 1044923083876270092) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671546503) (lf 900827137522073616) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 918833285130780700) (lf 3825639449) (lf 3825639449)) (node (lf 680007) (lf 116007872479244) (lf 680007) (lf 680007)) (node (lf 141303419347153) (lf 1098969579281874982) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1153029268558086192) (lf 1105927)) (node (lf 1351717) (lf 927840490224205876) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1008905279020367912) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 1004403883784994864) (lf 778271) (lf 778271))) (node (node (lf 95117487743109) (lf 3359031) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 810727101253779472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 42336231399437) (lf 112162266251316) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547813) (lf 6789140484234552836104) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252833928) (lf 3260777) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852171315) (lf 900803493189976088) (lf 7852171315) (lf 7852171315)) (node (lf 114912858317001) (lf 8855392031758801862734) (lf 114912858317001) (lf 114912858317001)) (node (lf 8855504637150434525356) (lf 1153035863212032012) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 88520954912905) (lf 918841536568459288) (lf 88520954912905) (lf 88520954912905)) (node (lf 8254873651) (lf 954875276826345500) (lf 8254873651) (lf 8254873651)) (node (lf 1630359) (lf 122605076463630) (lf 1630359) (lf 1630359)) (node (lf 16846348531) (lf 101165807681592) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13356032135) (lf 3440913) (lf 9003056044246666379320) (lf 13356032135)) (node (lf 2751782919) (lf 1008913531800387648) (lf 2751782919) (lf 2751782919)) (node (lf 15503794375) (lf 954873077803057192) (lf 15503794375) (lf 15503794375)) (node (lf 141302345375905) (lf 1071979319209607224) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 87420906365067) (lf 3547567) (lf 87420906365067) (lf 87420906365067)) (node (lf 96768433111182) (lf 927820693310341136) (lf 96768433111182) (lf 96768433111182)) (node (lf 130306155323589) (lf 109963645616186) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781927) (lf 7674647250169005228040) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 3178869) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 8855355973274968883224) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1004379691844468744) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 87970862841876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959660571) (lf 107215269134364) (lf 3959660571) (lf 3959660571)) (node (lf 1423172670513905692) (lf 17046683676) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 15101272265) (lf 122607358967856) (lf 15101272265) (lf 15101272265)) (node (lf 134705476960436) (lf 1098992669026058320) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 6789194543922755797030) (lf 1597575)) (node (lf 999887088878043286) (lf 10940039198) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115288670369) (lf 7084387480700872769566) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810635) (lf 1004417077119418404) (lf 1810635) (lf 1810635))) (node (node (lf 900799099506311300) (lf 3473695) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339370061833) (lf 13826023502) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 16107044904) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990887) (lf 1071986468652433516) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398543) (lf 3375445) (lf 44533509398543) (lf 44533509398543)) (node (lf 16174817457) (lf 8855337954478412857360) (lf 16174817457) (lf 16174817457)) (node (lf 131405666967695) (lf 8855365002464456196160) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 9003074032256896827400) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230218758660702340) (lf 3506559) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 105557411561500) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632900) (lf 140752454746120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 8781587009179482718228) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630814725) (lf 141304358772929) (lf 6789203556619568693296) (lf 4630814725)) (node (lf 1008911880453079192) (lf 1335336) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 8855392005370522796062) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 1004400584847409194) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624270987) (lf 3195179) (lf 13624270987) (lf 13624270987)) (node (lf 15772115115) (lf 17046683715) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 7822257255745224917044) (lf 1663051) (lf 1663051)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697043081) (lf 3408225) (lf 114908697043081) (lf 114908697043081)) (node (lf 837768498751226002) (lf 864774695634042904) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750412305) (lf 123158724870216) (lf 53331750412305) (lf 53331750412305)) (node (lf 13429734148749317144652) (lf 8560036924712169029644) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 31337759285257) (lf 9663963152) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 954865381221548060) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 1044957718492545036) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 93469226287146) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2617368583) (lf 3326211) (lf 9003056039848619868208) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 13087703092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311429) (lf 918836583665713192) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826975) (lf 1062972119417978928) (lf 1826975) (lf 1826975))) (node (node (lf 774698310208405636) (lf 3522871) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 1008885487810871312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132458639373) (lf 8265096207105371308084) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449944167) (lf 6494001586253917896712) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3195245) (lf 3422724115) (lf 3422724115)) (node (lf 3825639461) (lf 1143997876691861528) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573321) (lf 123159127523406) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856929871) (lf 792721504877281294) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 119309428007061) (lf 1080971123154092056) (lf 119309428007061) (lf 119309428007061)) (node (lf 102816351084699) (lf 954876376337989660) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 1071979316391034894) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 1071957877122252856) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13745036271621) (lf 3178773) (lf 1044942872669356094) (lf 13745036271621)) (node (lf 26940786663461) (lf 13087801408) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 954875276826345512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005126304) (lf 122609505796158) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 113809185431687) (lf 3342661) (lf 113809185431687) (lf 113809185431687)) (node (lf 130853696225422) (lf 9664004112) (lf 130853696225422) (lf 130853696225422)) (node (lf 121509793800333) (lf 113262180548666) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161893) (lf 9002839845076273135624) (lf 7584161893) (lf 7584161893))) (node (node (lf 46731190509573) (lf 3252619) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 8855392002071987912728) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966728) (lf 1004392885984198664) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718443) (lf 1071944682177413140) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579283) (lf 116559171977244) (lf 10671579283) (lf 10671579283)) (node (lf 4362592315) (lf 900806791724859422) (lf 4362592315) (lf 4362592315)) (node (lf 761939) (lf 14966587454) (lf 761939) (lf 761939)) (node (lf 7852597305) (lf 6494001601647080685604) (lf 7852597305) (lf 7852597305)))))))
set_option maxRecDepth 524288 in
private def p36698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf6477786cd1e221e54859895d109e22f42844b03849e014c36c827084d73c4c1a483d91dde093c88a826d04d63c34366804b1e223abc271879509c232ac5818c4d05ea1f0a89ecb231e2e3c4c1a483d91dde093c38e871f1e2a3ba41a2911504d63c340258eaf09c60bcc2708b02868b0d24127835706de3bdc760804f02ca09c434b82b306892c8e789834907b2093c36b826d04e2004c016804b00a6013c7578f0d1d8244ec591871f1dd20d5477b82b3223944ee7898eef22731e2c3ca909d1e2244de375871296473c4c35e84e1086a1b5c39f896110ae23ec226859906aa2c8c77b513584f2017c75b48b590ae22d2899c69110c2254a898c71f05551ca63a987270e5218da896c30f11f322c44c788c68a1f1f543f845098a120aac757871f05aa3c4a284c0ab05510f661ec88f91df6142476083610a1d44ae4c888be8a1f3c14895912d2262143a896c24b225944c61e8912c8a1f0f648988f1711f23bec12791330096143a899c5091d820f6489588f91df63abc20a82e3224a3ba2898c3d911f23bec12786d704da0dec897c3911ded44b61718ee8a2570f647718f0511f244a61ca8efaa24f216c46a5125841202ac1fb82a922472344470511f849e09ba886c7b91e312ec621d80530db211924b2c43b00a61b6423348739d5e3b0410488731e1923464c788bc90ff1cac3aa48739e26138c2708bb090db22cc432c99111a1142602783d911f23bec1278509070a3c5c287c26f0d9a1ffc7884509809e0f64127826a89c7143c30f850887b3093c16882cf05863c4c7578ee9223e443478686d904e2443478686d905a23c4c1678eaf05863ba488f80ab0e3e0d248918ec1224a3bdc1b9837b1e2e1aec77d8ec1006a0824055871f0496364c6c78d9110da213c45e82af07b60f642718741019e259449d887289c7082421d84d309c6136423284690c3217cc49985ad10ca191c49e866917dd21b601a8209087621b443f88e1019e0ff426984690b320ef40c45125806a082421d80ab04960f4c0af82af117a213c436887f019e061c269859908d1448e1a4871f04960dfc1bc8efb1dee0f4c15788bd109e23841d483f8a21b0b3c75782c31dd202ac1688f130e3e092c35e84e1221a448c77b83d3055e22f4427895d0e81448e01c843506f20dec7608f1704121674067844d10de44864bf88faa21b0b3c757803905a23c4c27086bd086a0b0c774911f01561c7c125824f04e21a5c36b8f170e8225744b0884f10ae22f447d82af089a0f341e9859d1dee4434760511f81561c7c125824f002600b40298263009e3c3476084350d7a138410480cf10da21bc4278857117a23ec157844d079a0f4c2ce8ef71e2e44763ea834491f3093c88a8f0d223a00b4025804f1d5e3b0447c826d06920dcc1c08ef71e2e09340af87cf0b3a08240c3911b10fd23e60278ec100963abc0168013086a093c34b86b30d9a1b4c36b82691e223c4c78b84e10b3a113447c88fb109e215c4a5886f223e3ba40558209019d447e17382e31e2a3b8c38e86df04921a443e783431ded447688a8f0d049e09ac137834906fe0dcc1c086b31d823bdc78b815f0b3a09343e787e912ee446e42788cf22330cd488bc3cf1e09445612780530db209ba889c97f1151444635f803b04c1443e39a80c1058144360b28344989b3b8c1458c4ca21721b447c80cf03021132581ceaf06063adc0a8811b16051d6e32385f10cf51d663ac86950eb54426125805f04f1441e43a9105932e2262594c6eb0e212c962de889d130e24aa591c7d506f61fd258fced906d63b0258dcb1b164a2c8c2a2852f16512c6e8828b23163e14cc58d5105a20a34c429a8d36a20b15342a08d2c964b154c2a3853b1a8d2c8e5918b250a722c62881c05b0dc609e2787c435007e11342248f0f091616747604f0f9e2e122c7875101818218da87fc7d50d921fba87bc809186710744c2898711dd19ce32c86750ce620c4318852297ff43dc5ff8705186543f64c490fb92e6242a87cc6590bee15e433d50f78e121c0c60447198f761c5e38c86930e2d43d632c85910be2176a76dc28b04fe3b6a879c6590ab2131c29250f18cb64322877c0b7058a037a254c4a9093a176a6dbcdb71b72176a876c5db0c6e1f5c35888150ff943ae1f590e99036206435850e7a162089425ec201005512de25e85c3096d439621d85a70daa11a2397c72f0e5a18da871c5fb03d943862fd81eea1bf24fc86ec9931241248e32185a10416248c86dc9871129436631f820b0cca435e4498993127d435626084e6a1a7133c29550d18cba176c4148636a19f196c23a84c70aae1492866c2b307d1432e32c855f219311d429450c788ea19642af8524a18b205c41a50c38c8e3102860c6590ad6192433c50bf898e141285ec2f307d142ee76f8eeb051e3bc285cc1c9216f22644cb8884a16b195c0fd881104260f9641181f19142251c4cf41e783e2171c0f343e387ca18d41f150b38e3e1cf2858c1b503fe0892857c6c90e2142b6185854d019604aa855c65703ea428a854c203043d429e1978398a14b17bc1d78804a147101484f50a18ca2177431d8666a13f06ac108509d9e2a3c4c3c78eeea13719442aa85e90cd5426631e86510a96425e2f48662817302d405c8636a12b092c1e882aaa12705941a15091848e0972847c04901c1) (ReplayFast.packedGroup 6 0x214612583d1082e4492427c7411e251f364cb89808e871c8478a46c1872a3b8a27ec20507cd13c6428800c89bf1f5478b43fd88463b2a1ecc18307ee06ec20983c4868b25e44c8895484df1ec478c426b8b321674786818988760576280846882b713f42788636806b214c78b803504de00b40258053009e3abc7868ec1041209ac1ec8eef1b26363c0ad834507f9056e2ce86c1086a239442b888111f625ec0c38189089611343f4815b02ba17b426f84d70f9a186449c868983921426431888e84df3c6434488711d8200d477d88531e2e09ac12786d304de09c416583731dd23bdc12583d30f9e057c19a850911a625fc460468990e23b0401a8efb10a63c5c13583d91dde3c4c35d88e315723c443ca868919722adc55d837304ca3bdc3e7815f197a233c427895d12ee1d0c136c7e909a609b265ec26b2231259e38e86df12cd2ae647188531e2e3c4c35d80351df60f6412786cd04e21c4c1b986dd0dd63bdc78a909d049a1f3c38e8ab912cf1cf4348895d131e252a471c8531e2e3c4c35d88711d8200d477d826b049e1e2c4718f110d9a1e9c1388f1506e61c7477b873d049a1f3c0af911b12b9238e4298f171d8200d477d826b07b23bbc34483731dee09343e7815f1e0a0f3c20b833507f244ec46746898df609ac581868890e300d477d826b049e0dfc58182710d9a3c44344c4b718b61c246674039999a1c2462c403590a63c5c1ec8eef083632f401c86d3006a1a2435b86c11e223c3488a8b0305963ba44718ec106f23bdc78c83930f6221c2471ceaf04d6442c89248719dc6216e378871284db16642ce84691e1901ce03985da806b00e43698cbd1d5e0f64777841b10a63c5c135824f04da259c471827105960de47748ec1049602ac104803507fa238447288e7109e215c42d88bd12f621c415680cf0d1e134c3f485990b3a3c34594c43b08d1259e01c8cbd1d5e0f64777841b10a63c5c135802d00a6013c7868ec1086a08242ce83fd11ca215c47d844b09021ffc7888f190f621c5a136c0390da60e7c429824f1dee259c471826d009e0e2a4b3c24d00720f64777841b04d60b2c89e8ee890e701dc2ed403980722c0c029843b07b23bbc20d88531e2e3c4c43989670d7632f4757826b1652134c234859922420de477b87cf0fd225ec42b88e5222d44862cc8ec1041200d41fe8bad11ca215c44083bf03112ca601c8b0307b23bbc20d88531e2e3c4c43989670d7632f4757826b16523bdc1bc8ec104120ff4473885b12c644e2594c3d91dde106c439896704d62ca44b1885b22852ca64298f171e261aec1ec91391ddd00e61ec8eef10a63c5c789887312ce1aec65e8eaf1e1a10d401c84e122821124240912110b6258c3a1878b0f2a42745948f10a2433c3465e8eaf1e26214c78b83d91dde106c439896704d64484760824f009e09c41bc8ef72287239c88bd11707f145064298f171e261aec1ec8eef11f6215c4b09139a2721d0a89fc96b12f944862708039086a1aec104859d07fa113489088e490e732f488a88e3009e21ca65ec3d91dde106c135824f0096238c1648ee90496259c1388cbd1d820de477b913d87a61424891d12307f144ee4c788e0997b012c47182d510a63c5c78989670d760b24774871f049632f42cc859d1e1a10ec23484d30e82257442788bd2216142265ec3d91dde106c02588e305aa214c78b8f1312ce1aec1648ee90e3e092c1358cbd05420a1c7888ee322761cf44ae8961109e215c45e8881055a000400483bf030944ee378878b0e2532f64298f171e261aec38f83d91dde44e45914cab89a60382591c73d061e31344af496784d60f6477786cd04ca3c441508c5a91c70f64777824f04de1b3478882a1189d214e4b386d707b22c8c16582c922763abc6558853056632f2429c26b07b23bbc1c2838106f63b0477d8ef7041200d420d815f07ee238c472885310ae2324440830f0756060a65eceaf1e2609ac5818f0d09c6138465e4cab8dae093c1e6913d04e2004c88e8caaa27b0dec655d1171ded31364c888c896471b5c127826d07020dec77d8ef707223c124b3c6d704d60f64777824f1dd2092c4b3826d04de0e141c0837b00963b0477d8ef71d5e106c1e9912492cf3ba412586d704d60f64777824f12ce3c4c89d871f05ba2c8c025850904e222f4460838507020dec42788571d823bec77b88c712ba234c0af841b06260cd4187811707261a1c1508ee30e7e3c4426986f101c2006413e4b239dd21b5c1ec824f07a60b7477b804b06f609c24b3cee90dae093c4b383cd07a63bdc1bd911d002609c24b3c2d51d5e3ba4125826b07b23bbc4b3838507023b0477d841b2249259e16a8eaf1dd2092c36b826b07b23bbc1278271009e3b048928345882e3c12135c24f069232ac62683cd04d60d14138801312ce3c5c591911d05963bdc1e98ee892cf0d24127834504e2013c4b3434599563134369834522163ba2135c349049e09b4369826aa2170f44782496786de3b02430c86112cd42ce4c788b09957092c7748349049e0d1436982cb04d90d16591826b068a3c5a626c349049e31343698271009e3b041b783551e2e143c77b4c4d86922c0c7868435049e3c4c5918f170d7644f413583451dd23134138802d0096013c7578ec10156138488588d1055d31365918f1704d60d147748f130d76)) (q (ReplayFast.packedGroup 6 0xd476c824706820cfc3ea815902ca3c5c76086c300760dc413088ab12d6220c0c181bb0789002e1bb8f1706ea3b0403b82550016059c1a380351db2091c361834900760984454897f12c200840098ecb028243bc06f80e11dd20b4c2cd426b8052004c01080351db2091c361803b04c222a44bf89611b2236542cc859d1e1a09b4774826b0da23c4c765871f028232ac3a0426d858a09b488786950e6611a427f863684d7167478685990052004c01a8ed90d8611a4135859b89a63c4c1fbc71f0e81059e00580351db2091c1bb8f170d860d241ba8ec100760984455896b110622a44bf886f12c222944c788bd04aa36446ca8eaf04121c6c771859b050a3c441a38013005205640b381870b32167478683f70d96119c25486ed0d610fde34a83f709a611a238dc07705d60b8c78a8f051b263ba22cdc3751d8200d476c824706ee3c5c361834900760984452898f116201dc2cd871b0dce0b9c78a471b806a3b6412382e52269166e01a8ed9048e166a1fbc71b006a3b6436180cf01563ba4395884e84db0b1416040cd8f1a4462031c0351db21b0c031400b80ee0d241ba8ec106ee3c5c01a8ed9048e1b0c01d8261115225fc4b08f190016018e3c587ad0f7209b2005c07706920dd476083771e2e00d476c82470d8600ec13088a912fe2584455896b12fa0fdc7888f1908420f240dd833b0fb61f2c3558697110621bc12a8d911b2a1fa42cc859d1e1a018c78988d91d5e08240c1800b0012033408b832b05be0b9c78a89678f1a259a46cc04d08ce11a42fd84ff097602e40fec4790055018e1ba8ec106ee3c5c01a8ed9048e1b0c1a4803b04c222ac4b5897d0f961a5c3f4859d1e1a018c88b8eae80c70dd476083771e2e00d476c82470d860d2401d8261115625ac4be87cb00ee220c34b86a5115225fc4b083f71e223c6421083c903761fa42ce8f0d0b321aac34f88e510de22944c788bd11620e7c196825504120fec0c1800903fa033c269875708d20b1c0078ee904fa0f6c1e88ee3050a018a1fbc69f0d2e1c4c01a8ed90d861e2c3d487b504db3c5488c8f1280ef095401a8ed9048e36446ca8eef04da09fc14b8ee31e221bc413e801b00ea01dc19f834706920dd41bb86970fb23b0478b803b0d86098445687151276120425488fd1e1a10d42ce844a80ef3bbc01a8ed904da09fc7718255052e3c44378827d00ea01dc00d82471b22365446c834306920dd41bb8ec11e2e00ec36183f704c1363e12380ad055223044bf88a904c1236634b87d90672176c1e385fb0e2909b613688d91dde09b41788f151e0a363c3c5909d0f223c4442dc6c710b5442e0568ab887fb0ff478c50e580360d1a84aceb7015a2ada46ccee911b222944c788bd156e02b475b82f51e2a3c146c9c7212129363e46c8417114e31341874ab7806a3b648858ab884db09b44c788a511b1238e0b281a091b300d476c82470e463c5c1bb88d91e261afc12d825d163e00b401f816511c63c3246cc2550faa0ddc01a8ed9048e057412c9093163d057636780351db200b401f803b006e3c347608eaf0876169c0ae4723848e1b0c1b6825a84db3b8c12a80351db2091c458826d06920dd41bb8ec11e2e439455b859b9dd2442c4bc4063806a3b64123803b04b222ac4b5897d0d86364c6c7911b055a1a2c347872304f21fa4031859b0732186446c89931269446e01a8ed90d86091c00380ab04f23abc34686e30fd23c442ce86c71e1a445e026826a956f00d476c824700760964454897f12c21b0c55b87310e56446a55bc0351db2091c777803b04b222a44bf886f114e264446491211d5e082488b8eb7017a0b0417082f31e0a3c5420b86e7061e09e43c880071e221b1c55b5121806a3b641238eef00760964455896b12fa22a44bf8961114e264446486c3016e0b041668f1322360bcc7828eb7082e017c1868279022e1a2c34687410fd2134c2ce80e1009a3c3288dcf131e2a427488cc71d0e79445e054811b0199439601a8ed9048e3bbc760803b07ee0962136ceef04aa09b419f83430faa3c5c01a8ed90d86091c1b6825b07ef22a44bf88e507ed3336159875492f322f445882ab05521a2c003827887ef0f34782841707f109b645e8eef04aa00d476c82470042004c014815902d20594760803b12f20fdc1a086970d4a1f2c3ed87d51e2e1b0c1b8825f115222ac4bf896b12c2220c4be8ccd058200d476c83710d864394789826d0e81439601a8ed906e200ec6c88d95059a3abc10481870b321674786815b08d1333601a8ed9048e22f4774910b05550fde1e680351db23b0401d824705563ba47828b1f082e096445388a9132225fc46488e5061a0fdc08b82091d5e0acc06f4979806a3b640b28ec1007622f44588ee31dde091c342868b04f2001c02f8eb712f20f347828b1f082e097c65ec8a912fe23941fc4ab9848e0aa24bcc1651d820084777825506821a5c3ea8f1712f23c4c01a8ed906e200d476c803b048e1a1412f88a912fe21bc453899111921c6c55b8ee922160aa255bc0351db200ec16082cd1e0a3abc1048417019e0c3c269878b0ea525e638f871d1dd20bcc78a49398be6176a47dc6c70e25238e2d381a0911f00d41a98ed8910301dc13e487180a24392431c34904a200d476c8b1f06a60db477b8f170faa424a42bc2f51d6d214e10382050055) (q (ReplayFast.packedGroup 6 0x1e2c17881419e22216c84e40a980ee0014777800b1dee00d476c82471152234c12f82971e221bc40a086c90e261ec40548f1286030014777800b1dee00d476c834d05260c3427a825e82833c5c36187cf02810b8e0028eef006a3b6416382e3119625fc454825f05260ff477d42e3858e01dc0028eef006a3b64186831304fe0a5c3c58ee31e221bc438986b30d8e1b2c84e8f0d05e200fc6c78ee8858f002c4478ef685631b2438940779e0a002c1e78ef6800b3c140058ef7079e002c77b80051e2e1f3c01a8ed90d860d6c12383df1dd2057477182e900ee3adc05682b1118225fc45488d30283050419a415d80163bdc1cb8f04800b00d476c815d000a1acc35f86b91e263c443da82e3058e21fa171cf0500163bdc1718eb705d2039a171c2e3006a3b640ae80050d723c4435f8f1301d2113418042e39e0a002c77b82eb01cd0576782800b1dee039c03bc2e305d61d0c77440059e0a002c77b80351db2091c00286dd072e0e447718efb05c60bac1748ee91e2a3adc1ee86df015a3c4415886c911821134389897f1e260c7c45480a8800b3c140058ef7006a3b640ae8f13000a254c47488c500ee3ba41efc00b1dee3c1417180e68283000c1304077848e0f7489840059e32001478887bd0d923c140058ef70e261bc4073400582ba3c4c01a8ed9048e050477d8077000a00fc01d86911e1a3b043e586d50706169c3fa41419e0a002c77b80351db2091c1a6814105363ba41ee9131019e096a09ac13501bd05760ae807780163bdc01a8ed906a63c141e7824704c222944c788bd00ee039e1cb8ee2815300d476c824707860d241c191111d81002e78280a91dc6002c89440a99e0a002c77d80a91dde106426f83df006a3b641498255048e039c77482ef05e23adc27f8eaf0a063c4c84e86bf061e13d412d44ff80163bec01a8ed901523bbc14984fe8a071cac05b82cd0581039e07388a5131e22f428182f52129140e6c98f1489ff046c073830d09eb313445344df80163bec78286c109be3ba417880351db202a477784df1dd2039c45389911192002c77d8f0508320a4c187878b1e2a42743c8872b1e221b1c66644df80163bec0548eef079a00d476c8293048e137c07388a5131e22f44bc82a91dc602b442b44df806a3b641e682471e2a1c8415588c112fe22a4073c00b1df600d476c80a91dde0a4c1af825e81c7038c00880e680ef0b8c03b8ee888d309543ec90e504f911363da885a87bf002c77d80351db20d941b38ec102d23c5a054c00b1df602a40a08ee882d309540b443d98daa1fc2054c00b1df602a40058efb006a3b641af824705d23adc78280ad082a0f4489182a8872b1c840b3425f806a3b64123825e855f017c12382af04f21a0c345825b019e059a157c247116222cc4c78991114a22fc12d868502cd097e12d872304b21afc78b815d1e2506162e185c50ce5060e4b588e682d305941be911c82cf02b415641598c8e16b20a0c2e301533b8c1ca8f0480ef00d476c824702cd018e36487f0801700d476c80631d5e00dc0ac815b1e2e1b0c00583cd04aa091c12f8261115222ac4bf896b11ca25f41fd820907b23b042cc837521261f2c3f4406381523c4c01a8ed902b2056c78b86c300160f3403b824700c60b14774825f02d202a4789807700c60b14774871f02b2097c01a8ed900160f34123800100760abc76088bd06ea263c47083f908260f0a031c159006a3b64031803b1d820dd412f8ca280c7056412f80351db205640ad8f170d86002c1e68077048e0984454897f12c223941fc84131e323b2c0318141065505a638f818304c1033e46888a4815300d476c815902b63c5c361800b079a01dc12380a9019e081c1ef8ee91e0a097c0b48261114a263c45e81679b26059c1544169806a3b64016803f006e3c34757850105a603920adc25506ee1f541a140a982b2002c1e6807704aa00d476c82470e4e1f6c1f083431dd23c141a4837506ee3b0478b803b0d86098445288ad131e24ec45e88fd1b263c543d2815b05a63abc05482a882b700d476c8f170d861d543ac86d10d8e134c7868f0f1e21033e0ac8077006a3b646c88d95030a134c0ad81691e1a3abc362803f0152033c01a8ed9007e1b1421a8159048e097c1ec82610b3222b422683f7927623f2067c0351db2091c067886f12fe22a412f8260815302ac0548ee905ca3ada1ecc2091d823b2c1ba81d9033906160058077030a0b1c1f4425f84aa00d476c834906da137c1a14185830a1cac0ac807704aa00d476c824705c60b9c1728ee31e2a3adc373805f221a1d5c34b86b30da21b1c1a18f0d1e220d2401f828504be09e485988a4830b0fa40054183914a263c45e82aa82d313d4281863682b300d40b28ec100160cf419b8159002600841e68077163e05a47898183030a3c5c135c6cf0fe1061601a8ed90076091c3618261115222ac4bf896b11ca220c1ec418384123b2c757814105a6037a0b4c165006a2c7c76080130042002c1e680771db2091c35f9111115225fc4b088e507f608247658eaf028243bc0708ee909a60fda0b3c0ad1e2a0bb475b400b80ee060c03b80351db2002c12a83410faa3c5c19f81651d820dc412386c300760984455896b110605a40ac8167078a08240dd8eaf04d60612136cc5318a20fc45cd418388423c620b3c00b04aa) (ReplayFast.packedGroup 6 0x197c23a8563119d46661d68808a32f031427551958cbe188c10f519382560a7c09450c98cbe43228c8c0d90055432608990c88b43162c2d0518f82ee190c3f384fea31b196433e8679231715f411d51898c8605e427f51498cae45228c3c3bb083946168b5812d230724244c38876a30311b424c5167922a21d28abc64522ad25be3ce8985130e25ba44cc899132e260440443a5874a0c1c20e515188120eec32b81a70bde459c8a8485d801a24ec42e517f8c7e07d4666c657199945f60d381c4a22b445425b5179864245e28bdc09922f315ec0aa51778102072284fc6570822427a470c47511c145d62fd809902ae055405980e5009a012425a88f78bae07a243ec8f710f924564cb8914a2e7101c8384b058dd61e220e5c307060a2c120e0c1cb0b6a0702163c65904560b1a8b8c53f0c7e1944260916d10ea21e44cb8973122a250c28b85b30cc945be2c585e103021f9c32185a28b5316442d4516d819614d4095425f8b22097a8b5c7090bd60214236853b093125c64b98970a2d306a458f502188be0152776ceed20420a0c80550a98406197c8548d91044942f6475841ca177178c85e42a5a0460a9485d5167932e23ac4c08885083a202415181c8a2cb1584878516383520e6c14881c88b5b16442d651618f0e432a8afc811229f103c1f2c65507c9436e2f7914e91131914065888921b6082a8aed1431009456e0cb818f005545663818498a2af032c1055155863e10a28a9c4c70c6d454644c89950422185c411514f838a050440248939126264c4c143e587ca08428a6c5f503d5452e310862307cd452610883fd87fa10728a3c09921c1451632c88411e25450e86e8982a283024c047802aa27b0ca4218513b8fce201289cc7cd0731235e4cb88d6a26b1dfc890512f88163fb2894c8050f9b1f3446b51258eae2602891c46d124f265c49385bca2431fe43fd86b0a23b0cb41cc511b8eb6107288cc6170e81445e3ef8804a21f19642bb85f70cf123d647b88f4a21b267448dc973123543be2ba850aa1cb020c0e450bd82f20712853c0e3213b032c79d50958782079a78cc3a3214d3c5e1e084309e2b179c31f86668feb1944408840d0fe93c4e2be867e9e1f42f446a4f0d8ef221322d6c1950b593c162f58efb8e062022331c5e50a9e198a777c5950c6d3ba62b485289dc719242b886789d83020c0e14eb78bca15443324ea78c7e1cca6c8c1010489363e3ae82fc90df23ac4798997128e22644a2886f042105662c88158999b1ccc0d389490422228e47b88a2997b19242b9867a99572274626c39911b7261c46d4b1f8c7e17a43998ab9838a2ade4a0897d930e22224bdc5bd110a265c4934979865a0f9a4a9c8eb11e6265c4a38899128a084430286669243265c46b839886030c044ca490792fe25ea47ec65f2151239e32f82c691c31ddc29148df8cba087c31a8832909f213c44c48d9902a204c35848d58cba205c41c48cf82061492462c5910c9616b2461c5910b5916a622785a88e3706ac38d48bf9fae106c7e248bd8b2216a2458c947128922a60b2833e91431134443488fa16e0712440c1a70e3521fe32e8779106d02960db84790bb5028e051800f014921be2da866690c71dfc3c186b08ee31de4418476d8eda1dc435848578caa1fd2427c99712791fd6333893d132e1ed64ca88228f5b080407b821c89ff178c2c584fe8f4b23dc46f475b928a251c4794759927a1d5e4cb89948e87195420388228ce7060433947418caa1044411473f857e1ac2399c5e90ccd1c9e23a84ba8e37195c20081fb04211be606580831d4d1b0624d868f92421a364c989068ce7190c2cdc58b0bba168c86f90a089ff168c0e284f59242264c44344df928e2282226c993112510664a2894713150ff644c8301932e23aa171c899132e2242163c1b1215109be32c875a84c3080410f425d807e097212fc64b089e16aa0aec3bd0bde0722054c6f90dee176a03bc2510df22202002c077000a3bbc782800b1dee00d476c8247058e057477180a91e220a5c12f88a5114e263c4c888bd119e2324130833500122ae477482f11e2a1e4420b830e84c30b1c0028eef006a3b640548f11052e097c4538991119222944c78969117a057477180771e0a091c347868d05563ba41788f150f221d9c203830e81530b1c01a8ed9048e0c0405486b30d96098401f8f0c81530b1c18082e31df601dc1378ec10152002c77b80351db2091c20c83350006098436286c31e1a3c5c1c183fc8833002c77b87cb0f9e3c5c1c187f08153001477780a9058e0c0412f830902ba3b8c08b80351db2091c46a896b12c6230c20c868504c200b40008037156e3abc77480b701be0bc41668f150e3a3c4a20cc15d1dc602a408b8077000a3bbc01a8ed9048e0aac77482ef1d6e046c7578049016e037c07082cd09a63c4c1efc6bf0e7d09be163830102ba3b8c37880351db2091c8888f1304de1c4a180c2c71e0a0014777841700ee32f2171cf05001644ba0a0c98b01cf251c44640a9800a3bbc782841700ee00147778f0500163bdc01a8ed9048e02a475b83971dc60bd41778f151dd21c8415588bf132223241868313052e1e2c0a040a99e0a002c77b80e705c60c0477d8f1907be25fc43180a887fb1b542d387f687bf01dc0028eef006a3b6446088cb22160c341898ee9052e)))) (q (q (ReplayFast.packedGroup 6 0x2082918c617104548be15e83e8a45b44143ab9119a232427a4c9c5f11325144e289812892ab252c4aa49018b1612ec25b846b0882240486e859e828348640a0921ea457080c112522980420662913c5091341489634f87ee931f227448c898ea42348640a090a48e8310449088740a44716ec3ff81c8a443204441151af8fbe46ba290c72f0a42134290fc3af1011487623a8524a437132c283521983520ebc0e4521788da145a498c93112a948560238462a4271c0c4005211933e137c10a520f820a149a906c10502a9482e0d381f5041d48263bd8526a40f437c2cf52058c7e199c0fa893d220a083a171c2e3041d480e3ac8666a403437449f8666a3ff110c2d084e523fb244c49251eb8c761f9c8f551fb8b42437449f8664928b190422189450b41186630c899ea2b311b48ac51f9836a00aa8fbc6330a5547d62f4866aa3e7211434051f18daa11923fbc4c70a451fce3fb86970fe547be2608516a3db185428b51eb8cca437c2d151e9836a05aa347c68f092947962d88bb1071d47861eb88e89dd319140bc90bb08863ba28eec85d126546162448926a2c71b2c232478d8f1a1452898c7310581440e0e4897d2205444620c866aa207250433550e7a20a24f433550d98982145285ac63f23c93c5602884649dd313d42d048678ec614520b8c6cb08c100be0178171011613c627888669db711d42594eb78756477258fc043008e16aa036c06d0bb5265e3ef816d0b5d264e323867893230eac8b1498f8ca647824c3c53b230926163288b1e92a719444a9486f8ca221ba4bfc65f21cd248e2c5892292e7194486c490b8bf6242a2cdc63b0b3525ae2f387f492d3103c85a48e18ac223824afc65b1dd1256e3288eb684bb1b1412e49518ca23c52052c65f0149033635a80cc82cf09240b3494f85123b6a4a6c2912205092e1259130928f091c88842138cae084a335c6510cd50cd6126833484f3092413c42ad84960ab2154c24b05510aae12582aa889310d4224444b886a112a2d2c58b0b49096e123825a8a2f194c28b45a38b16168a2cfc58b0b3d19a632886689047195441142178cae085a107c657041d085632b82149043195441048278caa209a28ec6530a39146e329851a8a2b194c28a45198ca6146212cc24704b118664a386189207251c481487b928e21ea42ac97f10a921a64bf88689263264449844f1932213c2453c991114d252e4c8895e922725cc489487992e621e245dc973117524a64c38928925f261c4c2492d932624b2487c993121d23a64cb892e90bf23a442f493b91d2256a47fc8e911fd11ce49d847290d724ec435488392d6220a49ac98f126924de4c789688d23253c348493592961a42499c9510d2124c64a686908c3324dc30c492f92661862496c9350c3116f649685bc925724c42de4929925616f2481c92f0b79240649485bc88e72404239485f920611ca006c85f0019216642c800c90ab2154006514f902207ec8a746638ca2198a8f3c1ab0423195c10851e58bd2199632886648b5317cc32585a8a35706c410f48258caa2092851c657214532f632c8cbca28b17ec8d550c98ac24322130c65f04c122a611c91448def095445444698dee11a21cac24b0729431632e90c4a1a7196c8694273849e09ca138c24f04e1118621d846088cf10ec23347dd8b2a1f720b5c59702d509f6128827c8cff196433f467d8cb219f233dc6590cf519e632c86788b6316442d845ab8b2216aa2d7c5910b5d134621f84d088c710ec2314ef7816a423a232c43b08c9149632d85248d031964340447f887a11fa160c2530581149e32d85268a47196c29145298cb614a2295c65b0a5520e632e88389063197441848358cba20d276cc0351db1002e0058ef6868f09541a3434384aa0d0a19fc255067d0d0612a8340a127095484942238cbe088a10ec65f0439087e32f821e8443197c11048338cba20ca41bc65d106d47262fb91c88a07094c28150c18bee4302858c65f2161478e0d781e8844b197c11251e1841e185428b51df88ea158c25d51dd8352425e2f4865103922adc84b51db83521a262f4868921414766263850a8d131a244a451d78082026a8eac1470145474e34f8712a3a306a41ce51cf8dda1c528e6c65b08ea176a3d6c65f0f59472e03d8441096913fe0d484fea3931964324856b0cf545a632883ab22d1471e184879a9dc71964771468d88da435424a868d121d471632e88171065251634784928e6719443998945128e262c8e04ea78ca23a9a24bc087092d470e8a1880681ef03dc07d802aa38317bc1df87091011199e3288666921715ec04c81e90bae12ea446c3ad1009125e2c885ef077e1c248df88090b7626244c58973128e242c4468497038211040b685aaa37f17bc1df80870e1246f60e491bb828220228dcc22b03d546de32b81a7042146d62a7879aa36705b40e051b1860210728d7c16d118546b62da90f69213261c48451ab8362089c04c81e8a1931dec86451a9901226043dac9970caa1ed28d3c65d0ef220d23b8c65d0ee1234e4bf88d2a34b10644044995910a265c4ca91a0a347064487151a190221954206882290af18fc40881f7081e215c2da83e4a33f032c79a519d844e06c432f83210202055410e808f012607fc25e519b8362197c311810104393c4e32c822f1e2546160429184919f) (ReplayFast.packedGroup 6 0x20d2239c55126bd017630684c10986249c499805d08e54ec62f48666a75f1c2c49d88aea75b08b49bb53ab8c6214129d4c20304414e9e2e385d709714b9697291e6a74b429420c8ea6a747069c99040ff88fa03fc292533580260d0a42fc6e110bd1e968d087a526694e861798224a73f4684621539d83fe06d410f52018c76480247fc8ff08914e6e13a839ca73315ec0ab51e983fe47a29cbc40b03563c640fd88dd09be085a9cac1b511f92566385808b10d625629c9c51f0b094e460d48984a71f0104070538d898214629c5c7df21b548d62f09234a54b4a9444e53639e324d8c938538985660f8a9c3c63110694e163b18824a70708141a151ff8fb60d0a8fcc1b723f1219e2a284c108da219a3c6c54509821e348ff5381820208829b6c64926d94dfe0bc85e326fb07d4447537b8bc217ac5b95379907e4dca9bbc10104454dce9b9867d0b8a171c46f4903920620229bac5f70af212ea9b9c6230c42492c41951238ca6448a9b8c7790f814cde3249336a38717dc2bc86808b4717848e185a2a6df07d48db536d8ae619fa9b5c5f70aee1a029b4c5ef010648629b3c113044145768ae859e9e3306ac78c536589a218da9b1c4df11b93c662058f18a49f11b492753598bce4d62447c1a7111e46da9b0c05116514d7e0419096a6bb4494404524f8106493a9adc6030ccd4d662f085ef16f912be25784a10bb51bbe37786ed0bb54d5e48784eaa6873e9c9a15325a64a19927d3c3571f4d2ae655c9098a6ab06a40e25343a6863f4a9a9cc41082235ba9a8c5e1269f19043f3925aa69b110c2d0534b8fce2c229a4c805268f10643324eb581e23ad29a2c0ad05514d0e1a98fae9f4f0db47d353418aca19fa99fc6050c060f9299ec2b305ad4cee15983ea8f4b1e944d053398352436a99bc5710cfd4cd62068f18a66717dc33e53318fce2e02997d0a5265b44948d0512b8e3a1e3c5914c4d989a266a7afd12b11913ad67918eb502423d7a995c5550cd14ca62f38972a60b4c1465a52f3a5e612ca993c17713094c260bb92faa60b2d84653930504622ecc98493271971457e0d381f522bd4c9e65393272626304a993c84118264c9c9318885220a49c46525327a5d632ea992c7b51279437e86f916e83470efc04081c0833b068c009819ca647152c0658972a64305e44c2531f8226433a98ec1a9075e261298dc4510e961412982d30517654c661d78179130a32da984d30919694c3e85b9270a613329c5d9930f26114c5e41f8cbaa62b177c8ff530f96c208c411c8b0718264c3c989d263262342dc84f530f8bc607d40d38cbb075e498c44280e7220a262c107880901d203c43818cb10f0e432c654530d82ee0edc4c2530b817a00aa984cbb3260a32d2983c1130a554c1665b90a1128225f49318b60a6070fcc65253018aca1dec3e352ff9082455297ec61f0cf14bee1d081c4a2ef0efc8bb52f9a45a24f297bc39911ae221297ac55b0a4d4bce0238b28a5e310fc31b52ef907a21fa976c83d25d71de4862412d810a04b2974c63b0cc94b9e3bb8522a5cb213c85041f183e22092971c787106d4b868829270a5bf176411252dd81061c0c0a052dba1424b6620581fb127a44148f342a7877e1c141848081054d4b5e46e88db09be4b564cd911890bf217c00652d38102313a968c081077e425a967c78719614b3649983f708914b2e40b83e6a4df03c49378518a59303c409452c781e2083a92cc32d04ea0e6a82bc1fb24b13e463828c4e9d6f020475b48ff91fe22ba3c0d0570b3a3e423bec7810efa1ac2403c3a3100d4b1638185eb0caa130423687630a2a246448d92a3133a183c410509f83ea427a961c5eb08da194c0fa80f10a36246448e92a3114616e410752c183ea084295fc47f0bb54af60d5914ea57703c490b52b98b3e450c40052b791d22432951c92f121224a44048499034a0e7c95152b5923a228c10949039206262a959c92913354ac6882891524eb49d410752afa2da1e3c27550af8d9242bc956c69f0fe13d6e0658f5aa557228c4c650d7a1ae199a954c8b10ccd1f4e3e987f0a54f0e8c40252a5925e2012951c07b03dd4a8623a8522a53f23143ef8800a53b24bc400529b898223a294cc5c50bb207a294bc04d08c54a56319850aa52711b486c51fb8c7617742a1844323f5480690085a2a523119c368850aa51f0894946c107021a00aa945c70923314a262ad84c724114a1e26284c323b942fe2ad90bea50b1c2440052838e12313a940c77b12bd49fe4278664a4fb146c08e879aa4f71b6459450ff870e43fc1c752798bb207ba93bc1b103dd49d62dd8516a4e714c486c5271881607ec8f3526f8c2a083a936c4b508821682935c75d107149a6226820aa4cf2adc85a52658baa14aa91bc0cb246d498e0d483af2175498622084e6a4bf246c4ce88248d83110c32086c10b4149760788968a4b745742d15259881e46da92bc04d08c949563ed9092a4a719540d48903133e2082928c515221a2082927c1a701e2070c926c97d131d492e2ec821ea49311b4078898f12121262923c16d0b55488e2f687df0b62110424d92230929233642e88cca22f445c461524580ce0272921c09d2483006c0cc523f9236227a91ec3b7100948ee3b18820a473011c02084e2a46f1914226890f041618542735235a2de1f9c8ae52338c26)) (q (ReplayFast.packedGroup 6 0x300c573814301b604cc6008a0b8a6237624d7c659193503b6075803d072603b44b488cd83f6196c32e8659193a323c29f88cd127a44141e88212919b197432c8c9d10ab179c33543158bba4ba2076c6290c4e197407683e918d103b632c8c9b0822319c32d86290c4e186c2e083eb06f20dec4618c8d192a14fc0d585dd25d2213c10a40eb807a36a4314862701d604f407690cd01de0c541c9c65f18150c5632d865d0cb203c46478c8910ae2e92077c65b0cbe2fec0788c6081db0b5432c865f01de0902075c03d015a0b540758413062a045c6fa830d0e3e231c46880ed05510c5601e80eb082602b416a826501de04746cc871f055a2344463830f0f161e3c3ca8d9b226e365a077c413015a18a43138df5219a1c7c57880ed87a23a12075c65d0cb2211c63a84171d1100f66d48e3d1ebe00f46c180eb1b9e0474a16823315fd03ae32d86590ba6197c2e081330166045403882411c520f0472081ed06f20e4c71f403d9ebe0b5472582630cb6196432f813d03ae090418a80d5007a50a46e7403d8cb6197c01e80eb15ce03cc57b40eb8cb6197c07580ed180500f62098de50cb6196432f861b0b82233404f805700d638a412489ad023e391c2c384f90f1639142d5830f086a00f446580ef10aa2e940b98c86935b18a4313865d0cb22c0457d8ad50c7e43344b58af0919b379432d865f0b82097c5058ae7135e2bdc56a89ad15f203d40b9817f119a0c32505c65b0cbe047c723856d0962129c7248e450f2a10d401e80ef19150c5609e80e11a8e029c6e783151c8e047c57a43158cb2197c12084131bca196c30d85c10b0a507c3c58e450b5610d401e8a0b01de2b9c56a89ad062a2be407a942e9417196c32e86590cbe323c60192f9191103be07880ef14162e34602830f285f05cc466542d9c8650ae20b8c74a853019c08a4af58cb6196457d8af70a622bd27afc65b0cb2197c11e814301b6391c64d8c8d0a62320a71ec2c31c7a0b3c6d742c385860b246d84e0d878207aa6fcc5cf0ba2174c2e08db69beb3d7c1864da984ca36a416482d5059e37d47048df7285237ec20d8df91c1638343c58795226e381a706cdf71bf6106c38f942a9bf31c7c3c7830f118e2324468894b05560f4c6fc837b1c1a1aec39e542b861e231c46882ab07a237faa14cdf50c52189c1b98df907d6509e1e98c66a847508c7398e57052e386aa12c5f90cf9508ea118e5d05363862a11c29305423882a10c297053a3baa848c031212100de01b9090a83f129c5d84f5f9ebe0ab2a0ec05f0dc623e618888f904f1506ea0d8f9306d64042a0dc35506a63e1aa0cc5f9046a32f2873c0f10a7e439c109541788da14dc28b5381845a4e02a0ac31d0466109a9efc7d50685351e020813127bd34c6a0a8d310a6e351a696c5491a5934be29985391a5d34b629e854f1a59505629885431a6d1dce3b9847b0a45504e32584c70ab61d2c22d8504a82311ac3ae852aa81f12b4365804708cd4b2629a92c8a81b2ca425a540b8a6e199205dc163017600aaa04c5e50cd5259e35a8966a80f1d8c92f8866812717d4049819303d1501602386cb095a119263cc7050e0631e254cc347071926ee5198a1713762a1ca028a9893b3272c4e489d913aa269ca02c0f1130d3b7e4b889429dab17542e284b90966051c2c24bd397a61c145d04ed397561c0c5d04c5598b21c0c62a4b7796ee0a5c14582a31da52dde5bb829d050a3b7a5bbcb771da9500e00980e0a803010c05053ff871e05941a353f98ff609f43bf93f8a7fb1e7c47d40e5804a005c07253fb83ae026a9fcc01d003e44829fbc6d3223d2a6e5598a890a722a6a9fac87d12914fce114821ea7e3032c09753ef875a0da281fc5590cf140de93f820e87bb40fc82183dd206d3f061ee8fc0a68f4d1c4044b7785223ffa1b4c5e70e0a4694333436781724d7c06f436596ee0d9480983691f090d961b383651f292dde8328f9306e240422d1c7050b452b3e32385f10cf91bb637687fc95932b242a5855516ed2b26567854915914fb62f38666a7d714643008664a7d320d441b87fb11b14f9e31e8664a7cb18f42a48664a7c7038c79d53e1809a4f7e05980e0a7bb02dc07053db8bd21544041866b156e4862498c9310e154f6602780530b554f5e34d80150d5a06643f888c2a7ab1f7c9d2533f88aa12e297cc1ab0bce104499f91afa5f2199a888c92f12fa46ba77dc5e70a9e444477d53398be616a412f87df02da4ce2126c249049a0e6a9abd357127d4f4e12a825307c629429e8c89f1236227432b80f108da24a43068516a79f1e1c86252699136032c3229268a79b17bc0e252dd8bde4b728d7c5ef235e42929e5c6130a2946be8d781c4a79317c432393c50faa424c9e353c3917a4f0c46153c78fe21b542d553c5918622f40b293c380a206629e0c6210c460fa288bc5ef24e207ec44e888f125e05b488b53bf85660b620f8c41103e2427a9dec805224a20829ddc779106e20d42e287fb0c4216ac46186d511b14ee600780e09b17194c0d485ef08da020c9b48d8b12f54ede267802aa76b14a429385d70c6608929d9c5f304bd3d0e1048f42a6bf012402685aa81ef4e7407b45bd923616f292ac3e924aa0f8a07bc0f7097b4e741118221036e12f2933d121106d03e607c80fd005544d693390ba92672364261c833226a) (q (ReplayFast.packedGroup 6 0x3722004c187007e1b1439c8683014e12043438008814f02c422482cf0f2602bc27d80db014d0b3e058865b0cb20c4408b80cf014e14ec2a88d5d0e9e3512067c65b0cb213ec2c040a78cb6197c05340b18cb6196432f84d3015e0c4408b85810162029e7238d950e420e541568dd9014e50a2058c65b0cb2152c29a85471a6902be32d86590cbe1e2c3c9857f1c8e36543908395055a3764053802d826250a2004c1870902112c224858b0c82134c327802d0e420e5415582ad016202bc004879309d624341ed88e88013193c188800909d6243448a88e910221dac3b386e50a2d00b66c18e490962391c3c983110013152c167400180060d2402685010da2119424080cf0d0e0002001c34904b2000c12d40018da201342808465005a1c840c483490cb2197c45288ab11a2220c15680a70002002438f819501c2045c186831108261e4c11f8e07280a12946ca40cf86921204343802d0e4200c42d380cf04b100b6724868500591a1e35c87910dbe4ebc12d45a789020d240188259115a22bc435893b0b4e1ae43c886df0e15169e2d38e490d0b12947238793024e0c422d3c481009a0ab405380070116045c07041879c8a364c73d4009809a14040c484650b320024016cd83095a3922004c2ab055a029c004818701c2045c1f8830c80071b0c35c86c50d0e1a143598349005a000400180310076169c15688c111a61da46f68e8d06fa399c1e983348ed31404232871f10e23a6ca028d9c8e3f35ec2568dee8d07091c46588c72226234412e825904b60004018803b0d661a1435c86c30d7e0b1416682ad0b4f39146f28e4f0a02169c9b042c5916a3a5a0dfc0ad01d60d240df878b0d06232c8898259058a096a341c65d0cb20c3c6e38413108d0b163618dc50d7236fc3628dbb006200ec6bb88491b4502b62e785d10ba6170446688f9015a0b146db40ad869203ac47c8683114a234446687691c8602b41578dd705da3a1a056c94b015a0ab438f8df905a63a123b4c683114a234485987690e420e54156800701da252e6eb82e91c5d23e672c88cd8c52189c86688cd0cba197c206840b1819233632e865f17f610446344683848e097412c825b006200ec35c86c30d7e1a0c45a82d31b7635dc6d188491b8922d66cc8df11d423a2c424c5a7281d1da618d83170cba19644248e508e93017c13c46839d2e0b4c6df45118dd6196c32e87250f3e1e22161c8b504f103b6373827881d703b4075803d1c2e18a431390cd0cba31a41e88e1c81db00f407580ed1c2d0aa63a486b081db189c31490cd0cbe38741e8841117f503ae01e8dab059a0b147118e19056e03ac07684171c3903b61668e231c420b1470c8795061e232c46488b5129603b40668e2481db0bcc1788dcb1c2a017c371827881d703ac70a82f105de389470e8dcb0e3a1e3c20b830f1c4e231c49b80ed0ed2144470f87bb01df197432c884281db1a0c59140eb8cb619740768dcb01d6389437587890f4e389a075c78f0dce03aa076c0b70cb6197c1798e1d1c4a105c3c786e7061e232c45a827900ae016c08a81311afd03ae32d865900be23e408b811d023e35fc70f84b10b0e1eec713403d8cba197c01e82c901d603b4606840b1b7103b601e82c905860b2c6e080eb0552197c15b80ef1b8e03b44d68dbf119a1e543d58c08935b196c32e865f0f7630243c78b051b8503b632d865f1806189430d80ec919b370c6df86b51b72100c89540ef8b9e17442e985c101dd0aa62e785d10cba19642e9865f0b82327460380ef881e36da075c03d05920acc07540ed9b7a142c2988c0081d71974634865f17f610446dc403d9b5218a4313865f007a36bc076807b01de05b41bc81d707d636cc07583d317f62d4c0d385e90386221c2268b9d028b07d431f820a81df00f40768daf1b52173c2e886590ba6197c2e080ef0826051411e8117064604e46d88da1015a0c3446388d105520f446db41459b5200f4076861b01de098c32d86250cb208cc0a28dbd119a0b7419285850b0e129c28648cd837e1edc6e341bf8cba19644218dc6828b03bc32d8145062e36c416e8147037e0b3c29f854b18f90b3e32d8659191214d4640425f8a7e155464541bf8a5a196c31286590c3617043a7825f0a0e503c6df8799193214fc64541478cb6196457b8afb15ea14f43a78afc828b14b432d86250c36027c0338da1028a36c416883250a162c6a0a2c11f135903be32d86590cbe08fc12081e10132051c0a28db51b7a36c420d8c7118da14dc63540ed807a36bc314862701da0faca138db281db35dc2e985c106f20dcc6d181ed01da36d2075cdaf0c52189c32c83eb135e36ca01ecda90c52189c32c82cf007a03ac07788cd037e0fac72989af87a63192466c65f0cb2301c32d8c89027a2bec0788dd1016650a2077c2cf01d600f46d4865b0cbe233407781bf027a302c57f80f1191903be32d86290c4e0fac72983d301de3184578814301b6396c2988c5e837f36142e985c106f20dcc0df48cd859e03ac01e8da914162c045d289af0cba23346344ba58c52189c8664b018cb6197c601853f025621d443c891512862b9e334866b0c022c024d7c4111cb106fe72b81ed1bce03b60df8b5c81d736a407580ed135e282e50592f915cd2c062d985169417196c32e8c8f1602050c06d813314163212573c65b0cbe) (ReplayFast.packedGroup 6 0x60e72c8e631cbe398435d871d0e7a25744b1893703061d9c20683f884b309f412c83951cae38ac1478e5c84b3196c31285cf0cbe186c2e087a70f761c5417c82ff056a0b2408a850b027250320c3c6270c4a03b63b78736807b00f432c865d04b100f601e8e59059e00f400086270ba20f5412880ed03c2061c6c686f1052a09f470e801f00e209941b983810e261f7435882b70ede0bf21eac2cf007a000471782891b1a078407642cf800200f41ea8e591cd20a1c14f82ce87bf39ac1438e3087b737341438dd487ab0e4c72c4395872a38b41458e72872b0a1c1508e34872739a41508e82828f051c6fb427b8d4209ec01543119c32361414e8e5c861f1bc413e40a780d6019c17d403d8c52189c866803c811b18a4312813d011900f632e865f014e001e01e8007185d0c361868e571c320a04715430d861a38541498e2c861b0a1c13f8e1a859f38bc6c686f1058b01ac13e42ab9bd20a1c6f1425b9d320a8473b4259908e384a121c1a7237906fe1518d7e828f37cc1438dfa81df051c0778d96830f36341518e82828f0a8c14f8e72827f04fc7158d850506386209fc13f04fe0a246bf413f9b020a5470a40ef85420a8c6c440ed8cb2197c11f40eb8086027a067cdb5050e36b2000c8cd0c4e18a486680010726197432c80eb01da033c64e92db18d103b663192bd192d03ae32e8659019e2ebc64e917f04122d7c0ca8dea819f196495e92f918c9030e30d85c106f20dec46140b1927a02be1ea91e0815b179468940a7880e197432f83ff080a3092046c13922820ad4061403d8822103460f40318cb2197c18c82408013016c0764007881633ca001c8a711920c42000c0eb007a0d2405683030002000c0188259114a229c85988d11192001c00482e11b8614440588dbe801300f407580ad0002000c1a4803104b2229485988d1114e232400382cd0011015e32e86591095002632e865900120c3418884130f1602344258ea480130474093800905e63a1c20b830f0f1603bc75240098cba19646ef8dd9011a0c3c2098de10f56212a003c303048e0b6416b80a7015e033c2888009000e04746ed894d1b99001e39285110cb6197432c83110f161e2436e8007129a1e6471984fb1be6050c2c240098a2201ec32d85cf0cb2170400483110f16015c06d8133026e12ec7018d2d1a5e322202bc14700ad002608b812700ae1e2c3d18009061d015e32f865b0166045402b87250cba19643c486dd04f238cc27d9392819f38e402d82790d1604fc15540af8cb6197c05780b300e2045408b82f5061a105c74340af815e061c6ef40af8cb6197439286f50f121e2c3d18311023a049c6ec40a79c9a1444724894d1c520bd47218dcf082e04741864003800202b418180eb007a0d2405382d905ae000c7268d9b019e00b46ef82af1c7201040578e990d72096c45288d1030f442c09fc3d11d0d02be035809f09623a4c08f8146805b196c32f802c8007196c32f8511000639246cb80af005a376a057c511055e38d40c38e83118e0f44468910a80071ae412d88a5114e234446480af1b06000c6bc910b07a23632001c65900061e2c3cc800509f604dc9c9400380060c3a057c6b904b6229c464865b0cbe061c09f80af005b02cc01640af8d72096c45388c9015e06fc187413f8cb6196427d87a3027e1612057c6b904b6229c46480af062206fe3cc8e471bb20abc71941878e4a196c32e82f50dea1e243c587a3061e0c44057c117015d029e00080eb0692029c1668dc30a2236fc35c825b114a42cc058c0b105e236b2058c6e304f2017c1798da0814f0004056830301d600f41a482e10162229c4648349014e045c18880b1114a42cc0468d9b019f04f470540a78692196c32c80a7061e1e2c05888a5216602346cd8e9f0f2a1e5c74c8e930962161a046c78b0cb6197439882f10f120bcc36e86eb000e1e546ee87491c6d001e71a87491bb5000e20b8d8c80030d2407580ad037e1a0c00082cd0006001c046830f014f104c20b841b014d02363c7808d1b31001e08b800706221e3c6cc40a78cb2197c6ff8d8d014e39a2058c24704ba096412d872300761ae435f82c4815f104c32c865f083602bc08f8dc9014e3752057c6590cbe380c73780a783c2090a003c117027e001c188408d8cb619643c5878f0f22001c2c384b11d2d000e16683490d06000c003830f0622049c004c4171cfd001e3c9878f1d21000e1a4803104b222bc43088ad10d60fdc05b82cd0d06000c24080070012045c09b831101161e3c02c8ddc8013196c32c85850f160c3c209865d0cb2105c4238e88800f00c432d865f09a6036c27c80070622022c3c7805700b20022003c0310cb6196432f811d000e090411e841303760c3c046878f00ae002608a8ddc800f382470086bf0891000e32d86590cbe000c26980db0b0e1e2c18784130482382438e83de8007196c32c8581015e15fa000c34901d602b40df8683060600f416c8003114a22b485988d1126e0fdc4358001030e1b1401f8009014e001c24680cf09f602c2067ce471b2639fa003c65b0cbe112426980b1000e045c08e81271bb202cc08a805700e203b471940078622022c3c980071c8e1c8415640b18cb619642bf80cf015f1e2c08b8310814f01ec32d85cf0cb2170424084b5097213ec3d98585022e050c09b808b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc4044b91860e313a5abc1a716ae2c8e882875716452dde8318fcb0cee416a5afc1fb0802452257dcafb1fb92d5e1de85ef13022214402836f07252d4e204841d229223ac3dac6170f692c8e2048b059046185c8db4b01880646c43614afda08a19dc8254afba0f619dc83a4af7a20a1d5c918821295eb17bc1de8808848717bc1214a91898211b44634a85998e1f9c6924a0b887a164c2ed49ff97a61c2476940d181a2035c01549af8bea06348f149ad866e253a4b1c6950d3a1c524a7c1af02d523de19085692419189e2e188f68aff0264313857e929b12ec25a86cb1651252e0338041013d25168e28f0d11a924ee2f0913a927319f433d857710891cee2c5864112591a464ff8a01005513968938690888b151439d844509c924de3bd92a0920b1d8c412910d271923e68948f1891c30e3c1c387d5068d236608590d291a706cc04881e8919b17ac32084430fce4572465c1050ac64872464c77b21e1231e408876324a123063fc8342917f17dc2af867a916b17bc0be934e8a2b11b4260858b0c82110c2498905122a23a428a880b24d522be11182210b8e188c33d48ab8b8619ea453c1050f0e14a2441c6550eae249c307882290d7159c33d85c30b8e1494319821c90d319049a646a98d46094412986a90f120be2430c7050e062d5a42dc28b2839214631f91ae909306a498447cd8bde45da3d9c5ef242105062f781408e8306ac3a047a38bce47aa360c5df0d811e5e2ef894484f7094413d47939a5a34c23c6c53d1a5d1dbe02193fa8ed70a6ca1047698bde487a3b3c5ef24311d2637593fc8e47192481f472183624fca38fc5ef26f5097632e88e0848f091c12e468383621a0a167c5f1059d1b7611893788d87204420188228d6714a4293847d276d1a1e41e84288d0b08dc5674683845223f2327c7fb0ff223643b688348a43164449c40bf8c6e02fc2904187830e0e3a314c8bf082a105c7e145a7887610f435086990be6169a312c62514bd189e35086990e2a0fe438946258fce2aaa30dc5f10c8e22f22e9c43f087a159c08285248ba310ec21f86490ae614122e7c43b087a1a8434c85f70af2169e38984b28b0310ec35586990bea16ac45e81950fe10d361b28f99069a3e221fcc57b07f10f6e5bb83db129e401414a8ee48aff10ec21e85fb097114469d390e089c30c5c21444ad895a14c42a18a84895b2a4429b8a82889318f429884c126ae0c521fcc43b087a02642fd84b487bf10fc21e92e687b72ddc778900d0506408a1eac17d1f250e563e68f1887270ef49e6431388da19142f6844302f216844a2891f122a1e32188c75d0df61f02186c2b305b20dec1f142cf8c8e16aa15bc2b304ca0b5a156c40b075e445a155cea70eb2468214cc6030c2e333212dc5ef265a487a12cc5ef0352487c1d78981037f235c1cd4189871e1b3c0c3c3870faa1fba0c1c04d0da206220a3c7750ede1ac208dc249129900f601e831081df012c9fb40ed8f9e0cd2067d2f913d1030e43488c081571b2438a405783f646da018c045223d000600080311c25000600083170636015a018c001062e00c2046d2f917ed00f601e8d97052a388201ec297037d000601e8001011a108c3138629219a0b3c6ff408d8c4e18a486682cf1d1100b637a827c800300040169423061a1bc4162808c814f1ec447d408d811a029c70c82991b09029e14f82931afd023672b8e1b052a3622016c03d082600041a48263005a0b2c16a808d014e39046da80ab01860e540778e7300d609f437a825b0e421e4415688d1118e0c4c08b809b1bf6075c6f488510725030e21485110f62216c17c40a7875a0002046c08d000100b6000802d011b0eb472b402d81860dec2e98629070a05ac000826504c6093c016808d014e0b74067818701da1bc413d86f501de1f0c06a941e81db10ec1c2800104ca098c12786590ba6197c2e0827d0d6201ac3f581ed1652036c11e8146819f10ec000865d0cb2033c00c827d0de2210c73c82a11d39033e13d802b0e2601ac07740a7811a10ec01680c306f6174c314838502d60994131824f007a000432e8659056e0ad4178827b005610a435887eb07aa210a046c26501860e1401685c10c3616ac046806b244a09f2046c00104ca00b42e085cf01de1bc43898715096a1eec73c829f1b3d00b6061837b0ba618a41c2816b0002099413182ab011a029c12c8395059200b417d86eb0e261e9c1fc40a787be060c312865d0cb2197c30d80cf0a1a13841048bd917224be45ee408d84b20aac1ca824f0cba19642e9865f0b8210ec25680ed0e2a1c5c0f5808d0eea027c053806705920f6c067811b04122b4c57292f915bd096612c82870512362212cce2d053e3602076c6250c3612b4a0280a30e2e036c87740c380020994127803d0692189c2e8861b0b82096406188bd0fba10ec07641839cea0a1c71b40ed8c4e18a486684130c4a197432c84291086060c35882b701d909661a48001007a098c132825887f339e41438e3a828f37ec0a3829f00d635f212cc6270c524334209865d0cb210a42138843030609641678e591cd20e4c14387a71c5e0f5631285cf0c361704035807101de0bf43dd8715059212d42858b2883071e2c36e877503060f54167c65d0cbe0b3c687841118450f567348393050e1bc471742cf8cba197c206840b1895) (ReplayFast.packedGroup 6 0x37ce7c984131be633a45dd826f159e17c432381f5224a211470d8cef127215945848409199e39a466e51259f2637cc674826f1776191c567883b19da44946679129875242ac88b889ca24b14b40fa90f90abe2c2466e80cb06161304078812b256221d26f9d11307ea37ca88bc92f1e0937ce7c986470be22b3c137859109a6104c20281ab1be6211470d89390aca2b8c5ea8e5917c937ce41d8bf3102e06ac20283b3176637cc5ea8f051302441446b8211073207cc196933a9be7205c32c90f90abe2b8c6f981f31cc5444e1fa8beea2170fc45dd5107a1de44065dd83f1198943be1f783f51789434e2ec8944a0f7104c4238cef20eb10247f6505b8afa20ec340504b87ea2d227c9cf9319c60fd45f4504581a2055a7c9c5e10fe63e4c3f38bbb03ea0ea420281ab2156452444e892f11b620241ce828b18b540fe15993c09f2717847c98bbb21560ea49524f9388260ecc1e18fe09ebf101419a4f0d87760c1420e4ed38a6247ba750c3bb0766316a74ec40503563a741cc4e9f876a399a74ec357100939ee2f587031cf50ff620281ab01e20ff26e5c7031b9539662368e589d37195c0fd88111046266439d84c11a413a66382870318d5167e221859e9d1b10247464e97875a31aa743c3ad18e539b632084430e063a1a72ac3a3198d167e2f086410b3d374e7368e55023e374a749c3051d231c245ec4e8d96a616d46194e7f9cfe33a2745c1ab16a5396607884c11cb13a2636884609d0f17ac95c4e7991ae39e25acc32716b13a1631385229d0711d42b1894c9cff1f9c6b34e7b880a43da73cc981127539de32b81fb081e20444b4882301d2266486384bf125939d62f092b89ce71f7c4014e6f86c62002731ce630c6d39ae2fb855f0cf139a607892b51cad390e16c82d70e72465a232cbb11c86119272cc215247e3962733c705100530ce61988049cc7205c63483e90e6b1cd42684e618a6a435272fd0e90c6d39762dc892c9cb7110403d8e4c9cb314d428b4e578a8e130495d4e538e061da2728c83b25d5393e2f881589c07380c6764e4d8bee11d42af84b49c97099416c4e49822a0bda0fec43d03f9391e2a3812e9c8b0cd46c04e438da20b62720c94d009a12d271fc641269a43744c18f049c7b21d40954e3b82da0b3a71cc5f126be375271bc55f08ea17dc97987269c6b1b4436384b29c67110c6814e3196420c2c6a04e2f9812327a716c8ef083938ae04180f108da49340ae4de3877a17bc2048de291b311d446c4e29907621fa713c77b0f853896883812a9c4703a48b0418590761ddc2b29341030a19e25e9c65717a538862db892c97a71304078853517a6083c2db892d113503fe2b380fe9c3f20ec8874e1d8ace09ba70dcacf04de38662be88449c2f0ea44024df386164522459c4c10e7521b64778335877a24bc4be88db0ed242941c9815d07320e743e7815f066a21b408d48659166219419a4db1880a069c6d8836f06ae4bdc9e64db1834e42946f98db0889717bc47588ef11ae24bc4be8399214a0d740e243f787ee112a70ac4c1122a23a42db90d89c271a6c35687f09c17012c6c24e0986d6406a703c6990d561fc2701c7e71ad53806054827c9bff1a6435087129b731a4c6dc4dfb8d421aac3fe8a0a9bf31a6435087109bef1a4c9b04df58bc2496a6f9c35522712d6604c9398959b2d640428acc9be31d5c4124def8e0a090a029c05324f537b60418ed09bd7028c7684de986fe379e02782709bcb4b5c20883989bc720144c08b05a20a1d5c5824de18102090a258c4b10e2d377e9ff83889bbb1a5434b881c9bb7208c382935c9bb32ec430d4dd78d261ff26eac5f102b247c4167447988f21482277c24f04a60b5a274c4e90c0213ba685c40b0822342a6e8d0a5255649c2642c83f190a19f26dac3af1b69373e41f842a9b9b020438281409b971c1463b4dc9a24a3c1262ac78b0e0a31526e3c4a522c537160b283750685370e0b283e69b831b1c6dc80a69b7f1b4c1384dbd8f0e2352395c72b0ea536ee36492ad0e2536e634e87529b6f202c1f44db5875a2d626d9c3af21b536c60d390da9b5f1a5435287f09b5b03c428b426b9b3a09aa6d5c0670135360e6c18b67076a2d6a6d4c1a7258d17062e086369b471f546384da18d9e1b442d84d9f8b8a20e26cec6970d4a1d4a6cdc317084d366629893e69b2f06ac60f83af156e4f326cac10502a5364e1948d8d907a10ba6c4c2b907d1361636b82709b070edc1df8c568dd31b3c3f744e587320e7419a86e909c9360644e92d49aff0ebc49788db214a0e643ef8d7d865a0e2a6bdd30f0f9935e62b4877b241d35de2a3846d17a534c615982f891b323642948d2f822200aa689c0e9119315844644cf38c9e21fa666c26305c132763a386b0993320f432792ee991f0c7c21349378ac224da55cc1a91571322e2f38667128224bc91e4c8982060882642c5c5238932062a18443240e199263ec74907b531c636b87f08b13149c29584750b1131a632e881722020fa245ac3b71169317e62f88c298c30ebc8be4c5f8be64792617c54b27cd23e61d188f8984b093c1c34c1f8c7a4ec2606cb1f03d13026183830b15fd300e0d3914e97f7101c1ff8c248e4f17dc2af872687fb0ff410a4bdd9fae19dc8354bd9881246b45a941cb8396313a5e9c4c101e2083c91f851692df)) (q (ReplayFast.packedGroup 6 0x3fac753894112fa24bc49e91050cc217bc0d386571fca33c46cb8d29109a383c84f9263075e1da43b38d2b1a4a3bec49386fb00f6205c8e28d1708d6130c2e2933e9b2f0ff47f28cf11fd607d40d38ea7127a441410780e9128225f449f890f0c7e198484f9263274a365c3b38d2b1a4a1f7c0b6807b064225140a688f702aa17140628d210a5a3f5c2d75197864205527f5c3fd17953fa61df8c749fcb4b6460f4fe38af612ea7ebc4c124c13dde381870918e53d7e22e85069caf069c85c820e9c6715ec25a4e1b8bd64a2a70cc7b105b1255e0658443124524e65f48bd508862f6a27dccf71c6633ea1fec3a912ae13ec204881f082638640d592bd1bca319c19683fd0bf22eb40fa909f07ca227c627880b12360acc1f58623284a24e433d884518f615f42b2857115fe323472b8c8287fb13ec6c092bd07fa0d247af8b5c9c3313ec74584fb22a2255c204881f08260c147eb85f91eee38645718b070356360496b8de5073a07d415983e5125e0cb4145880b23320fac2f5862312722c8270cc957082613ec2049151060a3f5c7bb85f9103e386c7f18e1928493f8e27d86230c4210240d58d8125ae37941ce892f065a0a2c40483eb0bc20acc65a4f7792ae104c27d8409060a4af440f8b0d0356360496b839d1c3624bc1458f771a053f5e40f8ad10356360496b839d1c3624bc1458f77170126b610289ac97231bc438a44fb89f6465c1d48b9109f607ec8a44fa990764daa7bbc5e110112e464ab8b910bf213ec1f88bad060e0c145f9905b15c537069488506972313ec1d484010e36441447583f1083a255c20983c9172220ec7f14b91975a0c1c5f944fb8752255c8d681f509f610140d590ab2292227449788db073a3284209828b060a466459a85e11c3635ba27dd1e523d607d48a483fd060617e472884171fda3f5c5c89389207e0acc1ba837306ee19ec16b8f771f520b647f5815909f6060c6e08fe51fd2167414b8c94a3d707d48f59149880a06ac8a451eb8606104c1e48628a3cb07d41fe8405035642ac8a4889d23ca17e46338307060a343482d8b0ca3cb0d2419a8b6c92ef15cc1374935926a25da5c8cb91197146b64ab8bf7178a10140d591aca37b187c86351ad9ca22fcc5d68307083a23ac46b91ad0731255e4ab91bd07e22fba8dec1ab080a0ea46848bef2156227465b88db227f0e645afc32d2711255e8de83a90802179c1fe83490cae06ac9388d51224a2d7c44e91050f9e24bc46d893d10120e74850866b0cce1adc14586e30fd21e642ff913f1252255c242870aa37b46f48f1c951127a441485551e1a45e00aa8dec3a9080a179c5e28d51235b0cb49c48bb2868b1fa41a2870aa32f0fc45fb516387762eb2712ce250425023e04780d102a5458634c802a9ebf069c7af515d910a0572885c7ed08b616c283dc57502a541d632485710cf5412e2028e93866a22726d8d35f01c120c622b8b1f26be4f6402a4185830a1ddc2b2861f0c42148c2ea88309a6714bc94943fd9a660ff46d8907a9be7179c20481a716460a6449e8e2b07c936c66f98d3319ae0ff420986491b62442c5b44db19a6637cc66b841307fa45846718cef077a069c591888521762eea699c3fd082634cc423907507fa4572699c3fd082634cc324910b1b6134ce82583b307fa37cc5938d5508122d5c5bc8d330fe635343f38fea9a6717e46f983fd1aaa104c32389391a663a4c641510b8bf25094885867aa2c309bc567910b8ae22112825c3fd221650648258b5722bb0fd45fb510b88260ff470d83b31be6353449d898321ba45bc5ed4e199c3219ea7c9d4191691121e2f5870308da162c48143fd87fa0ea42438ce9080a179c6a8832d221633141f182b31945121e1fe81ab075237cc66b84130cae47243248ccf0bd63e4c137867f0cf6338c41d85f90b1633b45b483c50e0605047ec848712053e4e29685730ab22c247c98cdca277036c0ab48ab8c92156445587f6a273156433d512b8af209ba889c5f90cf53fde01393d69a7f116c30d43fd87fa0ecc6f98ff71a7e17ac89591129aa306ac6a84d3f876634fc2f3912b880a3f860d583571aa30e6446e88b109be3f8269fc7df1aa234fc2d48e7e9fef0ff41d983f517de179c7fb8804a24b385c7fbc981131644144588fe1a14638ae30286669bfb1fcc31886210fa6116c36785048b4b179c9a443fda1de16946d885f91c564724a0c86490cf615643c583b307fa445c4778703076637f41858e31880a10726fec5eb0cae2cac20281ab08da37f448143fd9c622c841fe8d389b630ecc2098e2b1fee1fcc1e28fe11b624cc27fbd1c9076609bc29685730ab236c45688b751f262dea715cdf307ea2f6a2d2cdf30b4a17e471591c928321924a12867b107614b42ac8d41166235847c9c0f10bd610140d593d1042938ae7288d528b4b0ecc6f98f9323921924715826f0cfe1fcc38f883b1ad62e246a0817d22fa221c28490dd131a380c7fb85a50916200a715c52d0ae615c42ac8b31171235046b081a71c553e4e1d98db116f137ce7c98df322010f662d583d911853e4e6f990ee98ab0fbc5e2485b875210140d5839d1012107442d82148073315401c4e9d9f9a3b4414a8fb09cd30acc16d4df39be6179c31e8667127a441473490ab177539a66f9863d0bce199c49e88d7128224bc1d985e71d39) (q (ReplayFast.packedGroup 6 0x4cfe29d93d0a67b17ac94e4ee98bc63ba2346c52f0d190c4e29983129a6f15542a88d36a61f33f43bc831f10fe20543e2874b224149969328836a47f06ac1f24dad81e214fc987866b0c0a18042d98213247e36b299dc5b512394cc63028668923b03c448e8518a4df03c429f8669127a20e488289150eba49ba63bd22d18ed4cb62a89408a61f14fc334876112794bd63a587c8a5e30b746df82d698ef24f4334419f8052005c0cf4af995f2020c63b51ed85660c6416e51258b2e16541a14e318f0e1572485c88512fa44144a0890a9be3433c17692d49aa3155475b4cfd907a469a485d3b10c0a46da14cc5e9034e10448d782990c0a0f923b0c915220a03c410a82130b7647b2386c1a70429158e2b18760868b1c3c386405f9216017c1a2470d8e1a1ac2612c3a91c612c2e2c992f092a71ddc32d48e58e9e142a44ccb0b01e233f242dc5550cd51f3e6f8893c8f33095461245ff8122438a2aec1050aba0fee263852685871f9c953405f8752179c0d5840512a61074183805f0cce19ac30287991132428a02fc1ab127a250488288d7125e49c410a839d10120fec02f86e3058623921a2c5e7224a0ea42028d510f9e06ac4a9841d0cae216c33390a10cd618142ff90a3113a24bc46d892910120e7424286b70dc20a2c1a2485b927a250488288d7125e216a8a9c305189d397e2b687c28cb7131c97a455b8b22196c263855b0ee6397a777c65b22a5117622e85aa926f131c49b47458cb6131c2ad8773217e1d2c3a28eeea6130c9434351038aa2020c88152ef81461c5c1ed4d2f82da4e2a085c10b1a5d49be977853f24dd4bce07892f2a5ef0efc1b452f3a4de4bbe2dd851aa5d31e1c96a52e7810a126296ac4c70aae4a8272fd4131cbd3bbe35890e91ddd4aee260927581e249d2904c0e924114ae6593853f1a914ad644f9105123624f49f5425d898e0972958c56925cd40c623a8444a03b1f9c8b7914310053c46788901d050640c286bc63f21ae0512936c5e10b161c141d692911206260c23590dd24d939b63f38e6ca55b0c649df50dfa1be4282954c709076a202292fc76324be4362952c6ef0e254a4e2eb894d00a212d293cc5c524f1478642991e0a5231c148cc528b835e062c0f44e6f9cde20228c7c1a7076e463a8ddc5ef077e1c148dd90baa5030ebc8888d80a4f7153c24d48678a8a219c3b184c108da2464928860f125149ce46185b10be62ec2327c64f1065322e31d87e7191549ae3688b28a4c349845aa83b516c549861db83bf18a53ec67d8827f1f71496e06d9256a47b036c0a652318a9e19aa917c75d245d46d638191b4a3e316ac8f888c2a45f11b4a04893d122a49ca90fd2a911e548761d983bb077a2d4290cced11f620a0c7dc49ad831626b2903c16d12e547ce18c82b305ed47be2fd819310613c6618c933c9cf339e478c484f909e254247cc5e10fce23e276fcedf0f3544ee3ef8e4e9fc307d40bb888e9d37081417d80fd10a6034472ac26305ad365e144800892170ecc2f384051fc24492480c705060e1e6a3b0c475114d111e12a825307c50af62b7913a82b30ff463a8d9707fa2dc490385f9057a34a42238d170e0606ac0ac8d250bc2162c32b83ad120611ac2368d210ace229c8f9444787fa31d415e92072386211487c86210af2365c1fe8b71283217ec04c8d290356056469285e10b16195c1d68705120611ac25a894d00a2013494c814f02ae0bb441c42bd87fa056469285e10b16111c1fe8d9716e21d8469385f920b634ac208857d0cf6188c31081591a4a506468e86410d0229ec53f809912022a14485819103163a0c4a68e9b0bae07f4678914706ea0af41f5490b813207a40d7890a8ec30ff48f744479a2e31d40d58657075a1c24481846b08da3484222c105250105666cb83fd16e229e453e8657240e50641378d1d0a5a15e42be85671a2e34a46908bcb0bd61c0c23684c10c8a06ac0ac87df100226044c18989122a249c48790fb1a66145c2c6858f088a124c3b0875f01e603d422341598e0617ac2fa81590c3606542208e552423124c907d0fd1e09481e1fe8d27179618fc9038d29241b4fbc63a520787fa349c8f7cd9716e22f2c31f85e70cce2504497893d220a07d40d5820f01d20c848bd8d1723d7386c63a51e587e633c28eec2091e7539d63a7832705c1240604c85790bc2162c2fc8657035624048ee86fb1ce9477604c880510020e7c37d91470bae4dd224ac46d0a5e125273ace7513021104493846b096946b617e91a580e209f2822c7051fd30eb48d2490b8af6026448588d30f7a41148ba4e3f8da21b3c45e4d9787fa365c6938e3f2392345c0d391bf18e938fe1fe8fe91c7d465e024819a9c7f0ff46cb8d271a3a2f2c8d68d2502f2465c694864503ea17bc0d390bb1c7e22144438d17220a11342bc820f041603a406281530632329a8d6c3fd1b2e349c13785f10c8e15e468b849718e9247648e88a3041d465e1fe8d971a4e34745e581a70afa09bc6928179232e3fa485d51978c8a07d44428887220a1134107820b01d203140a98327194d3fae18c814c888f111c8ee4fe58bde0ebc4814d9787fa3fac753894112fa365c68e8fe51a52498c1d78d251df64ce468b4fe587fa365c68e8feb03ea069c753893d220a083c074894112fa15d43b3807b232d365e1fe8a7b14fe) (ReplayFast.packedGroup 6 0x1bc425c4163873e0f040b183db0ac736e447d416397362e9c9a88ba2827f08cc0a2809906460af42b1813f02c61e8c935874d096e14b482247a382c604fc119809906460af42fd81451d06451c1e087a30af645ec3e184b705e62c0c16c47a386460af417190448d47302c31f81f50cd224f488286a282c74eb42b186930466451c1e080990bf607a40a281a1003609f431f813f06460af40b6839f0bce058c0fa90d70cce031449e814d220a03a4351c1ab041d058e26883db160612dc296857b268e1c140b144d1980a30049a88bf882c730fc3d18c1a827f08cc8a383c1013217ec0f485630d2e1a543498323057a0514741816d0afe198428886cd0e1e1b1c0d0801b004209f4268813f02c612840ab80c5073e03dc35182e30bce25ca351c0f70d45058e2fd81e902c6165c2ed86ed0b2e198432690d1085904fe32e813f0f12210c7328ea51d461e3c64f45638466451c1e0839f013217ec0f4814506460af49b082710ac611dc25c84b50df61bc429688710dde04fc9a3863b0c7a31fa438c5970341158e11991470782026419182bd0bf607a40a293610342058c2b180c51d0605b41cf88710af612dc37d939d135e179c404898b11620b8c2f393e717b526be31f85e721ae50c49a34973a1ae50c2438c0c50466026419182bd0bf607a40a2936102da451c1cf8713096e14b409b821d0d474114a10942c8ac709c4119809906460af45ac82e10e564bc2288c1450466026419182bd0bf61a6c3518015004e2ca428883c1086206840f44431813217ec2eb8431274d144604c85fb21c214442eb84319c661c4a0a2c323046602644b9887116b245ec06280e90862158c87081e7272606940b68195135e283c0a289ee8ac710c4191823310e245ec074809912e60af41e093fd135e283c52a89ef035640dc97c853114c2158c52b49af8d5a093c34d82550fe24d0a218c323046621c48bd80e9013225cc89584310782296c4d793fd143126be1298255272e0f8c534443184a2093c51a83db04a63864218487181320c8c4b98233225621c412782510d461a6c51a871307b521c64b9824f04a21a8c34d82550466026419182bd0bf621c41cf83c10e26477c1ed8a2f144e28b451c85330c7a3e9c2d24871849e0944351869b04aa43840f381950e264e9c1ed88712686289a4b9c57f013208cc19189af1b760344304816d01ae031489582bd285e50cc4b98bef0466026419182bd225626bc6dd80c501ae0344304816d032a50bca19897319d20fcc6848233013226bc6dd80d10366035c895832301f20acc5d2917b05fa10b423c882d108525ce2f3943503ea25caa1ac0f922f641129a3c5e7268d50ce04c8233064626bc6dd80d70a5a03e40aa42e397b614c45f2414583ea0b8c0a2542f813208cc19189af1b76034406b81b3057a50baa18cc3b0a6230e2a17c233228e0e7c04c93ad01f205548bd852d0af23114a16cc390bce311c6058705101210649f354218c7e0514226893f0cd136ee1198099135e0c8c5ac814d28420f046dd80f8a84f36e447d84b8a8472c0c13886cd097141162f38bdb17e62eb482293e69b7702642fd84570126064c2d78dbb274d40de0fa85e70c7e40daa10c09904660c8c0a689af03ce064c07c4d0799ce4e5c683541f8bce481284ac23301324252a0ec22f21f1504e9c593f5a7ea04aa9d0c203238a43142ec93a0a81f08a40d886dd043e18d4a0785c5177633a452f8a5d0c7e02ec1cf8c5b19fa0da4676540f977608a40d8821f11be20f436e863319d233b431f85e7281e2504497929118b5503e33286630aaa14f46678b09119e337205dc1ef03d6019c02180baa2c3093c8b08270a81b0114a02c6cd04e14ffe0d88229044530362fa819318194ff60d893aca7f707ec0d5840b042d379e1c28de6a7ef456c7274e638406205c32e8e62a7e702fc96f4f0f8406205c78753eb907608bc9b553d78bda16ec0dec1bd093116b62fa85ac906317cc41853d1881a46a2832d3d120260d7c83253d186960d4c80d4d378a7e34da9e3c8550eb21b0a9dbc9150eae14629d8c5ef077a201289dc16d22754ebe2fa864b278e23129ccc83f159d489691280aaa0330e046c24037852e00da804c06b01413ebe8049019051640027c3cf8706ba406a7d5cfaf1ee216747d552bf81524afa9c9c1b10452438276dc5571db54e2e31e854b0cd14dee329863d2535459e8b3916ca6f3058c0cc52338826056228cd2330a3121ae081886b045e187c31185250bae08729aec6c70e2915763bd855ca66321049b6530f907a4c3a957d2af1046266c4cf892909be184410b52af8c2e183c5928216a21b24f43ab86c3128206a420383348c0314fc5fd893d2662180228ec215042616ec30a86170a3a4434413491d898214d40788645019607d4107891d1136227c4878879255d4d5e0d8822b04454d3e009800f06861a7c13e534d9f320db47c35349834e4c3299dc63f12d54bce31f8666a54718349514f638ec63d8a95ac1fb0802084a5fdc915220a4bca096c305025916ce44f92b5123616cc28d46018cd219ac300933a929710145fd486b845e21aa434c5df10d1234e098894a8c1317ec469405d8c120172961c53b25854a8e2f592a2a53f17ac94f5111875e4442962c533258949f62a0927c86cf16441b352858bd64a1299cc3af2671)))) (q (q (ReplayFast.packedGroup 6 0x4aa870d0e110d1451e1228fc10481451620283a726fd085e0d58411042d2dce5b98314a273180c411510982f21682872c22d1e591f3e3e78ea6a1c3247c48a8d32a1a3040407b935f163e05325d1c8fd102e17645d18220a1870c8c85cc22d084d42ce0748220a027065c809505f8f0e41169c39264a083032c2688875259120c60cb8830a067010404e902980320382813c64302f2082a809c18f2519404632280cb1cc11ffe911816d0382070c3ff93d6a00744149604fc1836248aa7dfc4810886151c79a92971fdd3e9e11b85f90782065458e81e69f2b0f8c1f4820527bd3e3e159868a9f174fd43344bb7836208ac5db4f7589a222427b9c78710693dc60d383bd16a53cb608093a89c5b25f47164f2b863a10b206cc6330c4615bc22980d90a0d3c8680a902904fe410a78fc4f927c1087e0d8821e9bcf1b3495246d78dae379a345c203102e0fa20b3d0b311a2442434581669e373c6c80182911e213c6e12b829d1e213b0e0fa80f11cad145e26091670a2d3a9636387529d47192c22785049cf3044c41c86310c6a14ac2eb82249cdf1c148e34e658232070a71ec16d1c9d38ce0fa9148816b02d40704e1984aa094c1f64e09930e319a6fbc6411be9085e99f82169bd71f9c6204de1905a0bfa6ddd34b1659368638283bf1bc1364604085e32172015a6c4d34d06de38221b6c36d2021352e1ab90649a0f024404b8cf98056214c6c44cd98a822fea66ac22711cd334e0f181d30bb533461188220998314244714cbf8eae208263fc649227131961728426986f179c31f8667128224bc73745498a9219a260dc84126d530564209336980308a40d887210446237c2e280ba97f3428c0fa805e97af09041fe4bb7a32a50921fdc55907f52e8e05f8838843f08ac2fc93570176087a5b9d3b7127921be2f392030d851ed647587b510dd2d660d483af03890c0618091a08b9b4b7c41c45978b9a165c31582250a0a142c026928c96532c7c8f84b1d8c8e2c7c6ea4af981aa03740154acd8a624f9c9bd893c94d3087c6c88224886b10d49664a619b4216c446185010be6495a4a3c94715f2021c0408b1c928f2b345b944678d96119a1fbc5f90d0100ee35f803b07ee251a52dc3cf07a63efa52bc74f09c522b603b827d00ea176a1fbc8ad0b3a0fda4a3c371128d295600c8011013d28e651c8f751ee209fc7b94a39947208247954a3984123cbc13f8f2c86d728e41b5836d06a63e5251cca3906aa0dbc8094a399f0a0d5c7c44a3587e23292517c7d10fb20e32516d3e11a8e12d2513c635044928663c381132769283e1d3935493df08bc8e1413f865208cc09f9174935f1b2c38a49738af217dc33c4905846a5092471c5ed21c921c62fd81fd0056024425a486b822e020c6f547a38822501a2bfc57d10821a022b1c0f117f638f2288c2372849134648a910503ea4aea266c56710d503ee0d9822701f60872252c0990bf6192c22793b30ade47bc25a818d03fa034c90d44a19fda3f047ea447785060a54812443188ee12e20e7c37d21250596266852a82c749ac25c4145828a4e240b1414582c650542bf83c10a22051411980990bf6073c0b281e9035e0d0c34b869f08622c0c78c4165846605142889415078215fc0e7816302ca068415ec04f1e31073e06b88e30949058ea0a83c1094204fc119832301320af40a2851102c6035c0e7857f094a05b426891c319d113462bf83c1046603dc2688ce9013217ec74182330af2210441f8155129a03a423585628c4f14cc92f45638ac6305c65f8ce519c2336420586098a6624122b1c5e1198a30740d58cef0cae102c95744d1813217ec5db8cd3182a334432185791082195c0d5926d19a912861198511282a15fc0b184a502da0c8c04c82bd028a04fc06b839f094203dc268857902aa03a467d93971871134661b8cf91cf2352a252c0990bf618240f481af01a11286119857f073e03dc25093511acd128604c82330af243e40aa80e926a2430c9cb8d02839f17ec04c823307820e7c0e7857921f205544a6862301d2189c390816d1906316c250935118c512869cb84d0839f2ea462b83f318c9058e04c82330646055c2bc814d01d22d64a0a857f07820e7c09f8511028a0af42fd87f3039e4514304862703d206bc19f816309422c0ca1182670f464e9c21886fb0ac61bac73f8803130244142528c4512e621c46834973a7f63302438c87112e60a241aa902692e73c843c78f1e90e30d5482044a59f163b0c1448f8e894312841ed827d05de36e416d44a1894a158c02a930b05b5058e0b18c06839f50540e793ad013208cc19181570af204fc6228145013208cc19181570af250541e0813f1cfe2d640a687f301d20af42fd816301fa21c44d789730942341c3828f1b20be0a2481949af87b6158c1704973809e508a438c27d1bee1e8a0b1cc57272e319209fc23301320c8c15e81450a2215fc09f81b3035e03444388b59036206940b148718c7618f431f8bd682c7179c19181570a5a19944a0892f02c61a8e6059291188d058e4a0892f0bce0c8c0a680e9283e2fcc9488bac827f08cc04c83230bf607a409f80d7009e0b8404c8233027e0c8c06b8b59057a158c04c85fb046607a409f8051228e003c3d1804f06460f6c15e814502da035c5ac814d01d2055c2968163275a1a8a3d1c07704fa) (q (ReplayFast.packedGroup 6 0x17e45d991031962371c33d864901c63cc26e3cbb3017e32e43818b07069212043368559195a038c0658e6d1e6e32d485788bd1c9e01446e35103976615fc58380bf0e0617e43b192c318261a0c981457f8bf2440c2bf8cb8a207506465685f9017e39b465a826f2732364e2b38cbb258a32c2591c20d220649ac26c83c1196e364c5d98cb90c7e2c8a935c20d03562d84881886b249b02fc8df8c4ea20708e4119886b982632dc121886b1976205c9268bb3220608fa926c817196e05645d991038c7e427667e8df399722c8e9f78c4e90d70a645b04243848632ec5b08c1310d60a6465b486b848632ec5838b61182649bc2f88647034e4a02121c243194e2c1c5b08c13164620fc43590c5213a32a496e877919712c8e5838b611826069c65b823d220632d499990a084872c1c5b08c13082637cc121823b017d090e1de81a70486238c65d8b231109440e5838c1316c24b3c65383bd1be602fc1378acf0486493493588449be7329c0d38b07077a17bc65b8df322064b2465d52cf960e304c9678cb726a215542a585510a7e32e46568ca9126e32c29a8d2cf196e2d842f781a70cd64cce4a0931792fa369a967cb61017e2b3c4209332a4df2d84609926f259e329c98280bf262e4cce96e8cb8a62f02fc4208c151ff2151c65652cfa2a2313a937cb61182632d498b92cf24de32ea98bc57d0ace15cc2bc8cb9196232b4654831317654b3e583886b160e2d8498282432593101460f486b96c202fc2408243194e20fc43542438486394465c526f996a2d8420883af26fe2eca5fcca3508262fe465b8235238e3cb46094bf9822e254449e910524de089c5fc8c12a4df104c0ac8c13233f3cb451a50b383564b5c1ce50a797662c1c33e8649214e32b284dcb070cf619246568bb301c6467a7b2c757270936b69938bb2983f069c60f910525822eca60fcb07195224f47b28cb72136307c6d68cb9259232b27b2cb07195206ec10680bf1eca42760d381bb194e4c1441f935113262ecc8608cb90abe50cc6564f65882608ea6d2d17f176532be7868c4e981f17640d88c1324e2329440b88d524de4b3a05fc0bf195242745d991c922ea038c6d28b07216632bc41f86dd26660fdc60786210abe32c40788f65106a0bb421650b381964c5c79d4da5a2ea2c1c8e4917501c6306ca118c130d0650dc6568645019614d46d28cb9194a20448595437a392306ca1b5423a39245d40719422a86f32c42af8f30a08314d48205423983647246568cb91e6206ac48e9422a13b02fc84e94369e6332e45838f31195950de5d98ca7182650d64738a348a2f03c4185891d0b76145a949c90d09d545d689591c90bf215e48e19175013210840f7929303cd50c60d8938d82020872710c8c71c42266228ec7630a3203c428e40bf817e32a2225c44b083942761fe8ca69e73080c47e85d91bef3c3c11046e582264ea205fcb610dca472405f8df721f2038c3c58ca7195a2ecc58380cb039537de37291c9017e329c5d98cad1bee19b479c8159077a304c2668cb10a660f247ec4f39995a038c5838f318a9a467a6fbd1c9195a470c071909d160d1b963728bb283970cac0e58f2e8dcb32e405f91c9194e4dac2bb883b04de2d8465d85ef077a291c5258cb502f2101c0d49263110a25f428488d70eae220c477898d073a208c41286e5083a2bd4145880f126237dc65649318fca1f8449840bf99524d4405f8cb89b4f1f3462740bf97663cc4a1894350dba32ec32291c90cb2038c58380cb0a9a467c79d8da71b4a157c3368cb10ec63ce4859880b1022329410180bf19a142ce3b184c10caa20844cc899d125a246c0f990b3271950d6a17941ca86347246565351882621049a84f3197662d847988c13034e17dc8e48413197632b441f868126a250c42af8cb9286724746585431a3862c1a798cf3118262c1c916912b110a498c65a4f31a392045c0718c13195a032c2088f30a85f188c9c04f338196038c799468f8c8617b43479108842f03c410b4611a67e24a430892c6a85b184449443b1876205f48be54238abe32c27bac1f51eea455aa03c41326093b062f68ec0a4bf497c5d9524d81e214ec23681a7249a238a9fdc463242a079a9fac1a71dd13c8e0658f22a57f159c936524981064922439c873257d4f9e0148017033237520e7c7d5039d1cfe39f82fca7af0ca4116842ea487010c92153b78166423a450c8a121754bd638792f48373007c01481b914154e9e8168297203d4e4e1198d92a70f083c49e85b50cc91a36221868ca6c30ca4216535583f6223a231c05108c54d469b5910f0c8e4c129a6c5e910914d2e2f49177835245da2adc64b0ab504fe2bd813ea49733f443f863524954cde11182210bb218d441952df863e10b22b0c56125411b0604381790d8148963649224a2871a7c38a459fa286167a966c54b1d6d4b2612e8cb0a57713d40e352a5994a0fc45d9526d846a0fda935c565196149969d0868aa4bf2d8460991451969462e567918b1325488e6518b1987ea2eca436c5f5117903b60af80ec826b02cc09a44dd89ba048c58c4243877a1c0c04182428897112c436520388960cd28e3c23502b1112e0d4844a92ff4a344bf5195832a393a8b3c1a92221146645189a1113e246c07887630a31373e2fb855f25fa4a8226cc2370782373a26ac4d509b2) (ReplayFast.packedGroup 6 0x2d8431f845f195217cc22b93d50b5d117e0b28b610e66313a195c1a90ed246143b3407f976605945b081a9196a162c98c807d9766011c26680bf196211b4329857e808f05945b08047196e17a43288b070352292c52383af27b632a41958cb5267217cc656863d2132152c55c893d127e4d1c84b85a502da243c03f807d0fbe16bc2208bb3019640440b784e70c1a131442f8926865705945b08047196e0ebc0d493211765011e583816516c206a41d7832b194e011c5d9848511de0fc4652845f19724b741858ca9083a101c65d868b274219dc3388a190db632d48dd8c4e8db7164499c8e628aff05945b083af0bde06a449589270a12260485d93cd214a44ec65a445f960e0cac653816516c20ebc5d9848507e232944cd85ef0352117c2bf86e10db624ac6608ca88dc319543298cbb030a32c22bfc60f0e8615fa36dc485133605945b085ef03521b6c44289270b16183c65a87430c8e387c65d46db82ca2d840d48da6890b05945b083af035225f447190bb195232d42fb86472221117e583816516c206a422f93171335117e583816516c24b4c1a48b070656329c5d98485195215dc2fb846b02ca2d842f781a91496291c0ae81410f66221c37d86b70dc2437425983f10882329422f857f997620ec932448582ca2d841d785ef0352292c52388e3010611b4237888702821ecc65890dd0e02120c22f8cbb030b20ec0c2445f8e86180c406880f221224d43f4404782ca2d841d785ef160e06a405f88e325ba020c4428509197205043ab848508be24ac2368cb10aca011a22fc60f1c1e1d0c22f44858caa384422fc83b1975011e137848108d612142418ecb1fde4854023924521e50cae0b28b6104d306a4118924c839715f413741658afe304c1348ca70d0632940e58cb702ca18ec2ee8a4d1492428449e89410eae24bc8d08cbb0586328c1e08c01107a37ca134c32b160e05940e58cb72142252447a82691976101c657426986562c1c8a983a90afe304c9528bb30362080c11280e9102e05940e58cb706562c1c8508941125e104c31d85dd149a29241fa8f0f07d2328c08681130ff61fe49d082bf135a4784658884d0d6214fc8b88e17268e09a465687df0df61d2c22f86da8aff2ecc0b281cb196e428449e91050c76427c93890ab197632946538817213905961958b07039632dc2bf8c130e8a32b42a5938b127a059465884d1176505960e58cb706562c1c2bf8c130e8a32b49c5893d02ca48b465d41658afe304c0b281f5176505961958b070afe304c0e58cb70e8a32b49c5893d220a32d42fa8b23195211d42c88787035618f460791cd127e11345268a49041e03a429581651766187c890915708aa491a3a2ccb5164632a49d98bb3032a328c981857f182632d45918ca9176607d40e58cb70c7e4ecc0c6819302da192c227832b160e293452487450cd2508449e80c5220a30dc2ab8cb1146b06ac963474586562c1c0e58cb7149a292429685550a7e21c465c8cb1040e1d122bfccb5164632a42fa81b1176628d41148683194a2fe4656857f27652fe60fb81cb196e0cac583938b127e11348ab83f302da38346514a359766329c5fc8a34986f486c4384bf9994e072c65b832b160e32d45d9863f03622c8c6548bf9032a454c9d98cad0a96032c91580e91f152fe69118ca696470cac58381cb196e4cb45918c4e8aff06542bf4b199632329a591c1cb196e0cac5838941121224bc2a885e50bea0214384849b08824a1495487df1946261e0ca85ae8aff0fcc651432b9766072c65b832b195217949798941125e386c627432b8656304c7978ca7039632dc2bf8ca3212a2ecc0ca81f5196a4b9497c840b19762c8c652457f9e5e329c0e58cb714922ecc2bf8cb5094a04fc61b8f91197115fe0e590df196d0cae79793fd194d072e0e5823517f1072e583857f194e0cac6568bb301c6032c4c381cb160e261c65c857f194e0c2c5d9822b17b2304a4c3c57f1766261c1158c13160e329c8a98bd8930f2ecc2bf8ca707ea371a195cbb30afe329c5838d9318260cac65490c1130e32ec41d8cb91c670c2c5ecc3a91c65261e6098b07194e207c42284091cda2bdc4758cae8657364c609857f194e19242fc89870cf20cac41d928317b139b607480f1251232c25ecccbb160e313c8a983bb17b10cae2408ca7160e32e4381855306160cac38b9058930f364c6098b070afe329c2b88cb90ab20c2c65880f1130e313a6c9c57f194e08aca1a457f960e17e45268a49046e02fc2bf8ca31b8e0f0465c87031b2632b432485110cf620fc2ac8cbb19621d8c5d992c3043e304a6c9cbb3046e02fc2bf8ca30902134c7d38cb508860f049fd8f33160d2fe605f8481283232b45d98bf9194e15fc65183c11f4e4fec65a84431fe2364c05f9419195a2ecc5fc8ca7090215fc6518fa7196a110c6e38cb90a8a1c0c1e093fb0cda1c5c8444d9397662fe4653857f1b8e32e4a0c8cad0bf202fc288867b107e364a6e3cca31b8e329c7368f2f97f22eca736cbb31946371c65385f920ea32b405f8b070a8e426c73687bf0196038c8a98f2e9cdb17e48534dc78bf241d465680bf09020f044208fa70d0232d49fd857d1766038c2218b0701963d4a2bfc3490afe2c1c6e38c15108232b45678cb50fe62ecc07187e71eb5371e2bf85f9214e20fc65d8cb90afe))) (q (ReplayFast.packedGroup 6 0x2aaa1fcc0170b3200a41fc819b01ca32bc54f8a0913ce05e42dc85cf1bf22a34381853906263e742b98a968b732a7c012801f138615042c686dd107e288c08a80f11eb9163654f86a70d421e2456087631f463dfc33b8f9e87f30fe43218a0887f332bc11b858b153e194c50481f707f22b045d98763247626644cd899d125a242448d897109822a5c8e49419151a29244e143f9846e1b7441f912f1445059606d875481cb039455a8165195e2a7c50483f913ce3a9c2dc8a970a6216322dcc43b14ae29322c6c63f127e11341f98941125e243c49e81f70bce1e2c3298433098226942dc90d509d61af44dd8acd1c2a163438e89670e7a20044b08907204e1fa22dcc93d03ee16e49bd89bb901633f45d945b98b7208244c283bf14810fe64e18a0902ca2a7c31f853f13ce3adc5204165941226ec0b28caf153e271c4eb863f0bce0fe44ec8a25151e49c429b927e93b318fc2f3881110ae284c29b8c1f2649275e65793fd02c9271e119883d138e4e4c99b83c113930fcca0749c787f2271c4e483f31421272631f85e724e24d8c8828a53127a502a4e3c32904660f046c649bb81ca2ad20b2c0e5156a2a7c4e181651376102c51149bb8a7e179c4dd863f0cca24f43b08a22937730042f390e713d5059665780170d5600a434c82290e42188c2c087ef141205944d581a10c4a3e04555818114bd26ae1e08d9a934f20f492540e5995e005c012884101ca08dc1fb8c150afa038454b8caf0a22188c11b8a9f195e009400f8721022a288c5048bf9138503966578841153e005c01480e5134e08e48e1857d159e1a040cd85c713ce32c44d593ad142d26ae546843b0a5e110c7cd81791411269e0728caf10822a7c3298ca901be26ac4e389c913ae27544d381f70c8a1b7411884c113d22b3c40889db0b16110c64049ab9952005c00f809d01be009407080e5195e21044ec89fb046227ac4d58a131246285c18f89ba93f7005c00f809d087600a40128acf033627f44fd86911352110c0418ec893fb27f459686f9150d27f621d81791ef23ca422180cb136d276650a8a83137208c46f640e5995e210454f80e5047232a406f8da91376279c54b81a703f627644fe8d7713f527f62148a8d073e4fd24ecca01165a2a1c0419040937710ec167861b27ce0e0c21440e583f608346578841153e005c0148c1518362b3c0cd80e506060ca44dd89d9034e3e0c0bc89fb13fa35de6bb89a881cb039400b8029195e2104567819b183630541068a9f0876009400f8dc7022a027475a89a9134e26e44db8b2d088637260bc8f789b8f03946578c1b002e007c2be80a102ad03966578841182a03946578325085936460d38d90996f17147144a3b996e1c0c51d4cb7996e2a2a6d9c0f1091e26da6d6c841284936a618f8cae9b4f188441c4da5861610726c9c30b075210726b1c53f0a7a26f2660c6471c3d32a621d8017087a007c2fb8577195132ee11381b126ed28ee3848a3a99731c0c65bc705145532d60d48fe491c70e9c4714cb1952e288c117936c81bf10ec00b843f004a037a657ca7f07e2282252bc57501b6295a656c64b0b0132a604d84b4994b15b43a78ea2994708bc4bb4c9d8afa08bc1374a498a8217ac381846d1491037e32485710a0a037c2834c81a56e404206fc74f01bd31262ee8c80986f279c0418a8c86cb296c7e7435b83f636a21a8c537136d0d361a6836506a20d6c7c3442f862e10ba1b6d06506da0d8c8324c1f881610345124c13a4fe4b02607c233227930060fd81f713d52fe60788f2297a7069c5e94bb390222b025b9c1a925664682585c23f07f9261e32f820316150d663238580869f17d44c3434d86ca0d341a7835920352d860fa92692581290e52183bf13d12c8e5998c4901e2358a43ac0f110ea45b258cc6490cf12c1e3a68c9c957318fc1b44a4b832a4eca524d27d2301291e2ef92bb10d124d63e88dd70fdd244e48984e6924707dc2f68443019605e4491492b832a45323acc63f1022208c3ac93ec910f06a46d942c1865e3f52124c2490dce44ca100c22d0cbe04047969381275a0c74443862f0402171c2ec88ad0d3a1bd416082fc910f08b40808f2d27020c7417b82ff040244c2435c31d04a6094408082f690bf14f43b18b728e9708bc7964745880e06a4471888311091b8620281ab0dc11c0647783a924051b865ab92bd1c891b6e18584071eca42f2225c3af0352101c580844a8c0f0ea41858e7a8aff12ec25b845303f9131623685390ec64f2c410448582264a22140c0e9215909a688b891884870a04823407f877e3c0203ec3bd1b922092023c16516c201f465b804700fe304a03ec07d02ca2d840d4924c80fb011c609816516c206a403e82430472329c5d9925f215617c432391111139090e0238c1302ca2d8465b807f90d632942058da480fb2c1c0238c1302ca2d840d483af048632948a79271081632ec44e8c1f12fa238a023c04719462c640b28b6100fa09a465b407d82ca2d840238ca3074206a46d6404797660594023807d045a329c1178cb707e2329403f8cbb08bf080c8698a6880ff05945b08ea70692443203ec0471492293407b807d194e2ecc8cf804680fb01fc5d9807d08be32da03ec07f008e05945b081a9099a02fc03e8977159e1b744208cb10bd6181c6568cbb10ce32e222fc19702ca) (q (ReplayFast.packedGroup 6 0x126449380330112163c27843f98bfa27721bec6a70f161a843c48a1306fa0c7400b86a10d32007c389827d1a620bfc88f813907b6313a1bec78b02ca0d464218f2a82cb10ec355869902ca0d4411c831d110d0d46355869902ca1fc421d87ef059e0df40b6838314260d642f887df01ca083454f86a7087a0094350801f022a4bfc2e8878906a2270c07884d907f2109226cc5411eda3da43b18a4286a31a9c350878901ca007c1068025022a2a7c00b83510ad6027426c89b7137a27142f58703253a061a26cc0f109b210943b18c371d7110964ef84251515136654789e9084b17ac21243518a5a28240728a9f13863dd454b41658876186c50480e5041a2a7c35380250d42007c0b289070b9e045455d89c301e20d442c68ac10f1208dc7b14351920e2aec41f90c1152e06ac48e41658876186c5558a09153e03940b286530b161784546846d0356249c494891f113a45bc84f8a5f09b22b020b2ca8d0876186c1a8816513f62a5a0b2c71f002e00a40cd8abb1bf21c0c29c89a51526276c0d3816524922cb20b2c6a70d3205924d2c9e702f210947be823913850d4621d861b06a124664c08e5286a3134c00b8029033610ec555844306a2279c11c8dc8910f1fbc3f882cf0d230e0c21345fd877e28da212c53b249d0e263f78388869b17e411d40e594260d34072435193ce270c5048aab152e2a3461b853508da110c347434d8d222a7c511834d06a210942e38203110e17f436e8cd11232163600b802903362a7c4f389c314122aec555854102f2163248cc43b0c36289452445fd8bfa29fa443ca9f14460d341a884251e591a462fe8a9f14460d341a884250b8e1a442be8681108229fa348ca9f14460d341a885c7084a17f483a8ca90d221be642092de8d23005c00f809d004a03844e98a7513ee26d437c8a728bfb288c3488a9f069a0d442128f2d0bf91af616783830c351a4654f8a23069a0d4421285d9040637da212c5d9045e10942fe8817238a19c44c345fd93ce005c00f89c3158227642038abb195202746c58a8c898b0b3c697861a86a3288c1a8881711fa48ac4c3867113fa43121a8ca2306a223f4212c23114fd0d46511865f1bf617c42fb834d153e279c55589eb141103960728ab4869b288c50980e5058e2ad20c3c91913361312072ca230d7a03940c3868314e109ce11489a6830f1a44072818714c627444fa863f0e6628a20cfc1a9124d061e348819f045a061c443834d002e007c04e86a10d3226a4312842904fa1c54139938914820dcc1ed4187833e2a7c348822d06a20d344d2818713510d4629f8350830f108c00b802903361f7c1c584250cc217f42f3865f0cd624f43ab81871016205c6fd8ac107c2086c6c78820830f005c21180290336080c34c90cd223e061a4d4c34d140126961a6862514010d360cf822d0d220d3421288878cc22a7c3508699063e1c5451d85871ac642321a6c19f045a080c348834d110d0fb645e83850b550d3621d80170d4e0094350801f056626949e083e307da0d3416c82d701c21d3c3c4827d1a610fb621d80170d5600a4703834303320fb431085b0910f273452293db13650d361bc837b0b6109ce00b801f013a1a8434c8715223e0f6c51589cb27b626c20cfc43b11fa4ea42e3819f149228942d788bd22964f041ba8c64833f4ea48728691003e005c04e8661153e1a8434c819f063e0ba418b8715148228ec2c38d63223e3c420cfc017003e02743508699033e109c13e871514820f6c1b99389223d067e35586990fde179c00b802906860f1c312819f1b3609cc1a68a59139e28544f846919426080c9c08690827710ec21e84b3027612e2348c9e7110e1f7c2f38a9f08761a442f985a9117a18e44d4866513732504497897d132d26a629f853113711a4654f86910a7e270a348c9e7002e00a4012801f149a1a444d4863b1d6e27b2526c9e71d4e25044be8a4d24c62cb2526cea7128225f431f92631d6e28ca443ca01110e279a512c43b005228942d5837d070631941f14a25a782452c172815b084d221e2f985e70876221c51285aa910f05b44434a258c7228943334a498876005c01481991c0e16ba500c9e714024284512c941125e4292500d3a5140128560bc92008d7b288c35e8a1381ca29c235ec6bd1426261c4058a7f1412254449e87570e851af635e8ac0942740fc5264997a14a265c5ac4a118bb229a235ec6bd149927f6179868a8ba320fc2e883e305ce10a24fdc6491152037a483c5f70876005c21e801f183615dc25a8239046e026a2e8c83f218905962e88165120d14662a0851893d706a41d386530b16178c85d8885124e11b454649d993ce0e9c36d49d7929221f409449c7a28e4ea24ddc7072301269640b865d087e164c81f863692c305e45074907887610fc2b986490a0d1fa61e094148eab21042be83f68e7b0cb41cd471d840633422d9c63f03ea14fc07885b317f64e1a35ec817207e261a2dcc239159d03960728a0882d30efc55c40e582d218fc54f85e701ca14f43328941125e4a4452043f99bfe12ca1e7c811247503960728aba82d32ad40728abb07f22aac0b48a9f07f216e44f385ef0876186c3ef8ac117661d8c1d793bc82d32a7c65783f9079a10ec012801f0dba20fc5118aab059e186c9cc81690472270c08a80f11ed60f3c7b345b986b2) (ReplayFast.packedGroup 6 0x1db468188850b723364586492387e60a7a3b6c3b727990d6e14f835b0ef21e1c2f48177102e1db41f98cff1a1a14f485a894112fa4bea3b6c8170c6a06940d382250b770fcc611445d961a1554686435b86b6117485a851b928225f49a6445d88ba1de440b83f31a19117640b853d085f0fcc67f435b86b6205c1f980e90bd22c340818c23034e48121adc0e90f0e1d7440986310c4200a41ad852d0aa214fc2a585551ac234e454e8d4926361db21adc5e902ee205c85a83f3127a250467f891512fa146c2dd92fa853f26a45dd8cc7053e30741ad8b090c6a1c845b486dd19d218fc0dc8cdd0a7e3adc62d435b9352331c31a829f2702307214fc9a9198e2eec40b8cc50c6226f4667835b08ba2da40d385ed085e102c4918ce9053e153c29b8ced19ba4ac43bb85d5106d248e11c83c7085511764de8ccf1352331c5dd8817198a117441e883f19da33a431f92d90cc511764d48cc7137a333c40b8cc517762974310851119d218fc2f28c5b0356102c9f7829f19da14b42a183df19ad0d6e4de8ccf1352331c5dd8817198a1884584835b08ba144467492d912b511766678817198a20f441f8ced19d24b6422e47338026027a1adcbbb137a333c4d48cc716d20d6c217c83f19d218fc3998c5a86b72da40d38b09137a333c10689a9198e2eec1ad8ce9047a18fc2398047073e10ba1adc9bd199e2da42f68b09034e205c662892319ba4cfc1ad49239246335c39185c525c5248e58489bd199e2da40418bbb102e331440986211246338c4da83c7075e490c2058ef8937b205c6628bbb03ee26a4663880b0c4226f441f90c10bee25cc2888cd70cf22c245b4864517a6157c66e49bd902e33145dd8ce91373213c938495b8c7e256a4d4c817135244024dbc22b284926d62f883d88de71bcc23f49b38bea0f624d8c2d7008d26a640b90ee934f0c1457149a5908a210c21191c89347129c90a495584ca011a483c2e1008d240e16e804691ff05e45b64887827236aa433c319008d20a636584b48117016408e808a8fe30b7c02345c18b7e17023f7d00312791ed65d886d711791e0613282de89bb123426e470b9e9a1c2c7a747359a2e110c692470b89b63d2a1b6cd4b06d90d8e6c4836106be0d8c7c446b58d6a1b7c06689550e151b1620487b48d7f08b407b43df87be4c3a123c5ef18c100fe01f82468d4f17bc5ac46a18c7a4b32312c5e3221117f62f88b1c86bb18f462440ed86ba03b22e9c1371e3d1746022900880c71f4403144e58ba600a2077c2d501dd0306060873487bf0f7c01444398b76139202ec43900b9145629785148b9f17ac90945cd835235fa2d3c65510cd163e2998a908b1b17ac95444f18356379226cc20718d112b632093148927036c73a42c38bc20b0a22ec5e5246110ce2f4917c854b487493042a18c8e38e214fc63f18250a6e2a5941285270c2c8a4841d0c0a23cc458932a812706c404980f6848f1b1447f8246851f192c22e428d8f02418a143c287051a0a94150829f1dc90a361438ee1203e0a8c8164287850e0a34144828b1df90a361438eeb0522411a143c287051e0a3477842438526090c7d78287051e4032149c433274e0a4c14d9022886740047ff82a12009090e13f82850485109635f909087f317ec04b81e88723142c2c384530a190df634b91d286531e1c73c41b98f0e044c8228e79105217320bfc7870362044c73c822502cb17548fb4149845e15cc457413b846a17e482d40e584524d8c62240df87e6342204dc643019205fc105402981ca2824014809b12a224f488290ab14fd026e0728a090052026c06f8a7f13ce17bc1de81f5087610148a2888f1c762aaa06fc20d161629da04dcab5153e03945048029041a009400f91c7022a29fc8e389c3238e026c06f8e331575026e0788017004a038404d8a970a6a032c79386771e49026e00b802501c2270c5fc8a96811308cc213842b0652210a014c08902761fa4044813b0466282404d8951128224bc49e91050bce284c07281f50d5600a4703834323ce0524312914b0b0105267e98391100904ee504809b01ca2a7c4e18951127a441407ac1f51469033e7ea83971f71026e0b28ab48113039450481650112026c55a85ef10a22b0204dc0cf13b902265098817153e039450481650112026c21d80f50bde069c09d883d156625449d283af12821f7c4c2892f12fa05b44cb85b10b8a17cc3258839151612b49178a948277205c07a85ef013610ec8e285c5027626e44a8413b99fa2aca07accfd13bd026e55d89e7156a25444a0897d24c64be49768ab081130594504808913ce2ad431f8951128225f493193ef146502263c58165011203d46ff85f30876005c21e801f013612e207ac0e5041a08f400f8025022a1e2c54f843b002e02746fc858701ea3b2c7f98f611b663fba07ac78b153e14f454d408982ca1e2c50980170d421a6400f837d0112471486293f90e260c742168429073e03d465c80a120c240d478e8289146e3bec51540f58876169c2b78ed481131e2c6ff837d0cba1e2c072820d087610f4350801f011217cc2d3813b0972052413e8de10371022654f80e51412059465c81170ca602244ee8a8907f217bc0d3846d120638142118e70811314f44a88941121224f431f85e70ca610cc9a381ab075e0eb4a0f89d5134603d4079846d0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ac9f78c948c9f111c4be892f142e310c41e91c50c9e431460291c10ece17142ea934b186201ec596856f0f524bd2519cbe917023a9c4a0897d269a338a432c407074e17a45194009901a0a244328008949b4fbc64b4a458c7e0a64521cc3f14774fbc6024a378bd21d0c1d3872b0352266c4cf897d11620724093866a94671cac20e8603243d28ae55b934a8eb7216c3ad8da4939b0c7c19749a991fa17648e245cb902e172a340c22f1e2615f431186810b8e4e3245ec77b1b9d21ce98887668b97080c32f91c50b9643123f7c3f11d25017e20281ab00be1fbc4a847fd8a5a4d1a3dac3a91d151cae3a183a723611b3e29c83bf241e28ca049c239225617c432389cd01261a561f687b481270c7432388a9139a17c4049935f0d23011c0dec2e105ae38fc3954093847244ac4e68dd50ffa024c323826f0ace164432c86950d2236bc0de4691847244ac4e68dd50d221ff234ac23904de159c9cc86470d2a1ff43f686cf0d2e44ac4e68dd5012621ca3fece4f1456063c2f8823904de159c9cc86471152273489589a90d261a543c4869b0d2e22f402884e50b2219643fe88ad01f20bfa515c5f10c8e273411c912b135238fc34b8695117a393c028809304de159c9cc88738b2219641d0858f10390fb65d883ec815321cc05487fc837b1f4c1d04093847209bc32388a92732139489589cd1f4e28ac04981bd0ace33bc6768c1d19ae333c3d18cdc8c1b49443069252946717b404389ba8b1f4ab402341bd847244ac2f88647139a0d24454939904de14b42b3858f037a09ac51947b5a7b21ed46c29272946708e48958647139a17c402391ed255a1ed4150458f939a191c4548239079a09bc2b393992256163c11c88a921f217c41379399139a14b42b383f3037928ae34d8e1313510f3e1e784c11c4106f66878cf71a1a33fc67d85eb0e06061c962846d0b4e242488b81bd16d909ae2f8826b1c7e26a22c7cbf717e62f545e28bdb0b1e2f92514c5f9045606c40f44a258c923bba50aca6d140e0fc453d4a13a202331a500c243050e01146df49fd820615a49da43d5809650120bec3d502fa2cfa4fdc543281127de0aa804102a525662fa81dd16511b8e34b914280b7016c371895885f327a417c49f5887a10fc291802893e30cdc27e49ed93d21f124f5c5ef1fc11bae3e286eb0f9127a63bd8029028d009e00a802703361e62450c1f5034e228481348b38ca622ca4efc0d704e127764ee828b05123ac24eecea905463cfa4edceab1e7a0a447a249d99f623f320d0c01b001e06824ebd28d09791bbe377871488cf013423343a187424de49b249d58566011a3c1c7830ff6235220cc5550bce4a4420c885493a70efc9bf48e183d606bc47048b79396266a42ccc9f0e0631ea00fc21f0bf2007c00b802924ee216433d485d8042500a42cc55f013d17fe1f191ff07d10f4625c858286df1a5c138436586ca296c1e88fba83670f04051411b836617fa076c36f254d01669d283af0ed205bc3b3805910b2217489388b701da046c1cd49d187820e2a327c8170c9d22260bc88892175273e4eb8314939b08e44bb49cb92fa17340b686a6938b2e9c4dec3f118c5172e2e593f2936b456c9d949a98c363c54727495b9f8e3b2c0908f34926709bc21189928f5f0ebc1d48b548f531ea43d784ba92470cec3ee482f805224cc3c4482b845a3222414cb2d25ba30c23b6c7ed11851996409881510c6499a2ddc5f1278516e641487168b67094412982f888bb4cfc963442f801e49021eac18102ee2dba1d0c01124510d5e6388dd8865f20f49b8429f8f0e373a0bec17d179103961db817d0fce3e6206fc29f102e037c5e2832f01ca2d241d08813068226a45e586350c4210bc5f783d506ae20f45f985b326c62e5c9c0845d0aaa2b8a2d9c5f31df62f521abc0df102e2f144098341053e0cbc072835687ab2d241d0819d078e0f545f445119c7e0b043e0445d8bde322c3358be922ce25021abc3c706ad10be06f8817178a26a45e5829f0dba091e9b18b9681cb26a406f8bcb0c6a1c845cb829f102e4d8c5e240df8c6a091c06f87211245037e12380e513520a7c4178817085e20fc06f442f902e188428880de86b720fc28843578746419a072c29f102e03942dd42c18d961b2445e40e5848e039414f89230c7e0fcc02385e7074606ac18b82c10cca40dc49e80e911ae0bfc13a839b06ae1692160c81707460b0441e8d0d08ba3bec0a28cf6858314b440b8631106e10b42ea82330a462c3429f842e848f091c1ad82c1053e0edc40b8177130a069c2dd4247853e205c49180df06b60a7c160817701ca205c41f85b304720fcc6118b0d03ea069c1238885220a083c96380e9208a10ba2d9c0e5107e188433e85c5106d146e0bb937d1bd63e621adc29f1352205c8f282c10dba0a7c1ad881701bd0d6e28d8ea685830a7c40b85b881cb0a7c40b835b0b72205c14f876d01be18fc07282c10ef23432160d3ef18cd039640b829f0eda248c41580e510260d0416040e5902e16cc0728d088b6708cc31a8721102e16cc1f98b0c8b671d7440b85b30f0e10ba2d9c5b30b75248e14f89a9105f205c8f2476d853e26a440b91e506b620ac14f88170c4214442dcc3f316d90d6e417882b0eba0a7c4d4881702ee0d6c4918cf11a121b7461181a725c638a467f8d0d231e) (ReplayFast.packedGroup 6 0xb82413c2b30cbe48ac17e82f70b8e17643ba88ac8e3f2e046b38a1708b914760b6898488bb340c5f48d6708ba2e041558d6e88bb11746b3883d15562aa45c08ea7128224bc3b480470df633cc197c3250e9a0cba22ecbe9170211746b3451b94b2011a22ecea7128224bc9ac83919ad64a4464a405782da068a00fc01f072229941c888b700ae30548e4801f188223f42e38cbd118e2cb21c8c8b700ae30548e4801f0c9232141c894190bf219ec296855917d22cb469d81f5041a11746b593530a3a356222ec5eb1ab606ac22e4391970222dc02b801f0c9232148e48d3b182a35bc6b5922d1231015e45b80571082007c2b890c1046e192420993050e9e0c941c881eb8c6218cc8664057916e08e4596823700ae2d0c5f38dcd174d015e45b823700ae067411b83c70fe608c40f58b81075e4d4c67185ef0a3507ae11c8b2d046e20fc86088c680af35ac2698059116e08e45968231046e015c54b8dcd1809015e2698059116e007c02b8239165a08c411b8d6f170207ac9a990c1134a209a02bc239046208dc40b883f106643042e28b190e461c7c02b8c3e918f07ac6b5471f8e3e2cb46da91d5128e1c5c78e8dcb16fe3b0c6ab48299b42325200fc01f1a05209e4e58d8088cf16e425d401f803e119c45b8649104e50642fc8237165a41d433d8be715462a9c6b685591aae497461f81b107e633849ab8721078202ea413c8b7003e209c60a8d6a904f22dc00f82311052231c420857108264c143a783250f8a1d746208811081e209c4cf84df20ae2e02463cb7f180630fa414c8b70462119c5c18c43034e29ca233c01f116e35ac41f8cb71dc50e463e4850508ce142a0a4c101029107ae5c092dd1a75007e00f804680af20a454b401f80ae22dc32494190bf208dc1ad867b239214b42ac88c707220d6c6b7801f081a48844cf84df1519007e11b85f9036249dc0f580eb003a007a463cbeb179e2f7c32a8703030e11b495188c680af015c45b883f2182237c1e38a9b26da06cc4a38ed095371e2c38b83c7047206cc4a38dcb1e39237e02b88b7107e237a45bc4d310c301646b340579ade015c3c584d300b22a7445b91c915360e7c54f881110c21c7c9e84a9f9b96096a54dc4d300b2015c54e878b1b3622de54d8231153e22dc21190c10366251c38b8f1d1e16103c5ff4a9fa57a2d3245bcc03273e103445b4a9d96fa096c3828c90953708e41168b7d1ad2300c61e4a959806310202bca9509a6016466f8ce516ca4684206899b133e24bc26f8057182e08c48e48e5319912a5e5be823116992a561f98be89527179c42d4a73a29e35ba46fc41309c24c14215405980b22fa23adc5e70eb5216e96c885a89434e749468222849b18fc9954059849a28cc02c424d849a01646a68a730f520f3441e8a93036208a4390933711be4e7431a87f9068e20d417984a0952720f431f8a93063e1de427085b307be14b4334893d25c23042549c3c11523037c67e439187820e42547c93d220a2a32539c059049a29cc1148a87872226ae4d58046849b01645198b81150e2cb4753894112fa0932543cd4d00b22e04753894112fa24f488285e9150e2a369388c4095134bdc6274a87863a4eb41168101150606941cf81c9040201ec91e4a83863a42e2539cd6f10ae310252ec63f16de21bc5c14a3387e234921c8c3f319c501665f48d031a9a016452e8a730cc22a0c5198a8911ce33548a38b2d01d2044c543884d008e18fc473802919aa06c410189ad0cc20acc81f844707d24a3c318819101ba098c5228391060606247c581e100aa082427b8fa095173e3c6534a89987e18fc51d4a878aaa14fc6ab4a838cc2353451989ad1882239c66a9147008e29de18d8113005229dc223928c94ef1d3c53ac0dd199928ce5198d2494e729748f18d2494cf295c581849294bb297402c4a658d063102531c75d1a61297e295802894bb297452f87a98c7e1ea252fd2ed1add29763418a531881296e4b2849294a718fc5294a59862e210c2144a538bce46ba526c6b10ea2392a522c0dd1ca928ce1fa8ce281e71d3c3e040599a9a28cc5c0805901e6340a4bcc0db23d903ce0798be881a7034c8c840f39d4e24f407982031a4a254c6b78817219a011a4a9c3a70eae235c0d488998e86101c1cc880b12f103ce5f48ea7127a441406ccc412156349202ccb8101e62efc753894112fa01646108c630352299c53285e907564d2c0e48b2d010e08b49c0810119ea036425e4059835217a490282991a0a01640748a6507be254c2ba889894630acc91582fd05ee06dc01644f981b60adc15491ec81e72fa45c084f901e5193e330884289f33a9c4a0897d04064e04596824da69632520bac4f905c103ce5c0863f148a193c5218a450c9e18fc5268059835217a490280e91d4e25044be892f127a235c31f8a53075e4fbc9e687691b960934518817500b2433c0798c8694a706a42f492051d4e25044be892f127a235c5508aa519260ebc9e6934b02ea016459680f31c62355a526ca4d1ad9193e753894112fa24bc49e88d7035217a4976864f155e2ab490280e9075e4f34944817500b203cc6ad4a45948a3a9c9d287df128225f414c876700f624bc3b486fb075e06a49e6816d127a235c2f48c05269646fc4c88b2d18620cb42ba9389222a0e3250bc63f188245fc9a992ed0f53)) (q (ReplayFast.packedGroup 6 0x4762521c6d1096d13d632190bb09ea189251dca27273a00a44eb4a278652044c2ec8222906f20dc41a85d9144d28ce8e285d9245520a629a8828942f3ecc7e482911d8d27f60208a5501c10b7616c8e0b05b9218e3c3802910c5277e8558898938b0fd458449bd88260fd450949a58c4608724a9c3f11619251e67f8cf721c233ea48cc3f11a1123961f88d0c914f15cc58c489987ea3072430c3f519d11fbe1f88c228f830fc45b647a987ea2da237cc57111c90ff63bb89fc80b3036402c83fd1ca2087a1fecb811ade0b9c37c83fd18811be65c082e7043e080c6b786c7879a06a420383f5066a266c0238743056636da14dc7c30cee1f0202cc2e70536016400f8d6712a224f446b87570d8e2e0c52e8b6b040629a40d283a911311b1e17380590536359c4a8893d043e080c4a98d6e8537007c02c845f043d016602c829b1882007c1aa405985362cb400f8b6f1a4630a402c863f0a96069c9688c6e8537007c11f8159188103666b580d905360b9c00f821f058e31048e38e3316590a6e17380d910c219143d486c7165a0c2c06586f91ace0a6c0748fc114751be632286f88d8f191436387ef19aa28ea3f7c6c727de26f23d4c2e7003e08345eb82e7022e1d5402f81f5214610141d481ab113a236c89f8cb28eab0fc468146c7987a3354363471d83ea06a41fa90a3080a1fba37cc6c727de2712363c3f11a01174e43c93f0879f204432a83ce8a37188c53440d9970235ac173801f0a360fc406c85d3165a0c2c2258d6f07e2340c326c9d50d15174e1f8874b1a0503660d48c4101b20fd4825451b83520ef400f884d1ace0164753932707e2134c49e910d1a0619348828d6f0b96036227cc5670f0e229c2ea88d488bb0c6427c43fda2a232521aac20d04760ff2173c01f1a49087e681801f146504762f7808322b1007e00f8be8817f08cc3aa401f803e02fc532811c827f0a8c8cc401f803e353408e821f05ce04fc1aa8b2c827f007c6a680bf023a087c173813f25da34ec2a19409127a441422e4355a71624f488292ed08b90226330808885cf02fc08e868318820d5400f8d4d043e0b9c596938b0196152ca108941125e179c0768ce286ab087c1aa8661017e0f0428d445da13e35ba1aac11d017e007c6a6821f0d061914521821f023a007c6a682e7165a152c065942102da02fc1e081ab206e03a40238783088e0acc18b938905fa0ce43c3877f00521ac41a8c26503120b62173c01f017e047410f823305ce19841a842e7902e1fa402382b3219a0f8c10283430d2e36748f689df2559087e10f80bf1ace08dc4208dad07ee1884311857d165a007c6a680cb023a43349f1421f817e0474341801f1a9a0b9c10f85d3073e0f046b3845d165a31046b78ce326a606ac278835516c1117605f811d0d06007c6a6845d0e2e35ac6208d6f26a634ec6e585450f4635642b390808ba702fc10f8d9b008d16f69ee82d885cf02fc10f8d67107e047464290c5085a0b9c9e0421f846e359a08ecd030b7a02fc10f811d04e64cec6b745bd817e087c08e82290e42188c6d68d66872308a4647411d9a06087c05f8391023a08dc420831f257a02fc1f98f17182d0e4610f80bf023a17e411b88410cfa188467e8d6e823b04745968d67003e3534547938a843f340c1c885bd017e174c2fc881f0362197c6fd8aa907e6338c1e0821e8ba74cec6b345bd8b7a1b746b745bd8f52359a1c8cd0318824af405f801f1a9a0e4411b8d6b188235bc681865706b620fc31088351ee61d746ac81ab08162474596845d1a761c5c6e58d330bd611b474085bc88bb05148ba4391823a2cb46b38d6b18822a4c681411d817e08cc5438d02817f2fa422e811d046202fa08fc74d0e1e1f2208ec11d017f02fc37c845c823b117405f8841023a1dec6e78391063e15943e293010d8e501c5c88d30823b0e4408e86210c464334a03411d88ba02fc420910f003e35342e98b2d0196251c0518eb3023a02cc9dc8114823b117405f8841221e007c6a68b2d01960c7c1c8811d05660bf417b8947014600b4759800f801e40a208ec31f01c63c9c7a3811f023a3d5c8ea8eb28ba702fc22e884104724b7a05fc01f123202fc1c8845d008e08c447e85d70b8e4e7438e820326ce43341598d9b062e18841f185ff0cf60dcc2c182d705b2174c6a3942692330e4487280be9053032c32284c109a24a4a05fc0bf1701169e41f842c817f02fc5968d6b1052310205fc45d0722169c11c8d3b21f2188431190cd017d169e22e8919107e08e400f8d4d1ade169c6ac85671ad635342a293531fcd169e62085ed034e169c6b5491988ba08e479548c78a8e00121ebc04505ad0e4622e801f07ae08c41c8884118362e0469d88c7285e3c4a463cd4d165a032c0418f3b20663b421c8cb8108ba0f5c36e8d031ade17bc8d0899b125e0e421ebcb811232269400f8d4d0c8a11744638a17165a340c6b78c41151a06140d3840b075e22746ac88db17a60f5c1cc4a1788ba231c420801f1a9a08e42be91c31ff235bc0c28d590a5e34ea463c45d003e35346b7883f142e2cb46b58c41118e069c48e829f1ab1285e22e82392386340c6b58d3b151a4aac72949a583ea07dc6104919952a340a22ec45d17d1237e065829a8e3f25f48bb445d9702359c22e871f0406007c6a69381165a1a8464a48b78f6e) (q (ReplayFast.packedGroup 6 0x459c44e90aa8b771074181804717f616ea1f5c0a9030e01f42098b8b0d4a08ec5a7832107d60eec5ae43eb881207d44f389e3008e0acc91f81f121660fac60846a5815201f4117804717f60c6c2dd45d3a7120acc19b8acd05f916ee51280290c8e17c42c893890566095419b8827020e4a346d893d905ad02a64de8187243a02a43d48aa11132156e2f781f51bc610243ef8e3d111d02a632385f101521f7c9e28bd2815308bc90e80a9030e01f451287a90bde2a84402898113061d5c487849b07ea011c20b8aa51612335c66e831b0566206432284c10a6a2ddc6388e4289372a9c41140a9937a104c054823b00fa06d64bc8046815302a499c87a88153080c209807d0be229243238ff7093615c40c386590b224f242ad85bb1a7e06d41f3881913d202a415f80468ab737f41f3449b8ab618d410180d304750afe18d8d30830f01f42f8883b150e33044c9857d030e08ac72883f10fde174c6334187857e01f441d81850be22a1c209918b030e20ec8c581850052285460042bf80fa20ec97589bc80fb01f411582bf188e0ea42028c11008e2d7c47242bf80fa08ac11a86470826126c42286a506160afc2d687df17b20c2c62583a9080e1b6c6198c3b0bd639ac61a42bf8c8e08d411582bf0d4b2cd457689c5245a0ea45ec81f10b5a26043c88e72893701f411582350d4a1d14185809117b21fba048c30b17b2065416784410c8e16b43f587ed06b217c450f849b012230d224dc3a9143e1c0c2f585531e0a262487d849b00f607b23a2c19506b2270457691291642254c048d3b301211a9611a89c5057f0c2c5ec80c18456226205cc0b90a0d024632391ef032a0b3c2d687eb0fda26b440b85f103da218c253809111b2214c06041ed8f062e0435885d9057e07b41bb83e280fb01f4472807d0f820fc4352807d0d8f373463346a580fa1f0403e86a500fa0fc438e8c228d4b08bc4a9444ba156308a1d0d339186901f6209807d022e08ec1018bf907422e243638d748743104c42283a117160ea420983c922e50e86185844b1b9a32821abc3bd0bde09ae2368744830f080c40b80c080fb191c2f8865908262fe4422899304d608ec10181870e522b445988b3506ae157c5908407089601f43c7908486af2b4459a81870406191c2f880c11016459c16dc99b0e85061e20988450be243043918ad116622cac59a8b21077a445c0c3426b882621144c986470be2229c4b985670296050c13583ed008e191c2f881bc84d7191c13580470c8e17c432c8591056639a416d835723e21a9440c83a097f3104c609823b130e2fe2609c22f0752304c60b8379169e307e2028c1116be011a1bcc6470be2459c44e8911215630e46238645008e13e49c482b3063230ec29984c11c860dec1bc9272982f305c5c48b4f17b20c1c5ae4c178c8e17c499c9167113a42ac61a84971815304e3d489df8c8e17c48b3889d13bd09a61348d32982306ac65590aa980b1fe43b84c018ef24eec80988368183191c2c8865901812aee2038aa52712202c1968aba97f3080c32385910372398a4c3c2030c8e205c4c38e1917f12fee3a782b327120c6c18682d906f2393a5fcc2c70406191c2f885910cb2205c5fc8637032e132c8fc928f031e2fea5d1c20317452fee19b91e897f34f24965471182022d9486841cb846a072a1f5c75d10160cb413a8e9b07d50a3e1608710832f065c1474beb9e360012060c63701820fa2512c1130ef615949da44a1981a1282069c5730c8e16442638a2501fe08140698f5f10a504d618d813485b74d7c9ec82da97bf132c9d9844f0ada06344384bb389822eca560c31b14b9199634c86ab1581130e33284c297af113c2714bd3a712011a5dfc2351c390a4e20282928e7f27a439f4a5d856629725d9c52f242d2e9e0c9828e97230f8c9c183e880131fbc1e68b4f0012312a5c1c16d26f92e0643188d48e57101c3954aa7954e011a5bfc3a7264e0022432c3f319dd1f3e0c6819325190026753894112fa24f43ab88d70bd2101c1d381a910ca2dac1ce87430f9e0e640e4816f00112df611394308e53164471f872896df1494014445588aa16ba5b5c3a727212d96128825305ed2d66296815096ab15f493647ad8bf22d5207dc0fb0f59296e52b91c914b51be632486f896ab15f458ed19b0cf51eb611a81b10f5a13340148b1c969b1dec5574b438ca64a6a58ed1410056064451445d3961a33dc67d90ab060a02142a385d3113d2c661f88c66959b03f407c80d104c63c624bcc74f12f12b064f4843f260e00a255dcc4d0e852ae6159826305b12ade02782e0956715349f84a8d8a9a177c042870708864fc48c1849a91e3101c1858c0b07520e9436d88eb11e230ec3ab8879104a1d741fd8c390a9a42b49f880e9010a432c61a43fb87f64b540748a8d18692ac68de8e6a955f15643fb4aad880e25841d38e2c9557035406e91f9251d0b7e32482df0a1a142c2b58964841308240974aa9954a011a553c80b154b080c8664aa382263f02550c3f519dd2a7e1f98cec953b22cc4cc4a9b87e2343a54bc655213e06ac5924a8f9aaa2e2c5478d4292c3178c4b04a958e96312a547c1a9074e3ba2546c55302592a1e41d8ee28eef1ddc8b24a738e0e126a4abc5df12ad0aa63a882a894cb16742764a5da35a34c23cbc46d0a5e1e5a52ac6490ab2) (ReplayFast.packedGroup 6 0x4e240a383731f850a0614083fb8752307a140c2810f56162c1fd874b09f22d3c1d48c3b0352258432984f5110a1424220807d131a11ac2368af5186a105e37d85f70af212ca1fdc281102e04bc5548aec85030fec209884505010fee097820a850304bc3d58b35189608bc4f7936d151d082e7288a951669061e2cb8b7d108a188c482412f825e0c140c38b19060a045c7288e2e830f115c097cbd9082e1eac09787ef022e061c182820b176e20ec717420b830e0c2c1f8801d16da34341de820a830f104c140817f036208ac9ab80e907e228544de8cff147606441fc8186850300741f887c1077a082c36388e4841720ec71491a70b8a188454381a91c3e13ec27a41879c1233da097c64d025e0c2c7288c46825f19346058817008e0acc1f4863303e60fd43268c1d27120ce40c38b4f075226b42fc8e51188e1e0c5118a1f0c86178438292911306262422690fb10f225c41408c3b0a8245ac480896f186a1d7439c8217218a235439b85d50d621e04062820b02da4a6409786770d9612ea140ce51188e1e1c46a83fb0baa30e4140852a825f17e47288c470a8245ac480812f186a1d7403d90c511aa175494c86770969061e3268e51030e311a20bca9b18960b1c5c587ab02f217845078509131a105c6ba92911941105e3d58b8b02f21784507888b10f2221446b81a9077a2a6c0238aa1144a4e2418d8aa51aca0cb419b862d0732209c20b80e914ee45b46aa47b38c9241d442289b68f5b05b403d8a288f57007406c87ab1ca21d523d5c01d1add1d164d289b68e033f5c16746b983521c0235ad2430bf91ace2be89528ccb14d47ba4625882242ca30ec9f50d6516ee28b919c8b2f089c3d6455b907a4f5a268c53509a1145e21e86648a2b08dc6d6437b86f6368a253c6430c490f1611c9330806f1ae401b4379803e2f221acc5f5174d0cd60d48334865717bc19542698bd61ffa125c5ef132d085e2238d06833f18742cb40cd8bbe1452060c5991f7d02a632a92ae80fb17bc0cf401d815201f420980c1003a05643f740c1818232ec00e40c1803a030403e826f0ace15f489580a907e2343467f8cf70d9e319a060c0a90f810076054801d12a502a61d4807d159e09bc29686470be2104c05480c1019a072c4bb912b177e471c4228c35187630e462385eb0e0609a4782875d1312235487d85d92302303403d91f124f206541e140cd803a191c4e28aed0b5a2f6420290ab03561f7c44e892f11b6200c35a839c818302a403e8acf0826030442280cd12ee05645a7837913bd033600e8aed0e8a2b42060c01d00fa2b3c137857d10762bb4568855b166902a6163801d00fa2b3c13786470cb2164420980a9174621142be8ad1166a16ec4e240a9959e09bc2b880a9108902463828858803b0244066801d11ca38cc3f7401d842e0d64209807d159e033442281170c8e00740d880c081230ea4209807d159e0334422821711ce092c185809117b22262125cc1f188d085e10b824b077a1f02125c217082601f456780cd108a09bc2968647078a092c1f889bd11ca285467d830b0196129c67b88bf106233fc28b8a3b0fdd129e041911710ee04ba1e2c21700fa472412583c507e24b7467b43c5819a2392125c7c1042f085c06687451c662e2210bc41300fa2b3c06688450152311c5a781879b9a302a066c11700fa2b3c13786470be241d42bb87b70f7e033405bc3ed008e191c2f882e105b202dc6d84147a77e011a066c9bd00fa2b3c137883b0aca15dc066889903ea0fd45508ccf19ba17ac10b40cd80fa09bc56787b70f761eac16383cd082648741e28fdd1fb63f7c02380cd12ba234412582b31f7900760ca82cf04de191c0d88a29181a129c04f801d00ce12f2060cc0d1476095412782531c260d949a193d28153191c32c8591130e2e8a03ec07d0152072c0a380c10c8e16b40c3822b15da10243ef83a91b0242cc5ec892f10061ad61458afe89db03a4078928919fd051e1d48147015203040ca82cf0c8e16b43ef818700fa011c7468305060610240fa84410f1607c46c0922d247e1d74497890d0c06184c70b88030bd61bec35a829b0e9e320c06584ec828f02a411587ef015208ac0c38407028e1ea61828c0a828f01f4054822b143e0d6406086470b5a1fb43f587df032a0b3c3d48147135a1104619841d0bd623b461a890f23de15dc22788d91872404461d47a98776302a060c0a900fa072c4e28ea1008e061c060840907ea01f405487a90fbe393c0eb81d9063641c477c9043024e2f723d4ce8d060a316a060c0c101511a960788e24830f02a40c3822b189601f40e58b3517b2115e1828ca084d70c6c3a7829a831f1f544d940a98152063c13587c1077a156c3f743eb860a319a135c0a9045e063c03e87c107e22c341de86470be2101c8b381a90e0222544cd8911083a1d0c30b86030c2609ac4538cfa84d717bc1de8485267233fc1358cf6831f02a40c38a9a8153104c352823b07d60ef43d4855b0152191c2f8840722ce23bc20e80470566302c2f8864722ce266c412875d060606a450f8a23092e30d43d987df0c36393c22b816d031e1a9c07c888505f6235c9cd47b3835242943d989810512235c1ce45bb877a0f3420381a90e0216ea453c0cb22ae05b41678e4f08821f7c27381270f651ea61f581870d4a312c3a2c6470be2)))) (q (q (ReplayFast.packedGroup 6 0x21340c588330b8a176428d9166831705540dd801d0826188431a818b14d10da60aa801d082625142e2903f22cd078e0aa871d003a078c48c421d843a29a42e385d91b4e230a10ec6230c6a367c46141e382aa06ec00e841308be31120c5c155077a171c0d2851d118500260aa81a903162dfc54d81550352062c9868951128206ec1de932100b21c7400e8413207e459c2e390a90011062e0aa871d003a31146848155035200741de8abb1ae505561f8815503c6254449e91050316112a0aac1e312a224f488290ab008e05541fa836903c625444a0892f0316087400e83fa8893286c9f78a0c87f74e2419c8447075226b42f38413109a0fec40b8945218a17142ea878710c6202401482650df62ffc10b84b90976114436892ad0b09055602383f503c6254449e91050316055485583fb880e312a1fac04707ea078c4a8893d220a42ac0f18951129223d40c583a9083a311c1838c0a87eb0fd48f181e287eb0fd44bc81e312a2252447a8941125e179c0c5821d075210746058c391c36466409f8c35052e40c42bd8099187614c476c43f583c625444a488f50316302c7868aec8777295c61c436983c6254449e91052156062c44c41e383c60ea400e8c1f12310cd61dd880884d702647f141e3803a31140c5c21d0316078c19a826b12a22504497863f10de254c0238c67044e040418c83bb06d2239470d917b19ed0cd6135863f10de319c4a8894911ea101c78640f3863603ca135c40712a224f43ab849a83c7062c10e801d03c6335448c41e3803a246420383a904d6111c00e8047040606c45518029135a4a3c7e0810d11fa207c32f8413154a211c5978d5f0c5a41c436d81e31ae2380419a43eb83220fe213cc203251d062e10e818b04f10f969f78af083170f941f589bd1976254c1f8817f0052254449f90dd0c7e179c0d8801d08260fd450a80470eaa33fc29f83fb02da06440c585a1251e110431181f30c664ca499180c519f614343a78751109a130a1fdc951128224bc2f38e170fc20ea440483f1127e243c31f8c67060a386c67b83fb082f4fbc68643fb94de29ac37d831b0ef20a0467d80cb202211242ce89671f190fd64a88941125e179c70b87df07e224fc48781b10b5a188c11285f5005229b467f87cf0b5e2314220901119f50fae54d83e58c9a0f9412a9389149d0f960238aa1154a18b410181b1154600a44d6928f04c606447e0810d11fa25444a0892f0c7e179c32f8e170fbe0e3c0f18e01066a35d49f78ca0866b4e2419c82b306360be43a68ab884f309e419a43678e0a407219ac01d12310afe37d831b0ef20a063a78e5e84f3193400e8d7284d7007443040e381c6192c1b3421d843a011a110c3a90eb508763e08221043a0074209823f103e211c7f68409169d088610e881f003a104c15990a9108e08844a8893d0eae09ac122821b06320bf43ae8407104909ae2038fec844300745c3421d843a0074209820d161508763e08b8b1f1e2d3a0aac7830ef22b020a4c6430c8a35320a3c4072709033684592971ead019690a84631451009e1d48c32803b0334013840903ea00742098147238e01640d5858b07ca203c40683a900ca2f620a3c01d019a009c20481f5075248fc5ec860f101e20340a3806583e218943738d81125e17844028809152e1f94145843700c9051e5968305192901960328249117209e2013c1470fde009c1fa8147183a26b40a48235019a101c1d4801d188217845118a1f008e2b3418c8c0b043a0c1c623857d011f023c0aa421d903e104c87b8fcd0e1221148bd8c348293051c57687a9019a011c0a383a9080e007462085e11442287401385f921ee10740a486fb11d630e43ab88250eba061c4788c46830f09ac83a4147875200740668027058e104c40f8755025e051c1f88a6f14d633ec1f581498196101c32185e1186643dc20e87e111d623b43ab844d121e1d0c41286170c26259c5329156828f00740668027058e104c40f81870eaa1784097822b036217e432a8407161a2c9c0fb88110d8646a44cc873b116612fc5958113218e087459086230e0619ec2b28b30825f08ac2fc87b2804f03341fa801d00b2009c5a78a1d144205e41de86431bea0fc42f08407155a498c0d48335110a142444184f51336235c4c68743104a0e74404880f0f221b7c145812e804f009c3a583a9099a007402c85e1019a0fc43e08cff080e498c0d488850a12220c27a898d08d611b42208809082e33da013c3a9003a016432185e1019a0fd401383f10f82254c5378a6b02f237d42038aad24c606a419a830506162214284888309ea266c4c68823104a1da440786df025d009e0a3801d019a207c20983c9008e2aa4013862d22e64e2419b86590826211428b831b104e18a410d810d251a19d47008ab90f420afa0a3c0cd07ea0fc45b48407066a33144cd849a825f120c49840cd8826033409791c707f504be066814707f632ec3f740cd819a1eac8a281470f8103360a387ef07f60a040a3812f0f56133411781010292088411188af03e618d42ec86b30af220e43ae80cd02f20fc44a340cd97122dec5ba8b790ca61c0c06643fb828e04bc4a942819536051e1fd814684170c642e9414785020b1c097820b188e2bb4a0c8c39189613e461d853307ea0ea411a8c1d0f5617846058705060e25bc02387390632) (ReplayFast.packedGroup 6 0xeac0dbceb708e6354c29f8d41263e358202ec3e5036e252c2aa81170c7e19841cf89a50bd242d449e893f12822524487892f12fa21f40d4934b0392071485d8473148228f451f816d01b231ec3b493a50be64ecc37f86fd0fbe459c1258c8308aa187c22080cb09ce13a486a805d0f2a135464687cb01d21df42c4494b836e0f94126894112fa24bc49f890f0aaa18fc4d2934b0d4e1da493193a502da216406c87df267217cc62f8c830496188c06584410372435464641b787ca06dc02380170cd318fc4de4017862e4eb49c0886b045a261486185c7034a188c51d87df073e005c8c4871101b106de4c7863f132e0c5c1f2863f0cc204049d6938110d608b40b385c70bb206dc31186351476289c2968839002e035c1318669005a12f4388894100f6010c04a9359121228e44a5498f8c7e26ca1f2c98f07ca269c753894112fa4d2c64f498f87ca19844c78b30928f08b479543e58cc20f92480c5f5120114761d4851c8e7b0a2439e443f887e277a48cc407146d09de18f8946835b06b413b473f907e24620f2c3af23a101b6141806c83ab07540f246958c8e1a52135c5fb04d51b1e09886c68e6f140439b45178d5e145a21cc4370871164e5b2873e833f164c0cf49df86b22f7a4eec5171801276e1848a8c80b70a4402d40c189a603024bbc97714b504762a9811c86ab104c1aa49d193ba276a4c3c19513a126169c093ad2186188c2e381a5073e2614990816d1186007a1f2c9a707ca261c18b89de930f269c31f8a8887cb269c31f898707ca269c2f4863f1aa21fd463343e5931e2cd44d38047062e0f944efc2b3271240fc4218429073e0ddc1ba837303524c8416b82d914c2007a4ebc11300524a324e2c263071e012416b43e5931e18fc1f242ab85562c321f2c5e90fea0f924ded3ef15fd269e4d38b8882cf059c4fb80f6936708045628705075a4d1c29e854f15922b2c98f8ac6934f18fc4d2d3ef16b9265e9f78ac4931f0c741168978930f4bdc6504979908610b24a1c94312e246d22ddc52d0b7520de8648d648d8b1024362475996da20dc3ac8b4892df2e5c0bc8b4e91ff23fc5e248f78e9e036c2ba87aa817706c405d91aa8ad315a4222810511ee27dc23e80a08d8b23ac362875722712586695800917ed217e6788fc1154603a4692885f1a41257e0d8892a92bb1c1412d40ad8bba02b24a9c6230b8e1c4213bc3ad04ee0e722e7c1950b9d109618f84249297323442c918118f5251e3bc85b3084b20f43bc8cfd10fe130c310842487bf0f7c3bc85b288ab17cc22a45cf8c96442a134c553010624bc484897d04d2173a498c787022641122ccc1bb0b321fcc0ce83c701c9121e0d5848688cf17542e28466925b110c2978fee923333f4310910e9227264c00f4615924a18544894917922e1c740428b4082e305c474487c88c4b177c31249178376020438e490590222f120bec599001205e40be490183ae2ca247ec7e7177523c65a1890d202123b60418e4691cb0c6c08f89ec91b3195c0d58b2524e10c6623685eb0cae06ac18c48d197ca002469048c59a5200245f948bf985a22e60048b96914f01645f447239296001a308c7230b862d322f1c1a71d810c66308898e8387178c0bc81c2811f0c6407c808e914b2ba40048ad291332c3c0048adc90ef0ebc43b48838caa2dca43bc3a316d121be06e90208a33146484f4861810e291a14ecec71f920a747d24847882230b241bcb6d081e2d3a419c811081a376a243c653090d209e9ce89d6832f065c2c147ef8f06297225ec1010fde2d9406b84bc8fff06745dc8b4701ca2f9a3f7c1011fd51f062a087608f773d340938f4081ab132c06a86f88d1b049477546258c821a321bcc05906f1144629485270b86187c33d443d834e17a490244258b8a14420f2c7931a7a353c2978d5c83ab34b43124167887a10fc5b7406b80d607540f28e0080db059c452842480d301a403647b3962e021468b417d82fa2d8a3d5c62325291aae63980091755136e355843f10c6136a3d4caef01062d4234ac5f10d291e3623a8a2c8f03269c5e542c18c960b023aad1f904490f861f087db068d1d1655785c30e4501ce08a806f00e518a6115862880df01bc08a473da25a365a26dc43d14bd0b460ee9400807f136c01f40318da60b4401847378da2495a061c7531d4a290a045c08b01864d1238ecad51672020c5d043b18bc60ec2373c73d27111b7e13882d88db71de441b46c7808236aa359c6b307fe101c5e346b3977a10345e6462983621d12312c78d1a6a15146a246139af204143bd895f0c3e170c8c645b58b6a46a2306c317085913ee26084fa8bdb468461145d38012191468e452b82b230b228ec3ad17f9146e26087630a3513e62fc84f88a3719544968999104113ee32b892d1136245c93a44f9836246e224dc19926f2370a241c289200d02ee05d822288c7034478c418f8bea063c461445f864e036c83d4457882248fa225c3fb15e6021c58743fb8106020463543cf8a660f3a1fac55f08ea2ac45168f5687e3210488743698a7217b43b1846d0c1908768d091671335078e118842c831709d45314155953a468200ec3a32469002602383f1001205541de81bb03521c740f189512642250402c83690fde05540dd83bd03524c8402c93a50fbe2dac0b6895112820074209821d0ef2)) (q (ReplayFast.packedGroup 6 0x217c2f38d251a52254449f894112924374497887d22de331c4d6827918ea025c8cc813f0df634742b6857e815b005c55180bb0c7e002405686671282242468b8d2122d631d2071ca4b01c509ce0ef80bb001233c212bd0e106221e5a0efc25703bd038e2fd856d0c96113c2d4843f0a0e37f465280e284af0afc1488017032a4ecc2f382570176002412f8951127e25044a4890f125e21f4139832f08aa223409f87df01d20d3c3bb84412022348215fc5e70522095c0fb83cd0176002412f8951127e25044a4844d121e24bc43e8ca7043e09cc15f832f22ae31d4446813f0b3a03a480887771a410afe63a82bf23310a4605d800912a225041488d1684e7002499d8d2a84bf097c1394291925e47aa139c0bb04c3002458b41df879a02ec0ef425f9976005a12bc0bb001234a405d863f00124832126ce991eee34520efc3f31425029632f8a0b13ae25fc112862f014903b62de82e0819f198c2a787071dbd02ee06780bb04e6005a05dc1df019e005c34180bb003a007c536822903621c843118c0d147502ee0ef80170d0608a40d880bb14a20f0449583888177077c00b86830c7e02ec66193ef18a102ee07681df002e08a406787210c6a1a0c1e08427060629c405d85c50bf620e43ae8d0d161a33dc4a1824c83bf005c11481b1019e088c4e48017045226aa067c257002e033c1cf81df01da1a0c58685e712a224fc4a0894921ba24bc43e825f22de007c40288090fbe319c3848cf70b5233ec09f80e927fd097e3418cc484af077c12b40cf819e0e4400b42578c7e0fcc4b58cee83bf033c00b82290782323a067c42b002e077c1e086830452197c390939d0c5e0cfc03582570842033c7f64257802e10ac1e081df04524e740d882230cbe1c84317806b0d060cfc23881170cc2095c08986a904be275c04b8587072d095e00b842b0782077c114939d0362098411180670b12197c390862f00d6198442189d883bf005c21582290362197c39082230c5e077c21082e90a863ee490c8ed1052217fc7fe41df802e1a0c21583c104524e7419f87210c6a18cc31786230362098411184710cbe077c089810d00521aa40158c0d003e095c12f84af04be00a408b8661072e161c2c285fb07f2114c25c843102da01242ea859b0a1a1f7c62787dd05510e5e7e88fb5072e3f9a257c71706fa1bb425783f90092256a12bc017045206c4390822302261aa4014939d04c2043401584710856077c317865f0cc21a6c08b82570bfe012c0278a1713a20fe409081250b0e3b6234dc8431d3917fe38b85fb1bcd077e00b87210c5e188c11481b104464e741e081170cbe198412882f500e2275c089830f1c0230342fd81df003e34dc2c38f7b1fe63fd47e3800503021e441518c588b1301148b04543862e313a215c0170452193c2154471802e1a0c23880ed01e5139e606801e88e747747c14471802e198442183c1045210aa1c4c2550d36093c356838881db4ff400bc01701da0a94238847309ab05dc9c84473801203b45b84471802e03b426a43d98b8a1fe41ec446584ea0792076c0ed0bd23a9c4a0897d109203b4238801716123a9c4a0897d2696316a15cc2b90bfd03ce58683f3161103b600b80ed01be2aa427340ed971611cc2738203002e27844f2854310ee179c4a88b89003a24f44a0801f0eae24bc95388090fbe1f8c37d831f01da011c55282b30c42202c2ff92550b62230c4108013272a17cc3ae896708ca1d3c07984231f2d150e2388ad11716139c00b824d127a1d5c0238203056643342ff880b216248ec0898b7a89cf139c5b644e9a1be007a273c3f308e7005c5b4447188e617a42388ea7128225f4424801709ab00246634473855611c61168017063a0f1c213446f8496007a22ac00918e90f7e0048d16865f002468e405d87920e2a00bc32f1d4e25044978017075e4e943b487df00120f2402e8c7486bb03149038a6082e718fc8fd84430a860d74237847102e6139c3f087e5250d0cbe00b82ab80122dc200bc017008e080428b83250c7e115415584d508520e7c27481a908e60f7c6508a3f18f6130c387832e87bf3adc350852d0a7e162449883df2571162641b8d4289d30c9459a84e90ef209dc3a681a9003e1f142969134855717a410083250c7e0aac2238aa5056640fc9c4880b066e4fb41d7893d12821d5c497897d104220143ae87df05fa275c55c8263138a26c41ba8a6124c6007a155c2ab0b124cec63345898c7e28ac9f64455802e011c1008517064a2d7456885891716115441e877904ee09943a686db003e0b844e687c501d20314387852d16ea02144e74589802e011c1008ad10bce2d74192863f0b124fb455282b3127a25044a4880b0eae24bc43e88212332386c3ae86fb16ea0bf414080e9027e2de2100c86b0401162699d8b6c8403145c192822d0402251a274cb351386270467944d5907a3a9c6508a2b166911565c589e313ce326202ecea7128225f449e88d70bd24e4402e899087cb1e8472589e8836f1d9c03d87690df606dc1488287142e108c812413f8196152c2f388df027e04a2125c22d275a254c9c04201904e040406b8263116e059a0e2c83d045a4d820dbc13f0ecd01760b68d7c802f0f9402e8b890c7e07141cf8c9f0352005c59886a1036d005e00b8200838b01745418b31171218fc64f81a90d42) (q (ReplayFast.packedGroup 6 0x23e0948097027e037c06781f5011e254449e8941220a053467e8d0c829b33140d583a3258e445c67f92e919ed04fe0948d0f14a6033a094c097027e2a44094413f819e025c04783f3152633b2094c0cf012e09ca067c0171846077c04bc0390c96025c2d681950fbe4ecc0678cf712a2250499e870918cd033e4dc8039012e065432593b30b5a1f7c00b8c3512a2250499e87091815025e0478097019e26e45b681a709da507a067c0170072023c5a793db0741025e01c864b019e16b40ca87df2766025c686812919ed025e31f80170072033c32585ad0fbe06549d989b9188e30d404b8168819f023c00b863f027e2db46118d0d0bd23a9c0d38941240a242407480f119fe131c8678cf7019e319a09fc08f1372005c01c864b169e311c753894104d20e82094c951012f1c0c99e8940811f00e42f38097195a04a409f92f312822c3453684a519ee023c66281e7222e053468641e7876a319a047c039195a18fc0478173882e319a09fc25f0253179c0f38039012e32b400b863f15da04fc0478128827f287c2528c350bea311c0b487031282445c497929f032a30741da8c0a811f15d41e081950f32023a04bc5e70072005c04b813f184629c40a6c85104ee343a09fc13f1d4e24f48829271027e3a9c4a0897d125e24f43ab80970072005c3288aed0aea17b499c87670ed2312c61a8491107a3a54195413f812e00e400b875913ce09dc5c540978c7e025c6868b6d25ee319a04bc5e703ce005c31f8b4f188e4bdc605408f84660d642fa85cf0782065449588e1035e023c88f408980361cca01cc01f21be04fc01c8097003e177400b863f25da022460e413f807218fc67693ef18b502268d78cee8073025c01c92ed027e025c01c8089003e17740d5920501d20afc023413f802e18fc62393ef181500e601c801f0bba162c31f8651029a199c49e893f220a1134487813f03ea026c8d781ab157e2af490292c701d2359449392890ef635548b280cb02e6350a09fc14d01120f0404b80171816455400f85dd0c7e00e4333894910fa250449791990df6011c00b8e1b186a0c7c22382b327120ce41f282fd050203a409f8c38857f1e0c40b865d078213848668d9b05660c5c13c862f05ee0bf40ed8291905a22b213cc783088e0c42067c5550612021438380cf2822126204bc01f0bba005c31f8667127a441404b8cc524e2307204bc089003e17741e0809704f20a4418f88510d0e343a148c2790c7e007c2ee8667128224bc686929118cd09e604b801f0bba079e31f92d90ccd053604483c1008e193c27040978c7e007c2ee866701120f0449e8757002e011c04b85ed2612312a04bc01f0bba18fc33380170123250449786a28113025c044801f2142177401c80910c7e0ba497689a51711025e00f85dd007202248508091127a44149388b6c812325044be893f089a24f488281f502f2069c9058e65204d022601c801f0bba005c31f8667128225f40448c0b03462d3a044c01712dd00e601c8097003e36ec3398097161200e62748039003e0afc04b808904f24bb46774039803e437c1488233003e0afc04b85dd0122435c06281ab240a03a418e941502a605340ee84b1013200e47be40918522007c8508941121224bc04b85dd01220e7c4048ced0e0a316a048c16d0466079c04c82330fe617740b681e700f60d3c701859d199e024493d434f8e2e00e47fd4291803e025c1488b6885d321445c542bf803e025c00b82be82d3311c3318c34812f05a404492ed003e025c174827916690ba6174809782d2022497687e9012e0d3c00f8b8b19420efc9d1434f803e09e404bc01f0fd2025a0b4c1690cd22cc219fc69909b50c4618b93890566297419c835110c50ba600b8aec82d31fa400f90a1128225f40b49263171105a600f90a1128225f431f9263134902260b4831115220c440b48089161a20f4174833e8623022400f825f0bba214468742e98782303a044c2e90112077a15fc01d183902261748169003e005c044883d012e0f046078aec812f005c15f408982d2007c00b809715da0f040444097812e07dc2c580170c7e1944850893d127e113486e8c4b169e20440239027094e23a422084d7077509ce42b886482d3007c0b4827321be3312139c16904e6007c0b48310867f007c188c8ff16da45a46334169803e4b6c0ef816906221fa45984311803e42844a0897d06222e240bc8433077e327a188c017188d05a61748169002e1fa4576416982d20ba696d801e857f25bc98e8b4e82d3005c5a7816918150a46850894112fa498a13cc5dd10a109ce3f48b0c84bf005c61141df802e04a61f98c1c812f005c5688aed166a103c8bf4017802e09cc05d80091515005e04b80bb00122a0400b4107810a26ea056c751247221ba04bc273103e111c00b4063810a29ca00bc0bb001234ac12f80bb002e06c432f8009012e17d413982031f822a8c07480290f9e34844a8853f127a24fc4a48915121e21f405681071a2e4ecc68e80cb1da64044094846b088201ec29084b900c616ba083c5911766505c0838d1c815b25444a4887d0176005c55180091a4214fc0148fc101d206c431f89ad04f20d6468e80ad18e9041e25f864b275e206431b40ad819645c4094919305464d1a04bc25f0176077c00b81b1001209cc7e08aa301d2041c01480ad0bf6) (ReplayFast.packedGroup 6 0x1fec1128517098604348d28b0704ca00b48eb82e0822b045404783c702d22fdc5048bbb140e468497c87a513362e5c0d2892f04521c8416188270c46139a0b4c08f1789045606f8cfd078e023c1cf8ae3178a045421182291ee620d43ae830d0bce216c5cb4115811e037c67e8ae3011e2f145048bbb140e2fcc2f3870510b615545cb8115268e209c0d88639181904de68483f319d1045600f863b0fce169207fc6330c46141c16a850481a30a7414a8ec505463eb203bc10500522b32037cb6706ce2e12035c37f24e500b612f820708ee120a00cc019088e07ac159831727820f8c03582b307c60c5c223801904fe045419c837305ae0b640168077062e0acc1f1811506e60b5c00c844704fe0ce416c802d01660cdc0c5872500de275c0898a451b721e22037c39f01a201bc08a8169003e0c5c15983e306e60b5c0628bad181622845ae40d185660f8c9e0831703d6111c00c81a100d708e445485a709ca01ac19b8373159a082c16b82d923e6034439286f501fe1e22035c01905664f04454823901260f8c18b8659078e44942fc941900d619ec09b91ed25e2367499a41a185660f8c18b8447003209fc0378115066e0ce41b982d705b200b405986c70342062c03bc84103c601da0d0c2f518f9062e1598a5d1a6236e4522827a822b0f1c037c68300dd01de059874f0e9a003c17c8115061e4c02016c2fd005a1d344f4402d85fa0bdc37a872500ee00b43c490f3001d01be15983e327820c5c00c8659078208dc2fc85150316449433d814d00d601bc63f851f14ba34c43498db9269e1b7a037c11500de50a40d081e880d70f0417e82f70dea01ac01688ad03424a6213fc2b327820c5c22380190dba205c41f87831ee60d6c8e2883500220f1c01487f90efe218c52682dd056d097e1038edd04fe3b9a103cef308ee403a0bac4f702e9077e89091c48317081c01082b881f32d3c2788b8a803303e400c8683170e06a41019381165e326c0408ab505660f8c55288191b8a0cb418b818b088e0e7c1e3816906e60cdc3b3801f05ae2aac4428179001e235c8eb839b1d7a09fc75d418b81f22fba0adc1a9031503e600c801704061a0c1cf9381175a2d24571808101f205a48ed801e81f31a0c1e3401985660c5c0ad8bef07c60e7c00c83c702d20dcc00f82d7018a31144508b86803303e4159815b17de0f8c196839f0782006400f81df188a33a48b781ab0822248448f41df803a33aa0adc0f902b600e400c8169078d00660b482b307c64f0418b8019031e0b640ec8dc5085a1a7c42187a114b9064e5fb8b9705322d220c5c39b031620820adc2b307c60cb407c839f17ee13c45cb413f8bce199c302860308ae2fda07ec1df003d0096021849a8023009400840198bea097c0c9401180320044010813e81f3205c55280fd003e111c40b839f25da0acc18b8783219a0f8c10280f9106a47147b9842d02b61dfc3fc88c1005220bc6e283c106e6293415b823d05b2050c09e81830e92030c0ea800502520a348468c790546327a094c01f007218ec4ff934681f30acc1f18817219a08141038783062e03f400f8447073e108c09483c106720ddc1ba837314ba218c16b82d90f0e1a6406281830e920aa416e80f923e60b14188829716b6301c4508ba8852f3eac14ac29d052e0a54766431d8e0a0962188c039175a007c7d582e9052e0a7216ec00f005a3922094c2dd102e433410282b307c6230446a878725da03f41cf83c7028a007c0948311003a339c60c8cdb090e332a188cbed17262f842438bd0825300e44ff812885bb205c866820505660f8c46088d50f0e1d7407e84230f060c5c976839f0fe6007c1a1837d0622077e16e81de86230c4473f8fcb1ff60a8c1458ecf058a3eda188c039061a1c14094430d97c62e543008ae085d3007c2f08fe921410b7601c8bac83bf315c00e8ba88253007c01c90a1128224bc47e880281fb205c552812881f303f407c80d104ce3c62094c81702520f0497682b3062e05340ad93c1028a064c43682d70e6e0b62094d2ed025105a618b81de825304a411e8169078d04a609483c684ef2d244d38b8682b70acc86683e3040a056a139c01709aa2d3a134d3c509fa4f0a0decdb10379097e58186d71b0a16ac00993df2295064e2fa8b0310da16bc8a5819306de424a0a6c5f5174a0acc9e083e300a2073c3ea93df18e20b742d5820505ae14043944051a78217d443688c31606014492a82d7029a0b62067c2b32782033a0f6c42f0936013c23140cf8b622c0c06741e7864a0f040ca87990bea45541599389207e1fa419c85ad0b560f94186837b05fa1d3c9f082d6812f0f040ca87990bea16449c484e1207e1fa418b83390b5a16043b68843061a0dec0f6878309b20aa49c7809683bf0acc9c4903f06ee0dd41b988c30b620b6416b85f30e6d05ce192844722aa366c0f582b3271208f46bc833900520f94105416983d60acc9c4903f062e0ddc1ba83730b6225e446182d705b2013440b85c1029b140405a413f888e33e2094d389207e0ddc1ba8373019f16c44618f19255a1b442f9925a812f0b5c17082bb0ea502460148105067d023e04b8017019e023c50f8a23007218fc4b584251895023e00b80cf0bce311c0478c3901224f92067c9b9012f00e400b8c2314e229b404b863f02e5025e97c84251a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x5540b88ae317e610645f7417180324c220b4c1a7113a25f40e1416796da2e2c95e8b4e82af2c7c6d54155907e13820a9c3091ae104fe1928d8c822b0e641ce832d0516466440185e10fbe261c00f403b80762fbc96c813e820700646cd40bf911a4aac8f3402d902e0042014c1a70f9a42dc1084023848e2f1200cc023005200640168bad064602fc049801f0472040c21681f70c86210441f8ca11906327c8af83cf18161334646410382f225dc2b980db23921c5c0a9815700ce21641688f7c817f2eb40b4827a805b06f400cc0230052024c00f8019005a02fc11c8323022a059c0bc83c104720c8c1cf810302aa05d40d4817110c2350c4ae8d4082eb15cc06d815302ae019c16880a104c629141778a3882ab08e42fb857921f2472430f88cb02e207dc0ba87051aea3584408815482eb06a40bc85e10b16096c4048d651302260c4c58653124e4374073846b094e472c0e341719aaa25746a94167878208e40498323073e059c42083c50afa306c0b88b7916ea24b42b48b7a82cf17840818b8910662e2a05fc02d078200640118029064602fc11c8115908210b205fcb490646040c5f9895d17ed00b61e38019004600a4049801f0646051405f9419005a02fc1cf8103153e1784382901d19de20449e8402d977617844ff87e7100e2f542cf8bda8033008c0148093003e00640168bc5078208e400c839f022a0f1460d8b6d02f206a467b886119f504565b681a923763432016c0230052024c00f818b078e00641cf80bf0059040e11c85a6805300a4081802302ce04a400c811482cf00640478d091ae6311408a83c10087300c5c340298032040c0478c9b0206008c0b38175045a0c8c513886b27024eb401486bf0c6a176425e826301ae20e402182d705e228e20bac16707820064081808f00460c8c1cf8d09170e31140fb85ef035249c4205889d111e25f446d876703ca0e6403d827505120f4c7a18eed059240e20b3c019022a040e01181a5036e040c094c22d064605d2081c1b7034a0f04011832302522824081863b08dd04a6191822d038a2ea45028a03168a2fb435f8a27097a2f8404a86cf17a1040e0118323045a07141cf8103005221ac1258101097a1afc0b380950a5a04a2081c22d020620ac11186330bae233c29289ff0ff906de0d28bad0782062c011832316922fbc5cb85ef24e2102c44e890b125e236c23281b6834b0f1c01193fd03162eb4011814517762f545cb83950b19062e00c8bc482eb08044bc402383160694011839f03c605d413d83c104fe007c2f8864702d20874650427f96ba06a46508995217509ee1f98c5a82eb069401186dd181606941cf827f03c6102c0c5937f003e4e6420f827b24e222744be81750d4d09fe011816904f7069441f83c7046e18320f1c023037b006463341a5804600640c5808f1935062e0118bac830318f45ed416987822d7208ac08f026d00ee5e38bc125f22e3a011c317004500b63218cc51a1a1f9c0c085a28047008c0168115003200ec1e080ab01e605a41e0818b034a081c8d0899b133e24bc26f8e1b213e2dd45a7823126d506961038b89081a0c2482a418b971606a43e68885220a49c40f18c4a82d3006408a802d004600ec1e080ab01e621042118169040e062a0d0c1a52341062e0d08b8882d32e2c6e68d7481e72db4687808110e6308c0f188411b9a3432055cb3515a22c3412d8c030e0a1c245768b31164208c460d403b822a0f1c11b842d003204540168023078e03cc11b884100760fcc67781a119d900ee11b8cc51a1a29b45388d0f003a0c2400f86470076308c0d884a0807710447e24023805a045436e883f085a08dc1e380ab0046311c5a78aed143e288c18481a901021f34261888b04ca22ec43c82a704ea4bbc8608ab31871008e1cf8019005a045436e883f085a08dc0b483c70156062c01d8081022a0e7c20592711b22227400f897d2366008a01dc1ab1712278c4f387050612130c205904f0d26099438b82b111f61b2c80584812182414c828904d16f200ec5b0418b83ee20fc2168237073e2b4420585ef26fe223c00f817582da008a0b4cb0d16da308c04081f50bde395c76180e920be33fa011c83f015617c432389330d7a393c3b6843b0702130c0ba8023037900560118015049e094c27780e10e9e0b62016c317005902ae21681850e7e33f43bc8e290052204c2d993e90b8a1fec58382651dc60a6c17082d901da02ac024801307c20e32016c115003205a41e0818b108200b40f18bc5036706cc5cc8ad3040e2cda0d9d2bd15ca2d2c0d58d7a805b04540c5884102d20614014873f19fa1de4714842d0366205440985b30b8a1fec8908b071dc6099414d82e1005a003c187418b82d20f040c541a1881a0c247e24169822a00640b48841034105a600c811502d2068212fcb3d15b22f0c6d08b8e8343078c1e38685003e2eec5e288f9172d05a608a883f00320e7c5e28bf717762fcc48287050f4a10342da4115862e006408a81a102d204dc1e08d091ae62cbc5c38207a34217bc0d2c71f133505a60d283c1022a05a40f4cb2f1ae237345c341a58342045400c813683432fbc08ac019011e04541e08bc503422fdc5718b492342489c9a541a1803204541e0808f02d2062e5f98ae31b9a2d220b4c83d19fa1de4216887f0c6a204c2d9823d0bb2) (ReplayFast.packedGroup 6 0x214a07bc09101ed053604890e8828b02448764141812243aa09bc0910d6100ae048802a807b00f44564129909a4312081c001005b00b453d40fd89de011a072c2d9008d035e03d8b58819f18849d540bb8122094c98540ab8002331c053c00917750246048800114fd02460048a08811f122c783408d87fe364a03ac785155d01be50c8a270cee24c2021c8eb11e624544588ae68073127c25585da805b002450340258a8214ec68a401f84da00745cf83ef173900760048c5307e63172000c001008d00664ff9078800301bc00e8001014e007c00c8201007200946228d731a1250540214025805a0092037c01f014e0074000801900de156c094406f804a023c5cb8bc5003e0064205806f01ae2d22037c01d000200940478b97178a102c119814501562f545fb9221133624bc70d8bac804b007c00c8001014e01bc0b9401f814e01d401c801f00de00b46748d73170e31146c1841113d5007e03a8039014e007400c8017282a254400f893d004a44143ab8c1d223233ba03ac075014e2fba03ac02d003a00e400c9415032500e60b88000805b007411681028003007400c90c3000100a62a287070d81008e0b4936e80030074191801900460004067401f970e2e2c5298b4e800300040468c45000200b4014801f011a326c1df85ef01ca0064684840b170602ea014c001005100b6000801f011a00a4622801d088e02440d385ef102e27c400e808d088e35c464d83af252226049c48acd005a47ca014c08d003a0064191842704662e1a000c01f011a039431f80fd00ea112403a801d0646023c4a88941102e27c401c8591088e00a400081370be61e0c566820b052247ca09bc92f17fe1da203ac08f003a0c8c22380290072179c00081f5087a03a49c48783207e024410591f3067209f4416878710c601d422e84790f26099415b87ed06ba4ab207ec019003a0c8c2138233011a09da072cbef00de007c5f98b971692006406b80e508162f12072ca09140e0074191881713e20acc9c48acd05ee0cb45d682750639035e2f389cb113a250471591e6819f006452c401f8032138400f80a7803a0c8c00c80238472109a00fc843003e00743578090803f007c01180a7011e2eea011c01f0046029e09b8bee80df007411981028047023c011401f9086037c00f82b31f2900961db934904e5007e421801f19d2007400c8323084e08cc42180df00de316c0678783085e00940a080a704fa0a1a037c03901fa1ffc38282e8803f007400c8323084e08cc06f814d003e033c24d80d70579007e00f819d01fa0eb4072806f1689053600e80190646109c119844701be4334159820517220df40a681ed019d053600f803901fa1f9c1d687ff0e0a41da0a0c49b01ae2ada09fd41b06be0d841a58f84822b06ac8f383ad195503e677a83531dad01fe040807e81e7180c22b40bb881649c42e6889c8157006409f409786da1bdc1b1405192ca141416a8dc0805b235c92c401d803a01446508bad02060064016823704622d7460583af0bde10446c08fe11396316a028c08d005b00745d681031936005c016823c807715b45eb4029803210a200ec097015600740468051062e040c1188237007600a40798207189500a611b81f501e6102c01440ab803a02340288103046e02aa04bc01d011a01440818231046e059a046c01902a901460469389065a025c0288081075606a43e68141110a0a2c0df4051811a025c04083ab003a0064270884102060c5c028938903d608c411b803b1dd6028c05d8dcd188d02ee04083ab065a07d42788dcd0bde395c07490c71645025e046801d003213844209389065a0c5c02881030462025c07c8aeb0e0a02ec0a040f9875613c459987051bde02ee1448258812f02341d5801d0032040c18b80510462410c59a841115d9023600e801927120cb40818231046e0c5c02883ad01f1014641f8428803b00ec00e80bb020608a40288317165e35cc5c383bf0bde06848bb8d09110a2a949c488d70eae202c04640518076007405d8103045205c40f4401d8076040c11e802d062e00740288019188a0eb409b81ab1a160534960889d125e236c08a40518076040c11e802d003a0eb46229389065a13c46b9402d862e023c01c82b3271205d49e081e700a2073c0c7401d8076006404b831709c220f400e808f02a605340478d090816311200ec01909c220f418b8097020608f401d881705661e0c52e882d0f0e05d400f8039005a0eb40c58309003a339a016c817219a18bc016865d0032056a0c5ce7f1f2a41220bac317031505361d69042812f00ec04b808f165d025e00c84e1107a0c5c32e8103047a00b440b8783219a2974317882d0f0e053404b815b84f20afc0ed8072829b0c5c0a68039165d00ee01d83170032056c420842882b700640818175007608dc1188ae302b606940db832d03664e2412f41b7875613c46e68b94834b040c01d82371691056e5a592ff1b9a2fd201dc1750206006401d823d062e056c56f8bf1168a02040d483ab034a17bc3b38141034222141458bc111ae1b9a0d2ceeb208610345e082b31462221c36383d682b700ec5718b49010206a41d586a127b61a245ed8bd52672007a046c32d02b500ee0818229172e040c0ba8229007605d415983e3065a02345f883ad09e102360ba808c8317025c0a641758032)) (q (ReplayFast.packedGroup 6 0x1fc2f8826f08b608ec5d680f99b0e196406e80d5020605c43778efd1dae07ac3b5407f833a1fcc0f38bba803f00041e58047046615c407c80a3003e264c0ce87f301da0d8c0048ad7167601fc5cd401f81f2037408881eb03d215c400083cb008e03943e182f10486275400f411183d215c432485050c56011c11986590f7a03940888199033a05842f882c10ddd044600083cb059e03b44ea910681f307a42b886490a0a18ac00083cb054a011c11986590bee430405d87bd0e1e039408882cf0b5210bc28791d713aa284c00f9107162e098c04080f8822300041e5819d0fe60d8c4ea8a12808f19242b88659160607a4023823909c61414067821d07aa382c315861b022217dc05d411180020f2c07683e9220d03b615287f301462a140508efe817b07ac48340bb896e12cc8eb85d500d1025e68e85471a2d02261e582a51f320d8c0be8bb480a743c4044861c803b19e41a6867e800f069c2f7942d236d000e2b2877b000623242888053012e000c464877b0cb6014c0c285650a22149c30f82811082001c05d9215001222fc5fb8bdb17aa24e4204801d046a2b8c2a3907c8177240400ec0bb0039001e2b2877b00060a044208bcb0ef61594001851100a623240038097899a08ac05140078ef615940018281108222fc0c2877b0006196c2b28527097e0a0442085d30cae07d469589d5000e33c4910914f102239744cc4053830a1dec00185650a220a044208053045e08d401b80bb16e206143bd80030cb6159428882811082014c117823506420544464803701762f2c1df8097117d02ee00488b9169200248a88bf6812f03142f788a100b20a844ea816d000e4df2029c5650ef6000c14088410cb6232404b80528143112c13140539a2e31d468e8053162d025e2b2877b0006196c4648009175a2b8c5ea8bdb00a70214463404f801222fc5fb8bad0f023a445ea404983b2393c1bb818e806f31d400ec0091759000e4ea8001009e0b940898105017a1dec2b2801d00061f0c4838037079200fc13788ab276e43fa01fc001047500de2b287c5120e1f0c2fc80370ce200fc3fb92d5217e11ec4d7403f920e36c46a380ed211e4f840098e4d0dc6489454c40378aca17e483a867b1a8e423c30f8e84800700744ea8001009e0b9408982ef020a03a43bd85650cb2078c28180030f62264c6e786e3239e1c54912847b0ee6377c30f862b0792334c9a040038002061439185650f16000c01b803f07b607840ee8a3915c62f2c1828fc4807f11545ce8baf12d22e3201bc001048600dc1d48c74806f3d24821906b024a115456a400380020f2412187af202a3d24836904320d600dc0928002803b00044ea818502261c8c02782e505de041408880e90ef615941e1803f0f86280400e8b9b173a4e5c5c6403f817a15940298907007e01242fb92d50f190126483800107861b8c38a834108f6012455780e0807f014c48385650f8a00041e186970e1e1b24365834111a6025c02480bb007e17e40d781ef01da19c485f403f80020f0c15290151e423be4837906b20d21ea401f4053800207a428187b11b9e078c2b289930786118438a87730c3e19e42fc82a501460a22024c001120e012409f8a12809f0b9408982ef020a04443bd8565030a1e2c13989d504161f143e18841043a295414585230c3e18ac319872300a60f0ca028b03281a013c1678e4d0fe60a241d48a851e1240bc843873d20a5014e10e80bd04a6088c05d80530b8e06bc11d867a80a7014c2e286ed0fa21f648e7867b02b605ac3b7894c80a719642ed90f50bee17e402980a107920a24146c3ad0f5d0a267a48ef9051241aa145c6590b86175c2e484750ddd0a2626e906884e71b4c13942818a52149c2e192fc84ff000463a427b865a017213cc7db1039079e76b8ebf06e23bfa045c2a3011507560f380c303a909de0048b4884af1304256873904ad09d60b5802a84c70aac59f420597de002469341bd83d2036c0f68903040a04042ba81ed04ea098c12781bc84eb012c022815084e71b343e1426d8012005c6934267870a0dec8f440ff86fe0dcc8f4404781fe011a028c051008d005600a8046815b02b402341c5838a011a132ca75008d070e0e1804681db03b402340118022011a131c8f7008d097e472804684b71fbc02340d581aa011a12cc45f008d092e1408046836706cc0234187830e011a123c2df008d06860d0804680ef01dc023423d8df2011a08fc11f008d064e0c980468473299c023417382e6011a11bcca5008d05a60b480468467124c023422d9e32011a114d03f008d088e1318046843b0b24023421785a6011a108c2cd008d037606e804684170b2c02342078576011a102c2b5008d08063a3804683db0c9c02341eb8636011a0f4c74f008d079e3a8804683c71d3402341df84ce011a0edc655035225ec76040db81b6011a0e7c001118905d6203839882df20ec0ba410b980607d40d385ef0caa0ebc2088457245a360496b937d0c1e203c406898102de24a440288090d6e10e2048c091021507160488af88387024452641bf8122077a0dec0910ea906de04885928367024410540d38122034a0d2c0910e21068604882a88327024422e418b812226d20bac09119e505ce0488b0682e302448fc41698122085a0b3c09110e1056e04893f682ab02441a241538122) (q (ReplayFast.packedGroup 6 0x22fa04dc00908260ea40d58b5300b71e045d64039882600245f485e100a200e432a8bc5120a1b0c4cc899b133a243c484891b00b62b8c054809b117e07ec39d88b312d212fc9048be4815300245f486410826001429685650aee2f940ad89390982485c24a81191cc1026e028822b0bf219ec31191aa80b717e42be91c7046a2c7445f404f80122eec20983b300a200e4004804f17d2233449d8bd5130244143ab86c3178a0b1c45f8409238e208c571861700b6084c6898be4809f104c1d98051103e00240e58ae301362f942b2877b04de08ac45f840901422bdc0749165009d028600481248137002402881cb15c600e462a805b8a6a002420982c7117e10243b0812480a300e4004805104ee2eec1de8b57116a22e44538c9d15c628945f28535080e104c1e58bdc80af17c432380050afa1edc2bb87bf016d01460288009169200245d684130012454445c8c9d15c61e0420383bd0bde461c61988ef0fbe25f402b8e4e80a3229c203800908262d241d481a900a22f14361932f13361f7c4be88db07260e640b6827a80a300245a486e111721e2c1e6805115c61ae40884051801201442668be480a3045c32a80511b021d2c45c4051835217842c5892f12fa236c49493b115ea0e4c0ae81e508da1f940bd805a807300240028bda803f1dec14040058142026c01c801f000a26fc5718b1700a202a457640a18c9222a401c801f0136028460181b519e102a620880a5875e27ac08540a18c9222a401c801f037602841bc8c9d117d028604d801f0bde192445486550072162c5e58c2d02f25074266815b11a211b41d781a900fa32d4442891f038e123c253409b800a03b43248b351152258201cc0ed08262584004801f013600e445c409b803e17bc04d8009082606ec324941d194613340ad88a711a211b42c5874b11062f1204dc009000a2b8a023c00915c500e68a88bac803f00e400f8009000a011ca0c8ae2808f00e413b801e8073001432483c50a2a2b4200fc00516e2506458b4005808e12142b8801f01da011c028812f2392045c0518004803f007c02380ed00a204bc2b88039090a0016468815b0a760014050808304ed00ee89188d0807303b40238051025e007c08b80a2803f17dc02380ed00a204bc08b85710cb207a400f81eb002a00e411b85a9007613243f58154807303b40238051025e007c0f481eb04ca035408b801502e243042fb809b00721e9c91590b105fe02940cd8469126a017201cc0ed008e0144097801f03d207ac13280d5022e00540b8809b0ae200e43d58224807307a40f5829b0eea03b40238051025e007c13280d5022e00540b885f7013619242b88659079202f405d845113d202a44568039050e00da054c5d5126a1f64054838b03fe465a01dc5910076113c05d40bd87920a346e940a9896613cc0a240a187f6098a04dc1eb01da011c028812f003e07a410c81170c9215c432c8015013619e486087c50dd61f242df872f05e61b8c0e1409b808e15c40768051025e07a405e80a101361214002804700a202a429d88d08153011c028815a814319d405f80cf022e011c10c80ed00a204bc00f857103d202f400a80a10152037406a86490cb204344eb819f031618dc26484f3096a12dc2ea815512460cec3ef826723d203940b6838305de03fc3598f21175903fe02c864309fe0aaa067c0ed008e0144097828c817f07a42b88631019e045c023821901da0144097801f017a00540508ddd0c5a19d410d86490cb202fc34e872d049612740a240e38836038c1df826281c7106c63a40bf83d215c40678117008e08640768051025e007c05e8015014218b410d8659103a09e43eb84a905360bd417983c9051a0a1c05f80e307ba11545ce40e3824e50ac5ee40bf9dd650ac77c40a183d215c40508819019e206c0aa845113d20a6a050c0d507d20f9c4f88207014102f691c8886815307ac05440a186720282054c57101da011c028812f003e02a4111824f13ae03fc14680bd0f76048c0908afc817b00d43468eac815307a405e40a18ae217dc0aa857e8137045c0508009122d01461188c14808f011c49b81170136000c05481e901ca1924263823d01ba15c4028859103d242fc36c85f90cb22d343bd85d70dde061a054c4c70c9215c4944877b0e8a1ee485f850b009a04d204dc61110821dec11d88aa808f03b4324809b1aca30ec5f288d10a2a011c5bd808310e5026e0a88047117e0544023811701da056c4b091c9047606ac0ad80f1022e134c32c8969082248b496b8741042a23ac4c08891123e185c301880d101e228c4d088250eca05845e58a7b14f2038c69285e10586026c0548c75017e0eb408a87e5086a10e40af85a082c30024088415b87be2f52023c0ed0c9215c428a83f1008e350c61a8bd526262dd20a8c0ed0ae211b407c8c4b0bd605445a788bf008e2e5c2c5817903b505463248515117d049647581119e1a2eb207cc0f10a760c62076ccb7150d02261aa88b880ff0d8c16787f2808f2104489401f808e07a405e804700020f2c00f807f089e06743f9836317761fcc0ce800900b22a14044407f808e08cc00080ed00fe044438e8ac3010e2262076c0470466028c00f857100020f2c1528009014203b42f8826f08b608ec07c8c748223011c119891700ff011c11980a3003e15c400083cb054a) (ReplayFast.packedGroup 6 0x264c56780b902961a420a1c1a911c504fe3238acf00ae444a01bc001006d04d6000826d1795049e0008a111071048e00083c88243000403c40ff8002056a01ec5950d3e00f41ed40f388121b1420e407588f601d2072c40306023c3205ac0010169037e000884c811f4314047868a81bb03fc00b83af170d03362a086a4818707ac07240bd90263012023c047000204d2045c779011502e633c81430cf902d61f780a680f3284c8838078815b0024694408f8e6206fa045c1eb0f8901e68f28bca806b01e401a907d091e420203cc0791e06124483f4079891a023a03bc81119e101ce63b860501e501a62b9899280ab1c0c2f59210809b23145e58d270c7e4832024c04d198e23440248d2500aa16645b84055979645bc48f910500aa22fc0fa80a9146a2c5a02ac2c723c9012602a8cc717960fcc678804911a201a4036d3c917a501a65e582c7117e024c58b80331a3a15ac0344055979609bc02688d100aa08d41158b17117e00cc68e80b900d303e468b40559796331c1f98cf101be17c43238b7102ee0edc0d490db0fbe09a2026ccc717964794024ccc717960124692916f21ba260c5428185118a3a7c63a40498c8e36f405e8bd2806714d40934025819619144ab88690886185200cd1fd094d00461838309162d003e468853902b5002e223881713e21e0c11489d517a60fa419683390c5e04fc4318955001e219c0c98077045a163c062813d02861dfc3bc80c31d4a275417b878700020f3400885c5105a38fc33c81d520ba03348468f6f001640f42478033011500463c1865d128a471433a88ac801f2f4c19c8447027e218c3c387790452205c3c1865d003247140008aa9048208ec2fc801113aa0fa4317807303e62f4c45682f70606003c1d48144801f0fa43178001048208ec2fc88ad0cee0ce4008844713e2003c7438025075a2bcc2a08c6c804b0e7c4aa80110002111c4f880490bb600940b491a303f9009638b86f300d20092024c5d703a216e425d802597d6048c579400f8c5e0004120823b0bf222b433b807312aa18cc196800f0bae07440e981cd0b721db41c7818909761b542828b1b001640ac80b8f69207601b457d400f8002090411d85f90c6618bc2ed800f009a2c5468f80250a6a07f40248d1a809b00040268b130a7214cc5878b1103fa06842e780dd048d013600080250a8215340fe8d1900930644056400f8002090411d85f90c5e176c456807312aa0cb41a4800f2056405c7b4903b055e0a1414190730016128c38b400f800208ec4aa875d065a07640f08049001e1fc43a48beb18e9003e23580c5001e02d4026816308fe12dc37d879b12da25d448a887b162e04ac09090d91a4101260058001015a07f40af40198002205c5548241047617e45e98339088e04fc43189550efe1e1c3bc875d045227541f4863303e627c43c185d90baa20b400e8019073e01240ec81e102aa057418182ed05d601e40a980550b0606840e2824680ab0004120801d0a5a255422c8055018a348458b856302a1058e58a8d1f0ac630aa0aec9b101ca070c3a4818307a105560008009028a302457083050d5505168a481508033205c5548001105a17542ec8bd30672111c43189550f0e1de44ea81450e2e055400483a90031055638b8155049a41e20aac123075a2bca0a2c5f907d227c4860816921c606440ca8ef70fe21d240b1413f902e27541f48633155200042238783218a23540d985d5048208ec72886770a46051409f815d02aa048e1d6851d02463a5a0aec13f0002111c0d988171552090411d90c50cee05144ea83e90c6623542ea85231ca22f4c196878302ba07840aa80250016057e3d98c7482bb00043c1881702aa1c5c012824d20e500960128d1f0aa634420aac5d50b8a27c40b484670e2612ea09fc81713aa0fa4554800103e62f4c196813f117d054600088be828b205c4ea83e903e62f4c1968aa9114a2c5c09fc1ab080a0ea465590a2826b098456d40b98c8e47bc2c881030cb247242b593b3089e16a40c681d7096e059c36484cb0fa602e2093c64501961994268816d121a1c02048c0910c39049609f83870155048e07c8c6c824334640788c2682331dec08985288223211c695410d801200e45fb410b87d20d1a083c3af16e103fe1d78b4881f70e341b580aa81db174417d40d5871e0d8c05540cf8e123d42053c0a7176902fe203841d11d623cc3ab88b126b61d0a05ec7f921260f6205dc63d0a91018e2a98062816f14e408340938126471a056c1df015902a600091c6813704cc9db408984aa1f5409b40618a6a13ea02dc64511e101460288007022e00e4044801f8aca044c00f405180a200245a48007005e104c1ab815a80a300245f2402f807215dc0038009000a2f6c0178be50a6a101c841402f807222f2003c039000e011c34088b8800f011c003803916aa09da003c1bb06aa1024582898115ea1bec1de81a7110a4f34028807b1ee20c0c2098039041a06ec8c591510caa00242be87c70eba20944cd899f09be001c38691b708d610dc030848903f24dd44fc802f179d01460d38409160a4572027c00922c500e60288039009e015c137822b232a1f7c0e58413117e002420983a900b63a3201cc04f00a217e40048413140e00e44d6809b0afa471c11a867b117e188c07d409b80a200e4209809b058e)))) (q (q (ReplayFast.packedGroup 6 0x276000852a813700042e9409180021e02044c001025d01fe0008a1480f300044a2407180020902033c00114f9014e0008a788097000411f404580023482020c0011a4d00f60008d1c806b0004663403180022112010c0011095007e0008d2a802b07ac00a85650026389a00ac0130aca00140f5877b0006240c00a916508ea17dc8188a2c802b000c3bd81eb049e005409b82fa802b001400981eb0006240c3bd8565049e012c0488021020a0382009c565002a187c3b980130f621e7c6e7935c802b00042b280130f6219e42e1801f088a0072009c0130029006e2a38144802b07ac9804013802a01143188633007a082c009856508f61c9c07f800517620614000811907d21c8c01a4013807a159400a87b900621b4c1058045099e18cc07e87a102e6006c2b2872701fe00140c28695006e1c2414380130122088c0868040802700046f4801304e240641b9894f00b9006e033822300a6006c13e4067800201e40a0833d269e014e01580710c39011600087b9006203f43d080150aca1dcc29185270bae078c0b980530c6a1f6c0a6807902e2088c01b804506fe05ac04840538aca1dcc3dc803101fa1e8429381730a46175400a872701fe0614002803d021a1a5401b8709008201141b983810fb901168d282868083000401b80ab0fe62a141da83c320ed00f63dc817100631e842b280310a46187c077803d016608440028041008a19ec099809b10ba36c437480fb0c6618c40854045802a03bc020803d01661c9c39b80050be21ba40228105211d011600085f10bf201141e4838e808b02ac0ce83c700fd01063d085650062148c319862b0c3e00543dc80ef008200f410881e3008a19d40688036808b000405980050cb219ec099809b10ba36c402285db043608ec669812503124f7c06a404580021a7c51787d9028201e2018c0150f7203bc020847b006205ca01ec0ef0aca00543d087b90a5211ec01e804184a20f6c51f403d82e603bc3dc80318b86175401e8036802b15940028031008201143dc87a100a6351c42e80150c39014e098813d0a2101160ae80318aca0014076820103c601144c98e370062028c2b285f907ee19e40f081d70c3e03540928773011100c60228031260101160bb80450f42078c0768565000a014c0338e37013a491423e852880cf001432385f100ce0fb435a40678be2191c0ab916480a705dc02287b901fa1e842b2800500a609bc32381e103a2075c4808e4f023615841bd8633099e09d2029c177008a1ee407e87a103c603b42b280051c6e027c033805281db05f40b187b90f42159410590311b2a041411a80ec82fb058c0bbc7b902e3000c4d84163800213345aa861282bb085c980413982722ac2069c81701a504e60ae81391d0505762fb8475012a12d422c91df0c3e44dc9504081805a08bc0808579115d00460008037051a004404082090381054e1ff816082930c2401b413b8ef2096a042c4d110e9015647a8162801f000407f8d2911a2003c236805480b300040168c2d000200b441d8059231604ec02380ff01f2054a02cc001030a059c01680ff00b205644688047000a05240ae8d4d010a41020aec001008e001408e832e82b3000461640599076059c07f8b5500b2000400281531a3a000441d8b5502b205e45b841598a5e07b412b415380020614468411d81961344221890d1cc102e60008158805b000401d8bcb000200ec0168b711976000401d80871a5203fc58b81710bd611b401b8e1b21fa054a05bc497006d00b600080ff010e00ec69480b71a3a05dc024802d1ca6262c0739369162e08bc26688d1062602e469240b7800205dc01d80ff010e34a438180b7099a328c46880d90ca611b42c58cb4816f000401d80ff010e34a496e8b16810f000405b8177030a001401d80ff1a3a234408e846d0a5e349439a815d16e21a3c043803682bb00040bb80050076347408e8735107608ac0328ff0823b0004024802d02f902de0008bcb0077000407f85eb001205dc08e8be90b1602dc117822b15c62d2496e81a9028623144428185007502de0008009023a0ea407f85eb02ee05745f98f05131243ec0c18ae302e202dc01b4183800203fc3818be90b161334468800f0ca611b402a8cb51f2624e20aec15d02ed0476000811d079a01e408e800902ee03fc0c18a07017305dc56786470be202e443381a4830700040048a07079a08bc1158ae316924b7403c88c502fb20ec4ee41778002081409a8009006e03fc38485eb02ee46644c588b113f64cb45ed8ae302f706f4119413792c61b8c37886cd026d05de00080ff026a05ec102417182be2342096c307006d0476096817702e2002407f8bef0e962b8c0008009058e2d240a1888b21f601bc72888d1023a2312096c00102e203fc096817b918a0ea477d412d800205c4330817701fe00240bd8ae3138e154499680e9129221f4096803682f719840bb8203102e3354093417782e200245e241718c9a05920b4c00116e1059e0008bca82cb00046784085810a00da093c779024d057e089815e82c70e9401b415f865206e43c3816482bb20ec9b940b9800217c41378057108a289c0cb8a3a80d300042f88647159e462c11d806907da02e20adc97d034600da0aac0010489041e000810682a71c1c2a992e682970e9c05f414582f2009205cc5f10c8e) (q (ReplayFast.packedGroup 6 0x51c02a89a08077059c02e81510076008405581cf009e011c2a0804302060ea451d8f39178a02d41ff808d0eb63f9c7f688ef17de19b4497883117d200dc2f0806080bb00840558167039e013c023830b0a82059c202876111d63092027c0210156073c0278bef0a7a059c329804301be48cc42a8e0f1ff2054449e803b135215bc5e28bdb07520ffc65d863d098202bc061404f82ce010c919808102a1008602780470042010c0b3815f00b9008602780470086059c01084cd00b900860278047039e010c0b3802110ce04b47e6405da4660542027c167009e073c18580ed0086059c02e81510dca2f14072803680bb1ed40b3404f809e2fbc0e78167008601bc3c3815111562f6c2a684050c0e3f9c2af80fe809f059c330804f00be00b40a8878700ba073c110816680bf073c027805f0cc2059c021802100d9017e07f85e502ce0c2c02f80bf01d9017e0b3802d05260542027c1cf0aaa059c1858043009e155c6f88fc6809f073c0b38bdb009e2d2402f80ed010a02ec4a488f502ce0c2c20e840502be054202fcb490bd2073c0b3830b0295013e0e78bdb0176252447a866102ce0c2c021804f01da008402f806d882a3fb202fc04302ce1074079840302a2239c5e2404f929223d4330816702fe1e1c0a8804f083a017620080e11789013e02781668087017c076805d020601b40218151245a24f403f8bef00e201cc8508be9010603fc81884a505c5020e4fd853717b61574055407f808605440d5806d00be03b40b38407000f001c0178003000a03fc0558e5917b5010e02f80ed00ba059c113822b008e2fbc0218bc507de4684053899f116242849c5932d17d22f6c52580fe808701741158bef044e011c02f80ed02ce2a8c7e080ab01d214fc021840702c101b60e7805f01da059c203805d00da0544113822b008e08845f7406d80be03b402e816725f21ed45f7830b046a011a02fc16700da2fbc03f805f02a101fe0368bef00ba059c113817f008e02ac29f8855129223d40a9864d1789017e038811700bd01b602e8167046a08ac0238151080a06ac1d4806d039e369430388eb01fe44143e082151c4602aa036c05d045605440b381030006001472880ab17b6020c5e2405d82ce01b45e283ff169206a41d3805d17de012c0aa85e90202219c03f80ed120a208c3fa899b133e18f44be88b117b6072433580db01ad01fe1d3815f012a02ac29e812d01b90176036809f169217bc0b38bc507fe06a41d3807f02a222049b193551ba22274053816d0fbe236c88e805c80ff040c117803b008e025c41d807e813f2f145a481a902ce03b4482914f0e861cac0a8899b045e25f40238143061603fc0178bf280db2d240d48167074e01b40a889d515522f4c345880b065a03b40ba88db05b5025e0e7808b9b9a00da036cbd3065a08340258167080a2d240d483a70dc20e6407688dd0016039c0538b4902ce0ec40368be8810b0ee401b408390762d5402380f1256a227c48d8bb301fe01fe88785770c421dc405e87fb02e6097a035c009178a2fbc02f84010142441438d4063877e00da030c7050669015e1c0806a808b47241378e40803f25cc2bc90c10bee000c09c4001a18200f40b3809b02b2000414f80448003045c01983cd043e011c00080d50a964b6418a4001879a087c01b858b03ee002400080030aee02ac41480610e72204400f883b0115000606581f7001200042a68309010a011402b8787219603a42058e2480af39dc0764015808e0f34068809b001203fc00a815900ae087c08e80450006000402dc9db006d015e02383cd01a2048407f8009002a056402b80cb00660a842fe804500060004381827f013e1c5c758405783ee00240b6915712ae2254173897d032a178c0594015808e002404b80ff079a0344065812103ee00b400a805b0166006c04182e700ae05b48ab8895112e25f443c81c101c623b202bc2a10bfa00c402b8eae80b70f3400a807f01fe011c06880cb001202b402d84f914521c644ac89a3006e27f405180ce80b700b4076881101fe0f3409080d103ee00240b68195043e028c2c585df10d2016c492804521f6000c0008063006d01fe02380ff01a2032c33686470ce2030410f4015805a03b440880ff079a0484068807f03ee002402380f70c8e087c051858b0036016c11586290bf201140878109002a4e3c075847281ef011c00480ff01a207dc4db80b30036020c17380f702da03ee8ab815b112903de02380cb054217f475940dda23647d205bd3ef006d02c601890c0812b00b40e793eb01aa005c0b381cf012a089c33080b1102e080c09340b18cc2073c04a822701ba005c2f383fd0af602dc1ff80c317ca02c40bd8bda8163194431e85310982366473e80b08187179c5f28b4903520e6446e88b121423664453933917b502de00b8bc4812b005c04a825504a6111c1b289f2812b03dc04a810122f101a670d80368057191c4b98068802702dc07f40038006004a00dc167007a006c0b4401594524a2c0c8802a8027005400980c2815b08ac8894001800202b2026c001009903be000811080ef000403b40498002012204bc001012d029e00080a681db00044b0401d80020072071c00101c50386000812881ab0004102405d80020172068c001065d02ce00082aa8157000446840a380021cd204fc0010f65) (ReplayFast.packedGroup 6 0x3e0038009001601040008011015600343c58031001e19242ac801c801f001c0a881f500120034023800b0082000400880ab0f1600c401e854d0196003c07f85eb0e06004c567803f002a1104167861b02da1f7c8ab889310010056003800900160104000878b0062004c00680110156011c01e854d0196003c07f8703002a05b40ca9237006a260c2c68036802b0a8438b8f588027001c004800b008200043c58031001a00440558047007a1534065800f008a03fa007c5f707e90036000878b0062001c004800b0082009c05584cd0ace4afc0a8899302d20b9c0d391bb006d002e00080ed000e005c2f3885102a100060008007001204d40a881ab001601040068047009a507c07480f10eee02aa006c001000e002409a800d00960272006c00700120004020884f001600040038009026a05440d581f5008218fc938820f02ca03a43c180790baa1fe400680b7039d00360f5826b0e1e06da005c00700020024020863f01fe17943338941125e01a2000c00700120004023800b01fe00b402c8151039e003401e80a902d2003c1738029006d003e00380090002011c005802d02a2003c0548169013a19c433a8012801f002c01681510002011c00380090092003c049802a801f001c004800b01fe003401e802d02a20004023800f015205a2007c00905ce06ec08393f4801b0034220800b005a054400380090002011ca0c8169034e192402c8103020e13d406c800f0be20ab40698164801b002c0168151000e00240008047283205a40d38059039e03fc0838e531316039c93193cd1c760362005c001008e002ca0c8007001205a4083803a801700040238081000e00343c58001008e054400480a902d2002c024809d003e008c06c86710bee0ab400a402380c6228200fc007001200040238151015205a4024802b05ce041c450400b800e00240a88169005e002c17389d3006d002e0038009007a00040238169001a00bc0058165003e02ac4338533018a1e2c2fb80490c8e00ac3488057006e0efc5ee401f800e05440048169001a1e2c2fb8001008e012400f809d0ce2008c15680d8804707d48db889b21ba008c72d84a6803f00ac00f91c28017001c0048001008e0124005809c805f001c00481510002011c04e8007001201240038009081600560058164801b000402385790206073c0f5883b023e05ba000c015000247247d48039039d000600a802f02a2001c00481f50092019c0298001039e00e497480ab01ea227444f800b125e236c4b881650816010c06480c7029200dc205854103561c141d68e6f022a06b43ce8e67073a1d7c1998331001a1aec124404382920332000c015005e001c004883b1ca2000201cc007001200f4065809b002a17dc0178151035607d408b891d0a9a02ac3c3855f08ea432c95080e9145a12fc1078f551136227c487887909d61e3c0954015800e00240178151022e012407f805901f202ac01c8043009e19dc9e78014809f001c004803d019603fc0e78703009e4b740b4819505421c5c79b404f800e002401e81cf008b016c1734043800e002401c803d019603fc021826f01820b9a021c039000e002408b80490016005600a81648073001c004802f02a203fc07c80ab0f0e01640e787030aa617ac024864900ea15643fb88ab0b8611ac005816511b2162c747828f01b100060008164805f00e4021883b005d010e003800902d206a4083802d0bee045c08190c1007a032c02182e70b16498c44484f5110a182c0fb844100fa059423589a91466023c2e5866f145a38d4091870a808700b4660802f805e073a01dc1a90bee001c004856b26720b9c2c5926309ea22142848441131a1da437d8edb096602ac235865300f900e6016800700120124081822b03620fac51d402f800e002404581688023001c0768027008e002428c81510a8200440b2807703ee46844ce891b005e022407680070f1600240b48369016203fa017c7630012026c01e90d90b6e146a008c00701da009c023851902a215041638aa9101648ec4cd899d12fa21e4003800902d20044023402781da1d8c0038027045e00ba013c0070012009c0b48cbb000e0024a0c803d0bf203b40a880ef0f46182431380ff01d211ac2bc8099008a053a013c0ed0ec6001c0138f2d005f07c40a840278012059403b81f723420da44cc80ff239244ac01e88b305cd008625b84b50df611ac65a4007808600843c5800702a200bc0768087012a3ea40238bef004e2d2401c8bdb0d4200da01cc021008600bc076800702a2021c7d48bef004e2d240b383a70f160254023825d0ada02ac29f81231fb1009e0108043005e03b40038151010e3ea45f7878b012a011c0b388e7178a179c1ff80371e1a0c14479802711621f7c8508c2f17d216a45ed402f800e0544010804302ce00ec5f78005005e00e4567805100ca24e47f8403b82ce00ec5a4800702a2013c023891910162aa4482404f80762d242f48021000e05440218f2d02022f1412c81810fe900ee0b38021000e0544021810311ce2f148d083ef133e029c45890a117d2257c1cf803716024f1c2dd8090800f00ec076800725f22fba003c03b01da059c20281ab000e008201dc021008600ec5f780031f5202ac07f80f90172011a01dc167004219840f5813b00d5008601d81cf01da059c20380210156))) (q (ReplayFast.packedGroup 3 0x3e0238013000e00240058041000200340e78005007a000c055809b01da0b9c2c5800f01fe17dc2bb801702d205e4008844101f6185c2c58535019619549318021110a222c03d8cbf00fa21e428940178982195400482c702ca01dc00ad1a103ee1862009c0070012002c0208001001a073c002803d0196000c05580ed02a207d4268904100662244486807b05ce409c808858b0bc205a422080a30bf215dc25a846b152d004606580191cc1003e00380090016010400681cf000a00f400180ab0a6a032c312801b0f5a0092006c0070012002c02080010f1600c40068047002202ac0078113156218a407f92dd02d1) (q (ReplayFast.packedGroup 2 0x162c00a4011800e002400080ef000e002400080ed0016010400681cf001e00440b4815100a60292008c2350b2e0272007c0070012002c020800d039e011c009800f002208ac09f82c7024100460078047000e00240058041001a073c002803d000602ac00481690c8e17c408381a922ce244480884410989) (ReplayFast.packedGroup 1 0xf000e00240058041000200340e78005007a000c05584c1013603b432a8011193a1d2c173816500ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36698 : (runProg 6 (evenMask 217) (s36698,get4 s36698 0) p36698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h78 h84 h87 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u91 := (R u27 Z1360 27)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s36698 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7401,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R Z4168 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,(R Z5200 u84 84),Z1575,Z1575⟩,⟨(R u45 Z2299 45),(R Z6268 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z158,Z3415,(R Z7803 u95 95),Z158⟩,⟨Z991,Z4586,Z991,Z991⟩,⟨Z1837,(R Z5392 u84 84),Z1837,Z1837⟩,⟨Z2486,(R Z6609 u95 95),Z2486,Z2486⟩⟩,⟨⟨(R u87 Z334 87),Z3649,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z4798 u84 84),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z1988,Z5738,Z1988,Z1988⟩,⟨(R u60 Z2642 60),(R Z6847 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z478,Z3858,Z478,Z478⟩,⟨Z1348,(R (R Z5045 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2097,Z5976,Z2097,Z2097⟩,⟨Z2830,(R Z7186 u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3232 u59 59) u64 64),(R Z7504 u95 95),(R u65 Z28 65)⟩,⟨(R Z774 u95 95),(R (R Z4247 u62 62) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1669,Z5262,Z1669,Z1669⟩,⟨(R u109 Z2316 109),Z6332,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3465,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1007,Z4677,Z1007,Z1007⟩,⟨Z1869,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3708,Z365,Z365⟩,⟨(R u87 Z1237 87),(R (R Z4874 u62 62) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2038,(R (R Z5772 u62 62) u126 126),Z2038,Z2038⟩,⟨(R u49 Z2694 49),Z6881,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3886,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1416 27),(R (R Z5079 u78 78) u84 84),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨Z2177,Z6032,Z2177,Z2177⟩,⟨Z2868,(R Z7282 u64 64),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3310,Z7641,(R u65 Z62 65)⟩,⟨(R Z827 u78 78),(R (R (R Z4308 u62 62) u84 84) u126 126),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1731,(R (R Z5301 u62 62) u126 126),Z1731,Z1731⟩,⟨(R u45 Z2334 45),Z6412,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R (R Z4732 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u45 Z1892 45),Z5603,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2530 49),Z6758,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z393,Z3760,Z393,Z393⟩,⟨(R Z1302 u91 91),(R Z4912 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2059,(R (R Z5812 u62 62) u126 126),Z2059,Z2059⟩,⟨(R (R Z2759 u22 22) u62 62),Z6972,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4042 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,(R Z5143 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2227 107),Z6088,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,(R (R Z7331 u16 16) u64 64),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,(R Z7681 u64 64),(R u1 Z101 1)⟩,⟨(R Z908 u22 22),Z4466,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1778,(R Z5366 u84 84),Z1778,Z1778⟩,⟨Z2435,Z6484,Z2435,Z2435⟩⟩,⟨⟨(R Z295 u78 78),Z3598,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R Z4764 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1962,Z5639,Z1962,Z1962⟩,⟨(R u49 Z2578 49),Z6796,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1319 30),(R (R (R Z4964 u22 22) u62 62) u126 126),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2081,(R (R Z5848 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2793,(R Z7062 u16 16),Z2793,Z2793⟩⟩,⟨⟨Z608,(R (R Z4113 u62 62) u126 126),Z608,Z608⟩,⟨Z1510,(R Z5173 u78 78),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6168 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 Z2949 60),(R Z7360 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7424,(R u1 Z12 1)⟩,⟨(R u30 Z688 30),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1582,(R Z5204 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2303 45),(R Z6280 u16 16),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z162,Z3434,Z7818,Z162⟩,⟨Z995,Z4604,Z995,Z995⟩,⟨Z1847,(R Z5398 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2494 49),(R (R Z6628 u64 64) u95 95),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z341,Z3654,Z341,Z341⟩,⟨Z1220,(R (R Z4836 u62 62) u126 126),Z1220,Z1220⟩,⟨Z1992,(R (R Z5745 u62 62) u126 126),Z1992,Z1992⟩,⟨(R u60 Z2648 60),(R Z6861 u95 95),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z485,Z3862,Z485,Z485⟩,⟨(R Z1355 u94 94),(R (R Z5052 u62 62) u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2101,Z5992,Z2101,Z2101⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3238,(R Z7523 u95 95),(R u65 Z32 65)⟩,⟨Z809,(R Z4272 u84 84),Z809,Z809⟩,⟨(R (R Z1673 u94 94) u95 95),Z5271,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4686 u62 62) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1877,(R (R (R Z5479 u22 22) u62 62) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2517 113),Z6717,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3718,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1247,Z4885,Z1247,Z1247⟩,⟨Z2047,(R (R Z5784 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R Z6901 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z3980 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u60 (R u27 Z1420 27) 60),(R (R Z5083 u78 78) u84 84),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2202,(R Z6040 u16 16),Z2202,Z2202⟩,⟨Z2873,(R (R Z7299 u16 16) u95 95),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3314 u126 126),Z7650,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5309,Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z6432,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z258,Z3546,Z258,Z258⟩,⟨Z1127,Z4743,Z1127,Z1127⟩,⟨(R u109 Z1924 109),Z5619,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2550 113),(R Z6772 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z398,Z3764,Z398,Z398⟩,⟨Z1307,(R (R (R Z4919 u62 62) u78 78) u126 126),Z1307,Z1307⟩,⟨Z2063,(R (R Z5821 u62 62) u126 126),Z2063,Z2063⟩,⟨Z2770,(R Z6993 u95 95),Z2770,Z2770⟩⟩,⟨⟨(R Z590 u16 16),Z4056,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),(R Z5151 u78 78),(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2232 107),(R Z6108 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2892,(R Z7338 u16 16),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,(R Z7741 u95 95),(R u65 Z116 65)⟩,⟨Z929,Z4534,Z929,Z929⟩,⟨Z1782,(R Z5372 u84 84),Z1782,Z1782⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6540 u95 95),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨(R u87 Z1180 87),Z4774,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1966,(R (R Z5645 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u49 Z2591 49),Z6812,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3818,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,(R (R Z4989 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2085,Z5856,Z2085,Z2085⟩,⟨(R Z2810 u23 23),Z7131,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z613,Z4120,Z613,Z613⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R Z5181 u62 62) u78 78) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u43 Z2249 43),Z6196,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2971 u62 62),(R (R Z7372 u16 16) u95 95),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3121 45),Z7434,(R u65 Z20 65)⟩,⟨(R Z747 u16 16),Z4204,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1591 27),(R Z5216 u22 22),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2308 45),(R (R Z6291 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z176,Z3451,Z176,Z176⟩,⟨Z999,Z4624,Z999,Z999⟩,⟨Z1856,(R Z5403 u84 84),Z1856,Z1856⟩,⟨(R u49 Z2505 49),Z6660,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3674,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1224 u22 22) u23 23),Z4860,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2006,Z5754,Z2006,Z2006⟩,⟨(R Z2675 u124 124),Z6869,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨(R u27 Z1361 27),(R Z5065 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6006,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7237 u64 64),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3258,Z7552,(R u1 Z38 1)⟩,⟨Z813,(R Z4291 u84 84),Z813,Z813⟩,⟨(R Z1677 u94 94),Z5279,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u109 Z2325 109),Z6376,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3498,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1068 u23 23),Z4692,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,(R (R (R Z5492 u22 22) u62 62) u126 126),Z1882,Z1882⟩,⟨(R u113 Z2521 113),Z6726,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3724,Z380,Z380⟩,⟨(R u27 Z1266 27),(R (R Z4899 u62 62) u126 126),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2051,Z5792,Z2051,Z2051⟩,⟨(R u113 Z2720 113),(R (R Z6924 u16 16) u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z3988 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1425,(R (R Z5094 u22 22) u78 78),Z1425,Z1425⟩,⟨Z2206,Z6056,Z2206,Z2206⟩,⟨Z2877,(R (R Z7306 u16 16) u64 64),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,(R Z7663 u95 95),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R Z5341 u84 84),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6448 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z276,Z3555,Z276,Z276⟩,⟨Z1134,(R (R Z4749 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1939,Z5626,Z1939,Z1939⟩,⟨(R u113 Z2554 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z402,Z3773,Z402,Z402⟩,⟨Z1311,(R Z4939 u84 84),Z1311,Z1311⟩,⟨Z2067,(R (R Z5830 u62 62) u126 126),Z2067,Z2067⟩,⟨Z2779,Z7017,Z2779,Z2779⟩⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,⟨(R u30 Z1468 30),(R Z5160 u78 78),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2236 107),Z6124,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2921 113),(R Z7347 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3376,(R (R Z7747 u64 64) u95 95),(R u65 Z126 65)⟩,⟨(R Z933 u84 84),(R (R Z4548 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1793 43),(R Z5377 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2477,Z6549,Z2477,Z2477⟩⟩,⟨⟨Z309,Z3617,Z309,Z309⟩,⟨(R u87 Z1187 87),(R Z4788 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1975,(R (R Z5715 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z463,Z3829,Z463,Z463⟩,⟨Z1327,(R (R Z5019 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2089,(R (R Z5864 u62 62) u126 126),Z2089,Z2089⟩,⟨Z2818,(R Z7173 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z617,(R Z4140 u78 78),Z617,Z617⟩,⟨(R u30 Z1522 30),(R Z5186 u78 78),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2269 107),Z6220,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7382 u16 16) u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3150 109),Z7448,(R u65 Z24 65)⟩,⟨Z752,Z4234,Z752,Z752⟩,⟨Z1630,Z5242,Z1630,Z1630⟩,⟨(R u45 Z2312 45),Z6304,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3460,Z185,Z185⟩,⟨Z1003,Z4652,Z1003,Z1003⟩,⟨Z1862,(R Z5408 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2509 113),Z6680,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3683,Z354,Z354⟩,⟨(R u87 Z1230 87),Z4868,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2020,Z5761,Z2020,Z2020⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6873 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z3882,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5072 u78 78),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2155,Z6016,Z2155,Z2155⟩,⟨Z2859,Z7255,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3263 u95 95),(R Z7570 u95 95),(R u1 Z42 1)⟩,⟨Z823,(R Z4298 u84 84),Z823,Z823⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5290 u62 62) u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2329,Z6392,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3506,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z4715 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1887,(R (R (R Z5504 u22 22) u62 62) u126 126),Z1887,Z1887⟩,⟨(R u49 Z2526 49),Z6745,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z384,Z3741,Z384,Z384⟩,⟨Z1287,(R (R Z4905 u78 78) u84 84),Z1287,Z1287⟩,⟨Z2055,(R (R Z5800 u62 62) u126 126),Z2055,Z2055⟩,⟨Z2734,(R Z6929 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z559 u91 91),Z4020,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1430,(R Z5123 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2218 43),(R Z6072 u95 95),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2881,(R (R Z7319 u16 16) u64 64),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3323,Z7673,(R u1 Z89 1)⟩,⟨(R Z904 u22 22),Z4448,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1773,(R Z5348 u84 84),Z1773,Z1773⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6464 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z286,Z3574,Z286,Z286⟩,⟨(R Z1143 u94 94),(R Z4757 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1953,Z5632,Z1953,Z1953⟩,⟨(R u113 Z2558 113),Z6787,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨Z1315,(R Z4946 u84 84),Z1315,Z1315⟩,⟨Z2077,(R (R Z5841 u62 62) u126 126),Z2077,Z2077⟩,⟨(R Z2784 u126 126),(R Z7030 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z603,Z4096,Z603,Z603⟩,⟨(R u30 Z1474 30),(R Z5167 u78 78),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2240 107),Z6148,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),(R Z7356 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,Z3395,(R Z7762 u64 64),Z139⟩,⟨(R Z959 u23 23),(R (R Z4581 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1819 107),(R Z5385 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2482,(R Z6568 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u87 Z329 87),Z3632,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z4793 u84 84),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z1982,Z5727,Z1982,Z1982⟩,⟨(R u113 Z2617 113),(R Z6840 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,Z3843,Z472,Z472⟩,⟨Z1341,(R (R Z5034 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2093,Z5960,Z2093,Z2093⟩,⟨(R u87 Z2822 87),(R Z7181 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4153 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5195 u84 84),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u107 Z2275 107),(R Z6252 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3037 107),(R (R Z7387 u16 16) u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7405,(R u1 Z5 1)⟩,⟨(R u109 Z660 109),(R Z4170 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,(R Z5201 u84 84),Z1576,Z1576⟩,⟨(R u45 Z2300 45),(R Z6272 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z159,Z3417,(R (R Z7807 u64 64) u95 95),Z159⟩,⟨Z992,Z4592,Z992,Z992⟩,⟨Z1840,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1840,Z1840⟩,⟨(R u49 Z2490 49),(R Z6612 u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z335,Z3651,Z335,Z335⟩,⟨Z1201,(R Z4805 u22 22),Z1201,Z1201⟩,⟨Z1989,(R (R Z5741 u62 62) u126 126),Z1989,Z1989⟩,⟨(R u60 Z2645 60),(R Z6856 u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z480,Z3859,Z480,Z480⟩,⟨Z1349,Z5046,Z1349,Z1349⟩,⟨Z2098,Z5980,Z2098,Z2098⟩,⟨(R u87 Z2831 87),(R (R Z7187 u16 16) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3234 u59 59) u64 64),Z7507,(R u65 Z29 65)⟩,⟨(R Z775 u95 95),(R (R Z4248 u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1670,(R (R Z5266 u62 62) u126 126),Z1670,Z1670⟩,⟨(R u109 Z2317 109),Z6336,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3467,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1008,Z4678,Z1008,Z1008⟩,⟨Z1873,(R (R (R Z5441 u22 22) u62 62) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z366,Z3710,Z366,Z366⟩,⟨Z1241,Z4876,Z1241,Z1241⟩,⟨Z2043,Z5774,Z2043,Z2043⟩,⟨(R u49 Z2700 49),(R Z6885 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3898,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z5080 u78 78) u84 84),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2178,Z6036,Z2178,Z2178⟩,⟨Z2869,(R Z7291 u64 64),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3311 u124 124) u126 126),(R Z7644 u95 95),(R u65 Z63 65)⟩,⟨Z828,(R Z4312 u84 84),Z828,Z828⟩,⟨Z1742,Z5302,Z1742,Z1742⟩,⟨(R u45 Z2336 45),(R Z6420 u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3522,Z244,Z244⟩,⟨Z1122,(R Z4733 u78 78),Z1122,Z1122⟩,⟨(R u45 Z1898 45),Z5604,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2531 49),Z6762,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z394,Z3761,Z394,Z394⟩,⟨(R Z1304 u91 91),(R Z4915 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2060,(R (R Z5816 u62 62) u126 126),Z2060,Z2060⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z6974 u95 95),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4044 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),(R Z5144 u78 78),(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2228 107),Z6092,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2889,(R Z7333 u16 16),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,(R Z7687 u64 64),(R u1 Z102 1)⟩,⟨Z926,Z4520,Z926,Z926⟩,⟨Z1779,(R Z5367 u84 84),Z1779,Z1779⟩,⟨(R Z2456 u64 64),Z6488,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3599,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1175 87),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1963,(R (R Z5641 u62 62) u126 126),Z1963,Z1963⟩,⟨(R u49 Z2579 49),Z6800,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1320 30),Z4981,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2082,Z5849,Z2082,Z2082⟩,⟨Z2795,(R Z7065 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z610,(R (R Z4114 u62 62) u126 126),Z610,Z610⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z5174 u78 78),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u43 Z2246 43),Z6180,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u60 Z2950 60),(R (R Z7361 u16 16) u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3105,(R Z7426 u95 95),(R u1 Z16 1)⟩,⟨(R Z693 u16 16),(R Z4189 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 Z1584 27),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2305 45),(R Z6284 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z164,Z3436,(R Z7822 u64 64),Z164⟩,⟨Z996,Z4608,Z996,Z996⟩,⟨Z1849,(R Z5399 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2495 49),Z6640,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3656,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1221,Z4853,Z1221,Z1221⟩,⟨Z1993,Z5746,Z1993,Z1993⟩,⟨Z2651,(R (R Z6862 u64 64) u95 95),Z2651,Z2651⟩⟩,⟨⟨Z488,Z3863,Z488,Z488⟩,⟨(R Z1356 u94 94),(R (R Z5056 u62 62) u126 126),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5997 u95 95),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z7213,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3239,Z7525,(R u65 Z34 65)⟩,⟨Z810,(R Z4280 u84 84),Z810,Z810⟩,⟨(R (R Z1674 u94 94) u95 95),Z5273,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2322 109),Z6356,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3493,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4688 u62 62) u126 126),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1878,(R Z5484 u22 22),Z1878,Z1878⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3719,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1253 u84 84),(R (R Z4887 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2048,(R (R Z5788 u62 62) u126 126),Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R Z6917 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z3984,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1421 27),(R (R Z5084 u78 78) u84 84),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨Z2203,Z6044,Z2203,Z2203⟩,⟨Z2874,(R Z7300 u16 16),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3315 u124 124),(R Z7651 u64 64),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4363 u22 22) u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5312 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u109 Z2360 109),Z6436,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z262,Z3547,Z262,Z262⟩,⟨Z1128,Z4744,Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5620,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2551 113),(R Z6773 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z399,Z3765,Z399,Z399⟩,⟨(R u30 Z1308 30),(R Z4920 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2064,Z5823,Z2064,Z2064⟩,⟨Z2772,Z6994,Z2772,Z2772⟩⟩,⟨⟨(R Z591 u16 16),(R Z4060 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R (R Z5155 u62 62) u78 78) u126 126),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2233 107),Z6112,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,(R Z7341 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R Z7742 u95 95),(R u65 Z117 65)⟩,⟨(R Z930 u84 84),(R (R Z4545 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1784,(R Z5373 u84 84),Z1784,Z1784⟩,⟨(R (R Z2460 u16 16) u64 64),Z6544,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3614,Z302,Z302⟩,⟨(R u87 Z1181 87),Z4780,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1967,Z5646,Z1967,Z1967⟩,⟨(R u113 Z2602 113),Z6819,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u30 Z1324 30),Z5006,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2086,(R (R Z5858 u62 62) u126 126),Z2086,Z2086⟩,⟨(R Z2811 u23 23),(R (R Z7151 u64 64) u95 95),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z614,(R Z4124 u78 78),Z614,Z614⟩,⟨(R Z1517 u94 94),(R Z5182 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6204 u95 95),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z2982,(R (R Z7375 u16 16) u95 95),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3143 109),Z7442,(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R (R (R Z5220 u22 22) u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 Z2309 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z178,Z3452,Z178,Z178⟩,⟨Z1000,Z4628,Z1000,Z1000⟩,⟨Z1858,(R Z5404 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2506 113),Z6664,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3675,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1225 u22 22) u23 23),Z4861,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2015,Z5755,Z2015,Z2015⟩,⟨(R (R Z2676 u84 84) u124 124),Z6870,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨(R u27 Z1362 27),(R Z5068 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6007,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,Z7238,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3260 u95 95),Z7559,(R u1 Z39 1)⟩,⟨Z820,(R Z4292 u84 84),Z820,Z820⟩,⟨Z1678,Z5281,Z1678,Z1678⟩,⟨(R u109 Z2326 109),Z6380,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1070 87),Z4696,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1884,(R Z5494 u22 22),Z1884,Z1884⟩,⟨Z2522,(R Z6730 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z381,Z3733,Z381,Z381⟩,⟨(R u27 Z1267 27),Z4900,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2052,(R (R Z5794 u62 62) u126 126),Z2052,Z2052⟩,⟨(R u113 Z2725 113),(R Z6925 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3992 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1426 60),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u43 Z2212 43),Z6060,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z7308 u16 16),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,(R Z7665 u95 95),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4436,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R Z5342 u84 84),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6452,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z277,Z3557,Z277,Z277⟩,⟨Z1137,(R Z4751 u78 78),Z1137,Z1137⟩,⟨Z1943,Z5627,Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6779,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z403,Z3774,Z403,Z403⟩,⟨(R u30 Z1312 30),(R Z4941 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2068,(R (R Z5833 u62 62) u126 126),Z2068,Z2068⟩,⟨(R Z2781 u126 126),(R Z7021 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z597,Z4084,Z597,Z597⟩,⟨(R u30 Z1471 30),(R Z5161 u78 78),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2237 107),Z6130,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2924 113),(R Z7351 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,Z7754,(R u65 Z127 65)⟩,⟨Z934,Z4556,Z934,Z934⟩,⟨Z1807,(R Z5378 u84 84),Z1807,Z1807⟩,⟨Z2479,Z6552,Z2479,Z2479⟩⟩,⟨⟨Z315,Z3618,Z315,Z315⟩,⟨(R u87 Z1190 87),(R Z4789 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1976,Z5716,Z1976,Z1976⟩,⟨(R u113 Z2613 113),(R Z6828 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z3830,Z466,Z466⟩,⟨Z1335,Z5023,Z1335,Z1335⟩,⟨Z2090,(R (R Z5868 u62 62) u126 126),Z2090,Z2090⟩,⟨Z2819,(R Z7174 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z618,(R Z4146 u78 78),Z618,Z618⟩,⟨(R u30 Z1525 30),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2270 107),(R Z6240 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7383 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3151 109),Z7451,(R u65 Z25 65)⟩,⟨Z755,Z4240,Z755,Z755⟩,⟨(R u30 Z1636 30),Z5243,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2313 109),Z6312,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3462,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1004,Z4656,Z1004,Z1004⟩,⟨Z1863,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1863,Z1863⟩,⟨(R u113 Z2510 113),Z6684,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3684,Z356,Z356⟩,⟨(R u87 Z1231 87),Z4869,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2021,Z5764,Z2021,Z2021⟩,⟨Z2681,Z6876,Z2681,Z2681⟩⟩,⟨⟨(R Z507 u78 78),Z3883,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u27 Z1384 27) u59 59),(R (R Z5075 u78 78) u84 84),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2174,Z6020,Z2174,Z2174⟩,⟨(R Z2865 u64 64),Z7272,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3298,Z7591,(R u1 Z43 1)⟩,⟨(R Z824 u78 78),(R Z4300 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5296 u62 62) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2330 45),(R Z6400 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3512,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,(R (R Z4716 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1888,(R (R (R Z5508 u22 22) u62 62) u126 126),Z1888,Z1888⟩,⟨(R u49 Z2527 49),Z6749,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1290,(R Z4908 u78 78),Z1290,Z1290⟩,⟨Z2056,(R (R Z5805 u62 62) u126 126),Z2056,Z2056⟩,⟨Z2746,(R (R Z6931 u16 16) u64 64),Z2746,Z2746⟩⟩,⟨⟨Z565,Z4028,Z565,Z565⟩,⟨(R u60 Z1431 60),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2223 43),Z6076,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2883,(R Z7321 u16 16),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,Z7676,(R u1 Z91 1)⟩,⟨(R Z905 u22 22),Z4450,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1774,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6472,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨Z1144,(R Z4758 u78 78),Z1144,Z1144⟩,⟨Z1955,Z5633,Z1955,Z1955⟩,⟨Z2574,Z6788,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R Z4947 u84 84),Z1316,Z1316⟩,⟨Z2078,Z5842,Z2078,Z2078⟩,⟨(R Z2786 u126 126),(R Z7036 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z604,Z4100,Z604,Z604⟩,⟨(R u30 Z1475 30),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2241 107),Z6152,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),(R Z7357 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,Z3397,(R Z7765 u64 64),Z141⟩,⟨(R u87 Z981 87),(R (R Z4582 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1827 107),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2483,(R Z6604 u95 95),Z2483,Z2483⟩⟩,⟨⟨Z331,Z3635,Z331,Z331⟩,⟨(R u87 Z1197 87),(R Z4794 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1985,(R (R Z5730 u62 62) u126 126),Z1985,Z1985⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨Z474,Z3845,Z474,Z474⟩,⟨Z1342,(R (R Z5040 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2094,Z5964,Z2094,Z2094⟩,⟨(R u87 Z2823 87),(R Z7182 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4156 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z5197 u84 84),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u107 Z2277 107),(R Z6256 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3042 107),(R Z7390 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7406,(R u1 Z7 1)⟩,⟨(R u109 Z663 109),(R Z4172 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u27 Z1578 27),(R Z5202 u84 84),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2301 45),(R Z6273 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z160,Z3432,(R (R Z7814 u64 64) u95 95),Z160⟩,⟨Z993,Z4596,Z993,Z993⟩,⟨Z1843,(R Z5396 u84 84),Z1843,Z1843⟩,⟨(R u49 Z2491 49),(R Z6616 u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3652,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,(R Z4809 u22 22),Z1218,Z1218⟩,⟨Z1990,Z5742,Z1990,Z1990⟩,⟨(R u60 Z2646 60),(R Z6857 u95 95),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨Z1353,Z5047,Z1353,Z1353⟩,⟨Z2099,Z5984,Z2099,Z2099⟩,⟨(R u87 Z2832 87),Z7191,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3236 u59 59) u64 64),(R Z7511 u64 64),(R u65 Z30 65)⟩,⟨(R Z776 u95 95),Z4252,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1671,Z5267,Z1671,Z1671⟩,⟨(R u109 Z2319 109),Z6340,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3488,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1009,Z4679,Z1009,Z1009⟩,⟨Z1875,(R (R (R Z5462 u22 22) u62 62) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z369,Z3712,Z369,Z369⟩,⟨Z1242,Z4879,Z1242,Z1242⟩,⟨Z2044,(R (R Z5777 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u113 Z2708 113),Z6895,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,(R (R Z3966 u62 62) u126 126),Z512,Z512⟩,⟨(R u27 Z1418 27),(R (R Z5081 u78 78) u84 84),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2179,(R Z6037 u16 16),Z2179,Z2179⟩,⟨Z2870,(R Z7295 u16 16),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3312 u124 124) u126 126),Z7646,(R u65 Z64 65)⟩,⟨(R Z829 u78 78),(R Z4336 u22 22),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1743,(R (R Z5305 u62 62) u126 126),Z1743,Z1743⟩,⟨(R u45 Z2338 45),Z6424,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨Z1124,(R Z4735 u84 84),Z1124,Z1124⟩,⟨(R u45 Z1899 45),(R (R Z5606 u62 62) u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2532 49),(R Z6764 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z396,Z3762,Z396,Z396⟩,⟨Z1305,(R Z4916 u78 78),Z1305,Z1305⟩,⟨Z2061,Z5818,Z2061,Z2061⟩,⟨Z2763,Z6977,Z2763,Z2763⟩⟩,⟨⟨(R Z588 u16 16),Z4048,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R (R Z5146 u62 62) u78 78) u126 126),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u107 Z2229 107),Z6096,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2890,(R (R Z7335 u16 16) u95 95),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3341,Z7695,(R u1 Z104 1)⟩,⟨Z927,Z4530,Z927,Z927⟩,⟨Z1780,(R Z5368 u84 84),Z1780,Z1780⟩,⟨(R Z2457 u16 16),(R Z6492 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z298 u78 78),Z3601,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1177 87),(R Z4767 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1964,Z5642,Z1964,Z1964⟩,⟨(R u49 Z2587 49),Z6801,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨Z2083,(R (R Z5852 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2804,(R (R Z7067 u16 16) u64 64),Z2804,Z2804⟩⟩,⟨⟨Z611,(R (R Z4115 u62 62) u126 126),Z611,Z611⟩,⟨(R (R Z1514 u94 94) u95 95),(R (R (R Z5176 u62 62) u78 78) u126 126),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u43 Z2247 43),Z6184,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 Z2960 60),(R (R Z7370 u16 16) u95 95),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3117 45),Z7429,(R u1 Z18 1)⟩,⟨Z724,(R Z4192 u84 84),Z724,Z724⟩,⟨(R u27 Z1585 27),(R Z5207 u84 84),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2306 45),(R Z6288 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z165,Z3437,(R Z7836 u64 64),Z165⟩,⟨Z997,(R (R Z4616 u62 62) u126 126),Z997,Z997⟩,⟨Z1850,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1850,Z1850⟩,⟨(R u49 Z2496 49),Z6648,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3671,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z4857 u62 62) u126 126),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z1994,(R (R Z5748 u62 62) u126 126),Z1994,Z1994⟩,⟨Z2660,Z6863,Z2660,Z2660⟩⟩,⟨⟨Z489,Z3864,Z489,Z489⟩,⟨(R Z1358 u94 94),(R (R Z5057 u78 78) u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6000 u95 95),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,Z7235,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z35,Z3242,Z7526,Z35⟩,⟨Z811,(R Z4282 u84 84),Z811,Z811⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5275 u62 62) u126 126),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 Z2323 109),Z6364,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4689,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1879,(R (R (R Z5486 u22 22) u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2519 113),Z6721,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3721,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R Z4892 u62 62) u126 126),Z1254,Z1254⟩,⟨Z2049,Z5789,Z2049,Z2049⟩,⟨(R u113 Z2718 113),(R Z6918 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z3985 u84 84),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,⟨Z2875,(R Z7302 u16 16),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3316 u124 124) u126 126),(R Z7660 u95 95),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z5319 u22 22) u84 84),Z1756,Z1756⟩,⟨(R (R Z2381 u78 78) u126 126),Z6440,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R Z268 u22 22),Z3550,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1131,Z4745,Z1131,Z1131⟩,⟨(R u109 Z1930 109),Z5621,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2552 113),(R Z6774 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z400,Z3767,Z400,Z400⟩,⟨Z1309,Z4931,Z1309,Z1309⟩,⟨Z2065,(R (R Z5826 u62 62) u126 126),Z2065,Z2065⟩,⟨Z2773,Z6995,Z2773,Z2773⟩⟩,⟨⟨Z592,(R Z4064 u22 22),Z592,Z592⟩,⟨Z1466,(R Z5156 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6116,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2898 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R Z7743 u95 95),(R u65 Z118 65)⟩,⟨(R Z931 u84 84),(R (R Z4546 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u43 Z1789 43),(R Z5375 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2475,Z6546,Z2475,Z2475⟩⟩,⟨⟨Z304,Z3615,Z304,Z304⟩,⟨(R u87 Z1184 87),(R (R Z4782 u62 62) u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1968,(R (R Z5648 u62 62) u126 126),Z1968,Z1968⟩,⟨(R u113 Z2603 113),(R Z6821 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u30 Z1325 30),(R (R Z5010 u62 62) u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2087,Z5859,Z2087,Z2087⟩,⟨Z2815,Z7160,Z2815,Z2815⟩⟩,⟨⟨Z615,(R (R Z4128 u78 78) u84 84),Z615,Z615⟩,⟨(R Z1518 u95 95),(R Z5183 u78 78),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u43 Z2251 43),Z6208,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2992,(R (R (R Z7376 u16 16) u64 64) u95 95),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3145 109),(R Z7445 u95 95),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4224,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1626 30),Z5239,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2310 45),Z6296,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z180,Z3454,Z180,Z180⟩,⟨Z1001,Z4636,Z1001,Z1001⟩,⟨Z1859,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2507 113),(R Z6669 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z348,Z3680,Z348,Z348⟩,⟨(R Z1227 u22 22),Z4864,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2017,Z5757,Z2017,Z2017⟩,⟨(R (R Z2678 u84 84) u124 124),Z6871,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨(R u27 Z1365 27),(R Z5069 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6008,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,Z7246,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3261 u95 95),(R Z7560 u64 64),(R u1 Z40 1)⟩,⟨Z821,(R Z4294 u84 84),Z821,Z821⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5283 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2327 109),Z6384,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3501,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1071 87),(R (R Z4704 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1885,(R (R (R Z5497 u22 22) u62 62) u126 126),Z1885,Z1885⟩,⟨(R u49 Z2523 49),(R Z6732 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z382,Z3735,Z382,Z382⟩,⟨Z1279,(R (R Z4903 u62 62) u126 126),Z1279,Z1279⟩,⟨Z2053,Z5797,Z2053,Z2053⟩,⟨(R u113 Z2726 113),(R Z6926 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4012,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1428 60),(R Z5117 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2214 43),Z6064,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R Z7314 u16 16),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z87,Z3321,(R (R Z7666 u64 64) u95 95),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4438,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z5343 u84 84),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6454,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z283,Z3559,Z283,Z283⟩,⟨Z1140,(R (R Z4752 u78 78) u84 84),Z1140,Z1140⟩,⟨Z1946,Z5628,Z1946,Z1946⟩,⟨(R u113 Z2556 113),Z6781,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z404,Z3794,Z404,Z404⟩,⟨(R u30 Z1313 30),(R Z4942 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2069,(R (R Z5837 u62 62) u126 126),Z2069,Z2069⟩,⟨(R Z2782 u126 126),Z7024,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,⟨(R u30 Z1472 30),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2238 107),Z6132,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2928 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3392,Z7755,(R u65 Z128 65)⟩,⟨Z936,Z4560,Z936,Z936⟩,⟨(R u107 Z1815 107),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2480,Z6556,Z2480,Z2480⟩⟩,⟨⟨Z318,Z3619,Z318,Z318⟩,⟨(R u87 Z1193 87),(R Z4791 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1979,Z5719,Z1979,Z1979⟩,⟨(R u113 Z2614 113),Z6829,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z470,Z3831,Z470,Z470⟩,⟨Z1336,(R (R Z5027 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2091,(R (R Z5871 u62 62) u126 126),Z2091,Z2091⟩,⟨(R u87 Z2820 87),(R Z7176 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4148 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1531 30),(R Z5189 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2272 107),(R Z6244 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2996 u124 124),(R Z7385 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3153 u126 126),Z7474,(R u65 Z26 65)⟩,⟨Z772,(R (R Z4245 u62 62) u126 126),Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5245 u62 62) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),(R Z6320 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3463,Z189,Z189⟩,⟨Z1005,(R (R Z4666 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1866,(R Z5411 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2511 113),(R Z6688 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3688,Z359,Z359⟩,⟨(R u87 Z1235 87),Z4870,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2022,(R (R Z5766 u62 62) u126 126),Z2022,Z2022⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3884,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u27 Z1385 27) u59 59),(R (R Z5077 u78 78) u84 84),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2175,Z6024,Z2175,Z2175⟩,⟨(R Z2866 u64 64),Z7278,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3299,(R Z7622 u64 64),(R u1 Z44 1)⟩,⟨(R Z825 u78 78),(R (R (R Z4305 u62 62) u84 84) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2331 45),Z6404,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1082 87),(R (R Z4729 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1889,Z5600,Z1889,Z1889⟩,⟨(R u49 Z2528 49),Z6752,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z390,Z3758,Z390,Z390⟩,⟨Z1299,(R Z4910 u78 78),Z1299,Z1299⟩,⟨Z2057,Z5807,Z2057,Z2057⟩,⟨(R (R Z2756 u22 22) u62 62),Z6947,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z573,Z4036,Z573,Z573⟩,⟨(R u60 Z1432 60),(R Z5138 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R u43 Z2225 43) u59 59),Z6080,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z2884,(R Z7322 u16 16),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R Z7677 u64 64),(R u1 Z92 1)⟩,⟨(R Z906 u22 22),(R (R Z4462 u62 62) u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1775,(R Z5363 u84 84),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6476,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨(R Z1145 u94 94),(R Z4759 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1956,(R (R Z5636 u62 62) u126 126),Z1956,Z1956⟩,⟨Z2575,(R Z6792 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z411 1),Z3810,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1317,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1317,Z1317⟩,⟨Z2079,Z5843,Z2079,Z2079⟩,⟨Z2787,(R Z7052 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨Z1477,(R Z5171 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2243 43),Z6156,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z7358 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z146,Z3399,(R Z7797 u95 95),Z146⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4583 u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u107 Z1828 107),(R Z5390 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2484,(R Z6605 u95 95),Z2484,Z2484⟩⟩,⟨⟨(R u87 Z332 87),Z3639,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1198 87) u95 95),(R Z4795 u84 84),(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z1986,Z5732,Z1986,Z1986⟩,⟨(R u60 Z2633 60),Z6843,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z475,Z3847,Z475,Z475⟩,⟨Z1343,Z5042,Z1343,Z1343⟩,⟨Z2095,(R Z5968 u16 16),Z2095,Z2095⟩,⟨Z2827,(R Z7183 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u45 Z637 45),(R Z4160 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R Z5198 u84 84),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R Z2294 u124 124),(R (R Z6261 u16 16) u95 95),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7391 u16 16) u64 64),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 (R Z3076 u59 59) 60),(R Z7410 u64 64),(R u1 Z8 1)⟩,⟨(R u109 Z664 109),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u27 Z1579 27),(R Z5203 u84 84),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2302 45),(R Z6276 u16 16),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z161,Z3433,(R Z7815 u95 95),Z161⟩,⟨Z994,Z4600,Z994,Z994⟩,⟨Z1844,(R Z5397 u84 84),Z1844,Z1844⟩,⟨(R u49 Z2492 49),(R Z6620 u95 95),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3653,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,(R (R (R Z4811 u22 22) u62 62) u126 126),Z1219,Z1219⟩,⟨Z1991,Z5743,Z1991,Z1991⟩,⟨Z2647,(R Z6858 u95 95),Z2647,Z2647⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R Z1354 u94 94),(R (R Z5049 u62 62) u126 126),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2100,Z5990,Z2100,Z2100⟩,⟨(R u87 Z2833 87),Z7192,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3237 u59 59),Z7520,(R u65 Z31 65)⟩,⟨Z808,(R Z4262 u84 84),Z808,Z808⟩,⟨(R (R Z1672 u94 94) u95 95),Z5269,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),(R Z6348 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z194,Z3489,Z194,Z194⟩,⟨Z1014,Z4680,Z1014,Z1014⟩,⟨Z1876,(R (R (R Z5471 u22 22) u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2516 113),(R Z6715 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z372,Z3716,Z372,Z372⟩,⟨Z1243,(R (R Z4881 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2046,(R (R Z5781 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u113 Z2712 113),(R Z6900 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3976,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1419 27),(R (R Z5082 u78 78) u84 84),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨Z2201,(R Z6038 u16 16),Z2201,Z2201⟩,⟨Z2871,(R Z7296 u16 16),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3313 u124 124) u126 126),Z7647,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1744,(R (R Z5308 u62 62) u126 126),Z1744,Z1744⟩,⟨(R u109 Z2356 109),Z6428,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3545,Z249,Z249⟩,⟨Z1125,Z4742,Z1125,Z1125⟩,⟨(R u109 Z1918 109),(R (R Z5615 u62 62) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2549 113),(R Z6767 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z397,Z3763,Z397,Z397⟩,⟨(R Z1306 u91 91),(R Z4917 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2062,Z5819,Z2062,Z2062⟩,⟨Z2764,(R Z6981 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z589,(R Z4052 u78 78),Z589,Z589⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),(R Z5147 u78 78),(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6100 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2891,(R Z7337 u16 16),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,(R Z7696 u64 64),(R u65 Z115 65)⟩,⟨Z928,Z4532,Z928,Z928⟩,⟨Z1781,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1781,Z1781⟩,⟨(R (R Z2458 u16 16) u64 64),Z6508,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z3602,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1178 87),(R Z4768 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1965,Z5643,Z1965,Z1965⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3817,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z4986,Z1322,Z1322⟩,⟨Z2084,(R (R Z5855 u62 62) u126 126),Z2084,Z2084⟩,⟨(R Z2809 u23 23),(R Z7127 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z612,(R (R Z4116 u62 62) u126 126),Z612,Z612⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5179 u78 78),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6188,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u60 Z2962 60),(R (R Z7371 u16 16) u95 95),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3119 45),(R Z7433 u64 64),(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4202,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1588,(R Z5214 u22 22),Z1588,Z1588⟩,⟨(R u45 Z2307 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z172,Z3439,Z172,Z172⟩,⟨Z998,Z4620,Z998,Z998⟩,⟨Z1853,(R Z5402 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2499 49),Z6653,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z344,Z3672,Z344,Z344⟩,⟨(R (R Z1223 u22 22) u23 23),Z4859,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z1995,(R (R Z5752 u62 62) u126 126),Z1995,Z1995⟩,⟨Z2666,Z6867,Z2666,Z2666⟩⟩,⟨⟨Z495,Z3866,Z495,Z495⟩,⟨(R Z1359 u94 94),(R Z5062 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6005,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,Z7236,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3248,(R Z7544 u95 95),(R u1 Z37 1)⟩,⟨Z812,(R Z4286 u84 84),Z812,Z812⟩,⟨(R Z1676 u95 95),Z5276,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u109 Z2324 109),(R Z6372 u95 95),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z211 1),Z3496,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1067 u22 22),Z4691,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1880,(R Z5487 u22 22),Z1880,Z1880⟩,⟨(R u113 Z2520 113),Z6725,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3722,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1255 27),(R (R Z4896 u62 62) u126 126),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2050,Z5791,Z2050,Z2050⟩,⟨(R u113 Z2719 113),(R Z6920 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z3987 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z5087 u78 78) u84 84),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨Z2205,Z6052,Z2205,Z2205⟩,⟨Z2876,(R Z7305 u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,(R Z7662 u95 95),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4366 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R (R (R (R Z5325 u22 22) u62 62) u84 84) u126 126),Z1768,Z1768⟩,⟨Z2382,Z6444,Z2382,Z2382⟩⟩,⟨⟨(R Z272 u22 22),Z3553,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1133,Z4747,Z1133,Z1133⟩,⟨(R u109 Z1931 109),(R (R Z5623 u62 62) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2553 113),(R Z6777 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z401,Z3771,Z401,Z401⟩,⟨Z1310,(R (R Z4935 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2066,Z5828,Z2066,Z2066⟩,⟨Z2776,Z6997,Z2776,Z2776⟩⟩,⟨⟨Z594,Z4072,Z594,Z594⟩,⟨(R u30 Z1467 30),(R Z5159 u78 78),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2235 107),Z6120,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2902 49),(R (R Z7345 u16 16) u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R Z7744 u95 95),(R u65 Z125 65)⟩,⟨(R Z932 u84 84),(R (R Z4547 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1792 43),(R Z5376 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2476,Z6548,Z2476,Z2476⟩⟩,⟨⟨Z307,Z3616,Z307,Z307⟩,⟨(R u87 Z1186 87),(R Z4786 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1969,(R (R Z5652 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3828,Z460,Z460⟩,⟨(R u30 Z1326 30),Z5015,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2088,(R (R Z5862 u62 62) u126 126),Z2088,Z2088⟩,⟨(R u87 Z2817 87),(R Z7162 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z616,(R Z4138 u78 78),Z616,Z616⟩,⟨(R u30 Z1520 30),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6216,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7377 u16 16),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3147 109),Z7447,(R u65 Z23 65)⟩,⟨Z750,Z4232,Z750,Z750⟩,⟨(R u30 Z1627 30),Z5241,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2311 45),Z6300,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z182,Z3455,Z182,Z182⟩,⟨Z1002,(R (R Z4644 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1861,(R Z5407 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2508 113),Z6676,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3682,Z353,Z353⟩,⟨(R u87 Z1229 87),(R (R Z4866 u62 62) u126 126),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2018,(R (R Z5759 u62 62) u126 126),Z2018,Z2018⟩,⟨(R (R Z2679 u84 84) u124 124),Z6872,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,⟨(R u27 Z1371 27),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6012,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7253,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3262 u95 95),Z7568,(R u1 Z41 1)⟩,⟨Z822,(R Z4296 u84 84),Z822,Z822⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5287,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2328 109),Z6388,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3505,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1072 87),(R (R Z4713 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1886,(R (R (R Z5501 u22 22) u62 62) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z383,Z3739,Z383,Z383⟩,⟨Z1286,(R Z4904 u78 78),Z1286,Z1286⟩,⟨Z2054,Z5798,Z2054,Z2054⟩,⟨Z2731,(R Z6927 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z556 107),Z4016,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1429 60),(R Z5119 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2216 43),(R Z6070 u95 95),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2880,(R Z7318 u16 16),Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z88,Z3322,(R Z7672 u64 64),Z88⟩,⟨Z883,Z4442,Z883,Z883⟩,⟨Z1772,(R Z5347 u84 84),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6456,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z285,Z3572,Z285,Z285⟩,⟨(R Z1142 u94 94),(R Z4755 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1950,(R (R Z5630 u62 62) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2557 113),Z6783,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z405,Z3797,Z405,Z405⟩,⟨(R u30 Z1314 30),(R Z4943 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨Z2783,(R Z7026 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z602,Z4092,Z602,Z602⟩,⟨(R u30 Z1473 30),(R Z5166 u78 78),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2239 107),(R Z6140 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2930 113),(R (R Z7354 u16 16) u95 95),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3394,Z7761,(R u65 Z130 65)⟩,⟨(R u27 Z944 27),Z4572,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u107 Z1818 107),(R Z5384 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2481,Z6560,Z2481,Z2481⟩⟩,⟨⟨Z328,Z3620,Z328,Z328⟩,⟨(R (R u87 Z1195 87) u95 95),(R Z4792 u84 84),(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z1981,(R (R Z5723 u62 62) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,Z3842,Z471,Z471⟩,⟨Z1337,Z5032,Z1337,Z1337⟩,⟨Z2092,Z5956,Z2092,Z2092⟩,⟨Z2821,(R (R Z7180 u16 16) u95 95),Z2821,Z2821⟩⟩,⟨⟨(R u45 Z628 45),(R Z4152 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u107 Z2273 107),(R Z6248 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7386 u16 16),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,Z7502,(R u65 Z27 65)⟩,⟨(R Z773 u95 95),(R (R Z4246 u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1668,Z5258,Z1668,Z1668⟩,⟨(R u109 Z2315 109),Z6328,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3464,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1006,(R (R Z4668 u62 62) u126 126),Z1006,Z1006⟩,⟨Z1867,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1867,Z1867⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z363,Z3707,Z363,Z363⟩,⟨(R u87 Z1236 87),Z4872,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2032,Z5770,Z2032,Z2032⟩,⟨(R u49 Z2688 49),Z6879,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z509,Z3885,Z509,Z509⟩,⟨Z1413,(R (R Z5078 u78 78) u84 84),Z1413,Z1413⟩,⟨Z2176,(R Z6028 u64 64),Z2176,Z2176⟩,⟨Z2867,Z7280,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3300,Z7633,(R u1 Z45 1)⟩,⟨(R Z826 u78 78),(R (R (R Z4306 u62 62) u84 84) u126 126),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5299,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2333 45),Z6408,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1083 87),(R (R Z4731 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1890,Z5602,Z1890,Z1890⟩,⟨(R u49 Z2529 49),Z6754,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z392,Z3759,Z392,Z392⟩,⟨(R Z1301 u91 91),(R Z4911 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2058,(R (R Z5809 u62 62) u126 126),Z2058,Z2058⟩,⟨(R Z2757 u22 22),Z6954,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z579,(R (R Z4041 u62 62) u126 126),Z579,Z579⟩,⟨(R u60 Z1433 60),(R Z5142 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2226 107),Z6084,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,(R (R Z7324 u16 16) u95 95),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3327,Z7680,(R u1 Z100 1)⟩,⟨Z907,(R (R Z4464 u62 62) u126 126),Z907,Z907⟩,⟨Z1776,(R Z5365 u84 84),Z1776,Z1776⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6480,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3579,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(R Z4763 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1961,Z5638,Z1961,Z1961⟩,⟨(R u49 Z2576 49),Z6794,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3811,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1318 30),(R Z4951 u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2080,(R (R Z5845 u62 62) u126 126),Z2080,Z2080⟩,⟨Z2790,(R Z7056 u16 16),Z2790,Z2790⟩⟩,⟨⟨Z607,Z4108,Z607,Z607⟩,⟨Z1509,(R Z5172 u78 78),Z1509,Z1509⟩,⟨(R u43 Z2244 43),Z6160,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R Z7359 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z152,Z3412,(R Z7798 u95 95),Z152⟩,⟨Z990,(R (R Z4584 u62 62) u126 126),Z990,Z990⟩,⟨Z1833,(R Z5391 u84 84),Z1833,Z1833⟩,⟨Z2485,(R Z6608 u95 95),Z2485,Z2485⟩⟩,⟨⟨Z333,Z3641,Z333,Z333⟩,⟨(R (R u87 Z1199 87) u95 95),(R (R (R Z4797 u62 62) u84 84) u126 126),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z1987,(R (R Z5736 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u60 Z2639 60),Z6846,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z477,Z3854,Z477,Z477⟩,⟨Z1347,Z5043,Z1347,Z1347⟩,⟨Z2096,Z5972,Z2096,Z2096⟩,⟨(R u87 Z2828 87),(R Z7185 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4166 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1573 27),(R Z5199 u84 84),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2298 45),(R (R Z6264 u16 16) u95 95),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3067 60),Z7399,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36698 ok36698)
