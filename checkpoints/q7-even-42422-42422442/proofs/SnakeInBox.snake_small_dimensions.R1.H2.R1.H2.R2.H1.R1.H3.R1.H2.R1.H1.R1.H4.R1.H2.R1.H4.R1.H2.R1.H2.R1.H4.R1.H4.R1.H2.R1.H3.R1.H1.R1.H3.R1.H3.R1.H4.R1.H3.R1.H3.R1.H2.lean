import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s30801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 57349) (lf 57349)) (node (lf 8191210140077751713934) (lf 9372026936926361485336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 53331750363153) (lf 116009886548010) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 140747018207246) (lf 17114718443) (lf 17114718443))) (node (node (lf 9740205143286557491204) (lf 113262784528412) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 774706005379743774) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630359) (lf 122608700391472) (lf 1630359) (lf 1630359)) (node (lf 13872496543862660726840) (lf 1099005863165591656) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 43432789811215) (lf 113262784528460) (lf 43432789811215) (lf 43432789811215)) (node (lf 69823350956063) (lf 7822347334334842257472) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332555800657) (lf 140753461993582) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 1071986461069115440) (lf 3227913) (lf 3227913))) (node (node (lf 10182981046450943836164) (lf 8265069165716397735952) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 99135754527527676485877828) (lf 950340894631034892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1044923083876270092) (lf 15638257863) (lf 15638257863)) (lf 3473729))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 954857684640038940) (lf 303139) (lf 303139)) (node (lf 1080987069898670224) (lf 1004396186398179364) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129722499121) (lf 936830091722686484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13490069641) (lf 86866519154718) (lf 13490069641) (lf 13490069641)) (node (lf 15973466254) (lf 8265096195010743402526) (lf 15973466254) (lf 15973466254)) (node (lf 14564368537) (lf 950373882530496562) (lf 14564368537) (lf 14564368537)) (node (lf 17248919773) (lf 140748494602276) (lf 17248919773) (lf 17248919773))) (node (node (lf 113810124955783) (lf 1080987068958376032) (lf 113810124955783) (lf 113810124955783)) (node (lf 4362543153) (lf 954873077803089992) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 87970057420808) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 10268893319) (lf 954846689523630104) (lf 10268893319) (lf 10268893319)) (node (lf 1663051) (lf 1044957718492545036) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 765688905688498188) (lf 7449976939) (lf 7449976939)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 1080971122617221136) (lf 9463472261) (lf 9463472261)) (node (lf 161630826807302) (lf 1008916274136809500) (lf 161630826807302) (lf 161630826807302)) (node (lf 102762974726248130400632852) (lf 14965669926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 17181179942) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 1008900880973979692) (lf 13624270987) (lf 13624270987)) (node (lf 16443138197) (lf 9371846803936382615596) (lf 16443138197) (lf 16443138197)) (node (lf 1810643) (lf 17181597752) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 882798990016774186) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10035389090457605750796) (lf 864770297587531792) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 55531042086981) (lf 8855446074954330406990) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 1071931485487235080) (lf 1925283) (lf 1925283)) (lf 3195173)) (node (node (lf 10330573028832560971784) (lf 774702703892070424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1695823) (lf 116008006647822) (lf 1695823) (lf 1695823)) (node (lf 62129722712141) (lf 1098955282677366796) (lf 62129722712141) (lf 62129722712141)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 107212585238552) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1080980466318344220) (lf 1417261) (lf 1417261)) (node (lf 974919) (lf 122606955462698) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 114359947362360) (lf 16443547861) (lf 16443547861))) (node (node (lf 81000834017446539126980612) (lf 954870336271843392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 171531867521081) (lf 1080958476622889004) (lf 171531867521081) (lf 171531867521081)) (node (lf 6241820749) (lf 1062972121565462608) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1153051258388316202) (lf 3162371) (lf 3162371))) (node (node (lf 936836693155233932) (lf 8264916043329066860560) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 6912860231) (lf 116007603929096) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445)) (lf 3244337)) (node (node (lf 86871821664394) (lf 954846689524023320) (lf 86871821664394) (lf 86871821664394)) (node (lf 53331750412365) (lf 950357387842568212) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856929871) (lf 1153049057351761932) (lf 62129856929871) (lf 62129856929871)) (lf 3309923)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 106113677910161) (lf 900806791724777500) (lf 106113677910161) (lf 106113677910161)) (node (lf 132505178595529) (lf 14966587448) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040911055) (lf 9002947934765865107470) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907719) (lf 123158389325852) (lf 9731907719) (lf 9731907719)) (node (lf 95119165653132) (lf 7600923336363444011038) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510288981) (lf 127557509644336) (lf 6510288981) (lf 6510288981)) (node (lf 1007731) (lf 936838887815561252) (lf 1007731) (lf 1007731))) (node (node (lf 9731956875) (lf 139646433067043) (lf 9731956875) (lf 9731956875)) (node (lf 17114341567) (lf 9371873836529263165504) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 6272523563778688778248) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 140753863868464) (lf 3178765) (lf 3178765))) (node (node (lf 10268876933) (lf 954842293893496848) (lf 10268876933) (lf 10268876933)) (node (lf 128107132035271) (lf 950349690724188172) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755017) (lf 140748226920460) (lf 66527500755017) (lf 66527500755017)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1144008871808172060) (lf 1351843) (lf 1351843)) (node (lf 942163) (lf 950363985986175012) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 1153049057888632852) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1006739467) (lf 1080971123556745246) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446929) (lf 8855446048566051340318) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008925627771322520) (lf 140751649783858) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140754267570396) (lf 8707745998485074772004) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1187857) (lf 1144046259834699888) (lf 1187857) (lf 1187857)) (node (lf 17181450430) (lf 8855365006862502707272) (lf 17181450430) (lf 17181450430)) (node (lf 876579) (lf 140748226887688) (lf 876579) (lf 876579)) (node (lf 3375389) (lf 9003056050843736145988) (lf 3375389) (lf 3375389))) (node (node (lf 10671546503) (lf 1143997876691763224) (lf 10671546503) (lf 10671546503)) (node (lf 99740291179273090748661770) (lf 1098994316951322636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 7674611223571009454092) (lf 7181262891) (lf 7181262891)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 89620398440472) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 113254932774940) (lf 15637717129) (lf 15637717129)) (node (lf 8117540287063797563540) (lf 122608700391462) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011597586640) (lf 1062942981286101034) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1155085) (lf 94566053412899) (lf 1155085) (lf 1155085)) (node (lf 16376021140) (lf 94566053675052) (lf 16376021140) (lf 16376021140)) (node (lf 2056415) (lf 1004417078864248894) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 1098971775351783466) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88520417992845) (lf 954842291477118992) (lf 88520417992845) (lf 88520417992845)) (node (lf 97926681115943859833552900) (lf 9372026969911710318676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 140746615619592) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 720660063086346376) (lf 8855211858086892765208) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 100949364644900102929465358) (lf 1044957718626762766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 1071933684510556172) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 89620801110044) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 123153356161052) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777875) (lf 1004417077522071594) (lf 1777875) (lf 1777875)) (node (lf 8523817079) (lf 936853186835775550) (lf 8523817079) (lf 8523817079))) (node (node (lf 95117487743109) (lf 1080971125838446656) (lf 95117487743109) (lf 95117487743109)) (node (lf 1007679) (lf 7600959383852160712768) (lf 1007679) (lf 1007679)) (node (lf 1843421) (lf 1098994321514725456) (lf 1843421) (lf 1843421)) (node (lf 3227907) (lf 17180327984) (lf 3227907) (lf 3227907))) (node (node (lf 82814444134824463330082835) (lf 7379562399781945344016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15503794375) (lf 950367282642059272) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 666609713886167052) (lf 16443547845) (lf 16443547845)) (lf 3227955)) (node (node (lf 10551960965571011592206) (lf 7822347312344609701912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62127843434569) (lf 1004410478975811604) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 1153055654421626892) (lf 69826438324303) (lf 69826438324303)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 1008893184392282140) (lf 123705863905425) (lf 123705863905425)) (node (lf 132505178595473) (lf 122609506451536) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946281) (lf 936836693356052500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84122371432581) (lf 13087211548) (lf 84122371432581) (lf 84122371432581)) (node (lf 12819193999) (lf 864777997927317534) (lf 12819193999) (lf 12819193999)) (node (lf 6510288969) (lf 130856849883184) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 1153014974101405732) (lf 2056427) (lf 2056427))) (node (node (lf 113809185431687) (lf 1080977173353726030) (lf 113809185431687) (lf 113809185431687)) (node (lf 1564831) (lf 9371900858127027437632) (lf 1564831) (lf 1564831)) (node (lf 123709622460577) (lf 8707493781512778776584) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375377) (lf 936856480001851448) (lf 3375377) (lf 3375377))) (node (node (lf 1237015) (lf 9371954874934276915216) (lf 1237015) (lf 1237015)) (node (lf 128107668971721) (lf 1004396184787566604) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 7674584201973245181964) (lf 132506789404873) (lf 132506789404873)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 107212047613968) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069726666786) (lf 954868679756480540) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1990867) (lf 1044957720103157796) (lf 1990867) (lf 1990867)) (node (lf 132507192107217) (lf 90170691289124) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2885902347) (lf 864785697394393132) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333661712) (lf 7822284272944942678060) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 680011) (lf 114354779979832) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 1153049058962374692) (lf 2089087) (lf 2089087))) (node (node (lf 26939175854089) (lf 7084234350616960499728) (lf 26939175854089) (lf 26939175854089)) (node (lf 565315) (lf 954876376337989708) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 74770012225544) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 1153049061915164752) (lf 3522845) (lf 3522845))) (node (node (lf 13745439023113) (lf 711652309108768792) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336231399437) (lf 950340894765252622) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 1153014972490792972) (lf 15906726059) (lf 15906726059)) (lf 3539279))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 15570600072) (lf 8053686300) (lf 15570600072) (lf 15570600072)) (node (lf 729159) (lf 130856044576806) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 107762877497392) (lf 2007157) (lf 2007157))) (node (node (lf 42334217674763) (lf 900825489529700416) (lf 42334217674763) (lf 42334217674763)) (node (lf 12752142486) (lf 9371873825534146887724) (lf 12752142486) (lf 12752142486)) (node (lf 2056395) (lf 1062965523690389572) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 140748897321002) (lf 17249067201) (lf 17249067201))) (node (node (lf 114909770817679) (lf 1143993478645252112) (lf 114909770817679) (lf 114909770817679)) (node (lf 954873085387358340) (lf 950340894362599432) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 8707800026287440527368) (lf 7315693637) (lf 7315693637)) (lf 3260711)) (node (node (lf 972865490711134344) (lf 864774696439644184) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 113813078204559) (lf 140752454795278) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726061) (lf 8781532961585907662860) (lf 15906726061) (lf 15906726061)) (lf 3440993))) (node (node (node (lf 40133315338247) (lf 94562496643100) (lf 40133315338247) (lf 40133315338247)) (node (lf 3288703013) (lf 139646433427484) (lf 3288703013) (lf 3288703013)) (node (lf 1777815) (lf 1071972721200316458) (lf 1777815) (lf 1777815)) (node (lf 2089207) (lf 140750643003460) (lf 2089207) (lf 2089207))) (node (node (lf 94567664820362) (lf 1144021520621748288) (lf 94567664820362) (lf 94567664820362)) (node (lf 11585104751532353863706) (lf 900825486644019264) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 778319) (lf 1071984262045827155) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 140750642249776) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 8265006115321614434320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15503777927) (lf 1004417075240370184) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 738678309214519308) (lf 7449944167) (lf 7449944167)) (lf 3277113)) (node (node (lf 88521357615255) (lf 8265096191712208519192) (lf 88521357615255) (lf 88521357615255)) (node (lf 62127843434513) (lf 1062965520469164052) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735787) (lf 882793497424855054) (lf 140203907735787) (lf 140203907735787)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 864785690750451740) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 132506252353681) (lf 130856850292846) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913457) (lf 7674584206371291693076) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 110511187370117) (lf 774706001822973982) (lf 110511187370117) (lf 110511187370117)) (node (lf 12752076942) (lf 1080950779504328734) (lf 12752076942) (lf 12752076942)) (node (lf 5973286937) (lf 17181696048) (lf 5973286937) (lf 5973286937)) (node (lf 17249034477) (lf 1044925280483147812) (lf 17249034477) (lf 17249034477))) (node (node (lf 10671480971) (lf 1008922877850550356) (lf 10671480971) (lf 10671480971)) (node (lf 1581121) (lf 1080969471739166784) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 639585917098639368) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391763) (lf 140751447654456) (lf 3391763) (lf 3391763))) (node (node (lf 2080563219) (lf 864774695634042904) (lf 2080563219) (lf 2080563219)) (node (lf 8560226109437932765320) (lf 950367282910494732) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 1153011673955860492) (lf 16175145189) (lf 16175145189)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 900827137522073616) (lf 4630618117) (lf 4630618117)) (node (lf 1351813) (lf 1144019866924613660) (lf 1351813) (lf 1351813)) (node (lf 51132995510293) (lf 1071979317867429924) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419347177) (lf 140748495519780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476770955) (lf 954857684640038947) (lf 11476770955) (lf 11476770955)) (node (lf 1990835) (lf 9371810775139363586092) (lf 1990835) (lf 1990835)) (node (lf 614427) (lf 129756532932664) (lf 614427) (lf 614427)) (node (lf 14093884494345342271550) (lf 114354578391078) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 44531361882121) (lf 684626316250775568) (lf 44531361882121) (lf 44531361882121)) (node (lf 1613893) (lf 1080980466318344268) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 8781713156148537688168) (lf 3473695) (lf 3473695))) (node (node (lf 10330428896601853558792) (lf 711652312061558808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 100344827939109294114947140) (lf 950352989393338382) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 936825693676109836) (lf 16846250155) (lf 16846250155)) (lf 3473749))) (node (node (node (lf 1006706695) (lf 107212584878104) (lf 1006706695) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 1080977167783411740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 974931) (lf 116009885630506) (lf 974931) (lf 974931)) (node (lf 1675403390463279188) (lf 17181179952) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 42334217707533) (lf 107215269232704) (lf 42334217707533) (lf 42334217707533)) (node (lf 16510337174) (lf 9371900847131911159852) (lf 16510337174) (lf 16510337174)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 1153035865225297962) (lf 17248952513) (lf 17248952513))) (node (node (lf 114909770817673) (lf 711647914015047696) (lf 114909770817673) (lf 114909770817673)) (node (lf 1630279) (lf 116007603847176) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 237595) (lf 8855301930079440338968) (lf 237595) (lf 237595)) (node (lf 8781650092566125265038) (lf 950352989795991572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906676909) (lf 8781587004781436207116) (lf 15906676909) (lf 15906676909)) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 109962102112284) (lf 40133852209157) (lf 40133852209157)) (node (lf 3020201997) (lf 7600833264370896437278) (lf 3020201997) (lf 3020201997)) (node (lf 1827015) (lf 140751649718314) (lf 1827015) (lf 1827015)) (node (lf 66528306077753) (lf 1098992669026058320) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 17043571204107) (lf 1008916280780783688) (lf 17043571204107) (lf 17043571204107)) (node (lf 173727132516380) (lf 1008911876090331200) (lf 173727132516380) (lf 173727132516380)) (node (lf 1827023) (lf 1071986468652433516) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 140751447654448) (lf 3547567) (lf 3547567))) (node (node (lf 46731190509587) (lf 927820693310636048) (lf 46731190509587) (lf 46731190509587)) (node (lf 57729796874309) (lf 1071972718918615048) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 801728703997820940) (lf 7986798631) (lf 7986798631)) (lf 3277117)) (node (node (lf 8191075032088930599054) (lf 8855446045267516456984) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 62128917192781) (lf 140751649538068) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735759) (lf 7674584203072756809742) (lf 140203907735759) (lf 140203907735759)) (lf 3375473))))) (node (node (node (node (node (lf 90117) (lf 3178869) (lf 90117) (lf 90117)) (node (lf 88521357598865) (lf 1143997876692516888) (lf 88521357598865) (lf 88521357598865)) (node (lf 62127843385361) (lf 122606956314666) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 7674647253467540111374) (lf 16040943823) (lf 16040943823))) (node (node (lf 9740205143287027277830) (lf 116559171977244) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 9371720695450234617886) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023575) (lf 114354779979824) (lf 2023575) (lf 2023575)) (node (lf 13872496542763149099064) (lf 140753058922600) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 43432789794827) (lf 123158389325900) (lf 43432789794827) (lf 43432789794827)) (node (lf 8523341855) (lf 8265069192104676802624) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 140753462091886) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 1099008059235991600) (lf 3260681) (lf 3260681))) (node (node (lf 10268876947) (lf 8855364976076177129488) (lf 10268876947) (lf 10268876947)) (node (lf 99135164195684672269221896) (lf 116009215295500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1108016365787996358) (lf 1062937482385784844) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3506497))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 1008900880973791260) (lf 319523) (lf 319523)) (node (lf 8855446076609906933904) (lf 116009482977316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 8560226080294565445652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13490135177) (lf 107212987531294) (lf 13490135177) (lf 13490135177)) (node (lf 35737416605713) (lf 8855392005370522796062) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 1044951123972915250) (lf 15101272265) (lf 15101272265)) (node (lf 16443613405) (lf 936838887815708708) (lf 16443613405) (lf 16443613405))) (node (node (lf 13892706439) (lf 123158389522528) (lf 13892706439) (lf 13892706439)) (node (lf 1441187619047669808) (lf 1008916274136842312) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 87970057486344) (lf 876645) (lf 876645)) (node (lf 3473689) (lf 8707800059272789360708) (lf 3473689) (lf 3473689))) (node (node (lf 1253527) (lf 1008889885857382424) (lf 1253527) (lf 1253527)) (node (lf 5302231115) (lf 1062965519932293132) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 765688906225369100) (lf 7315742763) (lf 7315742763)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 107212048367632) (lf 10000343173) (lf 10000343173)) (node (lf 161635054706722) (lf 1080973869248479260) (lf 161635054706722) (lf 161635054706722)) (node (lf 119311307415701) (lf 116010422517798) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 93469226172458) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 16443023509) (lf 954857684640301100) (lf 16443023509) (lf 16443023509)) (node (lf 1810635) (lf 17181696056) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 936842186350526506) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10035389090457605750792) (lf 900799095143366672) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 46734412128261) (lf 1144027563506466894) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 140746615554056) (lf 1990851) (lf 1990851)) (lf 3227941)) (node (node (lf 88520954912905) (lf 7600833261072361553944) (lf 88520954912905) (lf 88520954912905)) (node (lf 61028197556295) (lf 122605076414478) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 140746883989516) (lf 62129722466349) (lf 62129722466349)) (lf 3539287))) (node (node (node (lf 2617434119) (lf 1143997876691820568) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 116556286296092) (lf 26941055131685) (lf 26941055131685)) (node (lf 581655) (lf 950363986388828202) (lf 581655) (lf 581655)) (node (lf 2007269) (lf 127554087092280) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098442) (lf 1008911880586788928) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 171531867463704) (lf 9372026947921477763116) (lf 171531867463704) (lf 171531867463704)) (node (lf 6241820701) (lf 1071972723750453328) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 107756703383600) (lf 3187075) (lf 3187075))) (node (node (lf 936836693155233928) (lf 8855211853688846254096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 5302181895) (lf 950357387037261832) (lf 5302181895) (lf 5302181895)) (node (lf 16443613413) (lf 1152999579327774732) (lf 16443613413) (lf 16443613413)) (lf 3309873)) (node (node (lf 1946329101) (lf 1080947480969445400) (lf 1946329101) (lf 1946329101)) (node (lf 62127843434573) (lf 116008409301012) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574823) (lf 9003074034455920082956) (lf 69826572574823) (lf 69826572574823)) (lf 3342691)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 123705863954577) (lf 86866519113756) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912858284177) (lf 114359947386960) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114718415) (lf 1153035863346249742) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268778631) (lf 131952334995484) (lf 10268778631) (lf 10268778631)) (node (lf 129753983303844) (lf 7822284265248361283614) (lf 129753983303844) (lf 129753983303844)) (node (lf 5973385289) (lf 127558314950704) (lf 5973385289) (lf 5973385289)) (node (lf 1007723) (lf 765702099828031524) (lf 1007723) (lf 1007723))) (node (node (lf 113809185431691) (lf 139651063988300) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 630578717843881992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195149) (lf 936846584397103154) (lf 3195149) (lf 3195149))) (node (node (lf 14295441557) (lf 9371900831738748370960) (lf 14295441557) (lf 14295441557)) (node (lf 128107132035269) (lf 1004392886252634124) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500738633) (lf 6272631652368769122316) (lf 66527500738633) (lf 66527500738633)) (lf 3260741))) (node (node (node (lf 1089541) (lf 107215269134371) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 900825483422728220) (lf 1400995) (lf 1400995)) (node (lf 679955) (lf 1004407181514620964) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 1153052356423565332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2885787659) (lf 107212987891742) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381414416) (lf 7379562415175108132908) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 761931) (lf 116011227922488) (lf 761931) (lf 761931)) (node (lf 140754267504860) (lf 8560226089090658467876) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 9346855575561) (lf 139651063988344) (lf 9346855575561) (lf 9346855575561)) (node (lf 140750441922720) (lf 8265096218100487585864) (lf 140750441922720) (lf 140750441922720)) (node (lf 106994141370981130044981282) (lf 738665108900970504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1153049061109858372) (lf 3391773) (lf 3391773))) (node (node (lf 1302679) (lf 6346391613663047041048) (lf 1302679) (lf 1302679)) (node (lf 15772278987) (lf 1099000914021089292) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 8560054939110678544396) (lf 16040960235) (lf 16040960235)) (lf 3440975))) (node (node (node (lf 11074117765) (lf 83567380234264) (lf 11074117765) (lf 11074117765)) (node (lf 1343624) (lf 116553870311452) (lf 1343624) (lf 1343624)) (node (lf 9003002018649834406036) (lf 122609505796134) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 140748898172970) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 1144008871808172067) (lf 15944059559947) (lf 15944059559947)) (node (lf 134152365310100) (lf 1144008871808434220) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728715) (lf 1098994320306765886) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 140748897255466) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 114908697059469) (lf 1008885487810871312) (lf 114908697059469) (lf 114908697059469)) (node (lf 125908377215173) (lf 1144030862041350228) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 7674701293364533772296) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 7969714099905612644488) (lf 774702706844860440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 100949364644900102929432590) (lf 1062965520066510862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148748914294828) (lf 140746884055052) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3318163))) (node (node (node (lf 891795199122014343) (lf 107212987154460) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 3020251173) (lf 1144037459110920220) (lf 3020251173) (lf 3020251173)) (node (lf 1827033) (lf 1044951123436044330) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 936856485370658884) (lf 17114783987) (lf 17114783987))) (node (node (lf 774698310208405636) (lf 105564055994432) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 417835) (lf 7822320312737077985344) (lf 417835) (lf 417835)) (node (lf 1810645) (lf 140751447679056) (lf 1810645) (lf 1810645)) (node (lf 3252619) (lf 936853181466918960) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 864770298393133072) (lf 10403094675) (lf 10403094675)) (node (lf 13490512007) (lf 936823494854443016) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 7674512144379207122956) (lf 16443547813) (lf 16443547813)) (lf 3309875)) (node (node (lf 10551960982613777399830) (lf 8855364980474223640600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535523123217) (lf 950373880517230612) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 7674512145478718750734) (lf 69826438291535) (lf 69826438291535)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1080950779503951900) (lf 123708011454617) (lf 123708011454617)) (node (lf 132506252353737) (lf 127554087092307) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 1071944682177413140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731907717) (lf 139648916504604) (lf 9731907717) (lf 9731907717)) (node (lf 16040583339) (lf 9371810767442782191646) (lf 16040583339) (lf 16040583339)) (node (lf 8120967257) (lf 134154579509296) (lf 8120967257) (lf 8120967257)) (node (lf 17114816755) (lf 90163711967268) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671497359) (lf 113262784872526) (lf 10671497359) (lf 10671497359)) (node (lf 2089151) (lf 8855446067257749012544) (lf 2089151) (lf 2089151)) (node (lf 141302345441441) (lf 8781280757807751200776) (lf 141302345441441) (lf 141302345441441)) (node (lf 3457297) (lf 1062957271447273528) (lf 3457297) (lf 3457297))) (node (node (lf 1677910035) (lf 1143993478646005776) (lf 1677910035) (lf 1677910035)) (node (lf 128107132035209) (lf 116007872364556) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 8560027917512914272268) (lf 16175145191) (lf 16175145191)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 774698303698001936) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1008911876090232860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728659) (lf 1062965521542905892) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 882795697656070180) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5033517067) (lf 864785690951942188) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 1007699) (lf 116012436029496) (lf 1007699) (lf 1007699)) (node (lf 14093884496544902529118) (lf 1153051257985663012) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 44531361898505) (lf 7600743184681767469072) (lf 44531361898505) (lf 44531361898505)) (node (lf 1614019) (lf 1008919572671742028) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 936823494652772360) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 8781713142954398154832) (lf 3359007) (lf 3359007))) (node (node (lf 31337759301653) (lf 7600770210677578252312) (lf 31337759301653) (lf 31337759301653)) (node (lf 44535388872717) (lf 116009215311886) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846282987) (lf 76969572433932) (lf 16846282987) (lf 16846282987)) (lf 3375445))) (node (node (node (lf 13221798021) (lf 864774695835664408) (lf 13221798021) (lf 13221798021)) (node (lf 1900680) (lf 139646433067036) (lf 1900680) (lf 1900680)) (node (lf 974937) (lf 130856849883174) (lf 974937) (lf 974937)) (node (lf 66528306159701) (lf 114359947362352) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15944059559941) (lf 900825483422752832) (lf 15944059559941) (lf 15944059559941)) (node (lf 16510337202) (lf 8265096202707324796972) (lf 16510337202) (lf 16510337202)) (node (lf 1663131) (lf 1062972120760156228) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 1153025969620500522) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88520417976457) (lf 6346391609265000529936) (lf 88520417976457) (lf 88520417976457)) (node (lf 1026930679425286276) (lf 1004384089891045384) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 8781587002582412951560) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 972865490711117960) (lf 7600923333064909127704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8781650092566125297862) (lf 116009215361044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177957) (lf 1153029266142167052) (lf 16175177957) (lf 16175177957)) (lf 3473761))) (node (node (node (lf 40133852209159) (lf 107213926793244) (lf 40133852209159) (lf 40133852209159)) (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728711) (lf 1071979318270083114) (lf 1728711) (lf 1728711)) (node (lf 2023655) (lf 1044949473497514064) (lf 2023655) (lf 2023655))) (node (node (lf 94567463469188) (lf 109964249628744) (lf 94567463469188) (lf 94567463469188)) (node (lf 532525) (lf 9371846814931498893376) (lf 532525) (lf 532525)) (node (lf 1040479) (lf 1071984269629177960) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 1044949469739221040) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 8855301925681393827856) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 1044957718224109576) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 87970325774348) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 88521357615247) (lf 8855392002071987912728) (lf 88521357615247) (lf 88521357615247)) (node (lf 53331750395977) (lf 1062972117538930708) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 936836692953399310) (lf 16175194347) (lf 16175194347)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 900814488306286620) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1080987069898670280) (lf 17181696160) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 765693303735009300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13490004101) (lf 864780749256523806) (lf 13490004101) (lf 13490004101)) (node (lf 15973466282) (lf 86869472280606) (lf 15973466282) (lf 15973466282)) (node (lf 8120901657) (lf 116010422566962) (lf 8120901657) (lf 8120901657)) (node (lf 16846332141) (lf 1062939679261065252) (lf 16846332141) (lf 16846332141))) (node (node (lf 113810124955787) (lf 1080980471888609364) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362592313) (lf 9372026958916594040896) (lf 4362592313) (lf 4362592313)) (node (lf 9445746397716005191840) (lf 7674485120582419595272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277077) (lf 1153029269497610302) (lf 3277077) (lf 3277077))) (node (node (lf 2080563207) (lf 900803493189877784) (lf 2080563207) (lf 2080563207)) (node (lf 8560262138234951729288) (lf 936825693877698572) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 765688905285812236) (lf 15638241481) (lf 15638241481)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 927848735286345744) (lf 2483200005) (lf 2483200005)) (node (lf 1876133) (lf 109956263641116) (lf 1876133) (lf 1876133)) (node (lf 64327135043605) (lf 140751649669156) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 10737811494) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624254603) (lf 954857684640227372) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 7822320301741961707564) (lf 16308920467) (lf 16308920467)) (node (lf 1007643) (lf 130856044576824) (lf 1007643) (lf 1007643)) (node (lf 115457101795695841518534718) (lf 17180262438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 44533509398541) (lf 9371630615761105649680) (lf 44533509398541) (lf 44533509398541)) (node (lf 46734412161093) (lf 116556286296140) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1153014972222357512) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 1153051262549065832) (lf 3490079) (lf 3490079))) (node (node (lf 10330573011789929414664) (lf 9371657641756916432920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 100344237589254090412032012) (lf 116008006582286) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 1044912086343614476) (lf 15772246187) (lf 15772246187)) (lf 3539285))) (node (node (node (lf 1543577607) (lf 927848735823216664) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 113257751363612) (lf 11611234443) (lf 11611234443)) (node (lf 679959) (lf 122606955397162) (lf 679959) (lf 679959)) (node (lf 1675405039932047444) (lf 936846589766008882) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 42334217805837) (lf 927847087293972544) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252682358934) (lf 8855446056262632734764) (lf 135252682358934) (lf 135252682358934)) (node (lf 6510321749) (lf 140751649931332) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 8707908131370195288106) (lf 17248821441) (lf 17248821441))) (node (node (lf 720655664502898824) (lf 9371657637358869921808) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 5302198343) (lf 122604673613832) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 1153055654153191432) (lf 15906709733) (lf 15906709733)) (lf 3326251)) (node (node (lf 253979) (lf 864774699392434200) (lf 253979) (lf 253979)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152620) (lf 9002947933666353479692) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162467))) (node (node (node (lf 40133852274697) (lf 109964249595932) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234853) (lf 7822194193255813709854) (lf 7315234853) (lf 7315234853)) (node (lf 2023647) (lf 14965735472) (lf 2023647) (lf 2023647)) (node (lf 13872496543863466164312) (lf 140751448309840) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 43431850270731) (lf 1080973874818842696) (lf 43431850270731) (lf 43431850270731)) (node (lf 1564735) (lf 1080969471202000960) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 1099008066416705644) (lf 2089183) (lf 2089183)) (node (lf 3383707) (lf 1062977062656868400) (lf 3383707) (lf 3383707))) (node (node (lf 15944596496389) (lf 1008885487811264528) (lf 15944596496389) (lf 15944596496389)) (node (lf 44535120437257) (lf 1071979315988381704) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 87970325921804) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 1008889887468552216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 53331750395921) (lf 116009483894820) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114734831) (lf 882783596853985294) (lf 17114734831) (lf 17114734831)) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3277173) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 774706000279355420) (lf 106113677910169) (lf 106113677910169)) (node (lf 62128917192721) (lf 14161281072) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 7674728318260832927758) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9740205143287027277828) (lf 116561319460892) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130303739125901) (lf 7379562407478526738462) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002143725928598) (lf 116012436029488) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2056315) (lf 1071986464424575084) (lf 2056315) (lf 2056315))) (node (node (lf 43432789794823) (lf 131954482479180) (lf 43432789794823) (lf 43432789794823)) (node (lf 1581247) (lf 8855365002464456196160) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 5239505895649074839560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293449) (lf 140753326932016) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 8265096187314162008080) (lf 117108257235091) (lf 117108257235091)) (node (lf 99135754527527676485877768) (lf 87970326241292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 1071944681640542220) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 1080958476085461020) (lf 352291) (lf 352291)) (node (lf 1080987069898621072) (lf 122606552743972) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992464) (lf 8781587009179482718228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7379382255801213173892) (lf 927848736225869854) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62126769446957) (lf 954849990474891294) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272217) (lf 1062965522482430002) (lf 15101272217) (lf 15101272217)) (node (lf 1153058959936815324) (lf 140748494667812) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 13892837519) (lf 1144037463741677664) (lf 13892837519) (lf 13892837519)) (node (lf 141300197744801) (lf 1080973869248512072) (lf 141300197744801) (lf 141300197744801)) (node (lf 876647) (lf 936836692550746120) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 8781587035567761784900) (lf 3490073) (lf 3490073))) (node (node (lf 10671546515) (lf 1080947480969052184) (lf 10671546515) (lf 10671546515)) (node (lf 7181279307) (lf 1071933684510777356) (lf 7181279307) (lf 7181279307)) (node (lf 7449960523) (lf 7010528436916257636364) (lf 7449960523) (lf 7449960523)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 1144021517400522768) (lf 11074084997) (lf 11074084997)) (node (lf 1324114368157466630) (lf 109959216431132) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 134704470204565) (lf 14160429094) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837136) (lf 93469226237994) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13624500363) (lf 1080958476085461027) (lf 13624500363) (lf 13624500363)) (node (lf 11946721428) (lf 1008900880974053420) (lf 11946721428) (lf 11946721428)) (node (lf 2056413) (lf 950367286265937982) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 1044928579018031146) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10035389090457605734408) (lf 79169937702928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97926681079912863791333380) (lf 1008922872817385556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 7674647250169005228040) (lf 1597603) (lf 1597603)) (lf 3260709)) (node (node (lf 119307817394325) (lf 7822194189957278826520) (lf 119307817394325) (lf 119307817394325)) (node (lf 100949364644900102929465414) (lf 1004407180038225934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148749317144620) (lf 936825693676175372) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359067))) (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 9597689991) (lf 9597689991)) (node (lf 3288703019) (lf 1144030862041055260) (lf 3288703019) (lf 3288703019)) (node (lf 974871) (lf 950367284923760682) (lf 974871) (lf 974871)) (node (lf 2007253) (lf 129753110380600) (lf 2007253) (lf 2007253))) (node (node (lf 81000834017453136398098436) (lf 1008913531800387648) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 516147) (lf 1144008871808794668) (lf 516147) (lf 516147)) (node (lf 6241755165) (lf 1071979320820219984) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 114354578456624) (lf 3195139) (lf 3195139))) (node (node (lf 936836693155217544) (lf 774698308798349328) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 98531217785703672605851654) (lf 116007603994632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 720657313635139596) (lf 15906676933) (lf 15906676933)) (lf 3326257)) (node (node (lf 10478164980977407000588) (lf 83570937397272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 44535523155985) (lf 950363984912433172) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856897103) (lf 1153051256375050252) (lf 62129856897103) (lf 62129856897103)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 927828389891653660) (lf 123708011454623) (lf 123708011454623)) (node (lf 132506252353743) (lf 116012436684880) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 738678309751390228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 110511187370119) (lf 131954482479132) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303820) (lf 8265006123018195828766) (lf 129753983303820) (lf 129753983303820)) (node (lf 8120901717) (lf 129756532932656) (lf 8120901717) (lf 8120901717)) (node (lf 2089211) (lf 7674611236765148987428) (lf 2089211) (lf 2089211))) (node (node (lf 87420906365063) (lf 954876383787122766) (lf 87420906365063) (lf 87420906365063)) (node (lf 17114341567) (lf 8855392024062220468288) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 630578718380752904) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244301) (lf 1153025970157371442) (lf 3244301) (lf 3244301))) (node (node (lf 14295408773) (lf 8855446040869469945872) (lf 14295408773) (lf 14295408773)) (node (lf 114912455598217) (lf 122604942049292) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 738667307924226060) (lf 66528037642313) (lf 66528037642313)) (lf 3293509))) (node (node (node (lf 872488965) (lf 878285499884830736) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 105558217064476) (lf 1466531) (lf 1466531)) (node (lf 1745107) (lf 950373881590972452) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 90170691207204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033271307) (lf 1144021518340046878) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667154988) (lf 864785691555921964) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1007709) (lf 122608297689144) (lf 1007709) (lf 1007709)) (node (lf 137455329968348) (lf 8707800041680603316260) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 26939175854093) (lf 684626310076760080) (lf 26939175854093) (lf 26939175854093)) (node (lf 17181450400) (lf 9371900862525073948744) (lf 17181450400) (lf 17181450400)) (node (lf 1892581) (lf 7674584199774221926408) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 8707908152260916215888) (lf 3440925) (lf 3440925))) (node (node (lf 1237127) (lf 7084261376612771282968) (lf 1237127) (lf 1237127)) (node (lf 13893197963) (lf 140751649472524) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707628891700623392780) (lf 16846266603) (lf 16846266603)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 107212584484888) (lf 13221601413) (lf 13221601413)) (node (lf 1900708) (lf 123151745384476) (lf 1900708) (lf 1900708)) (node (lf 9002984002601856041108) (lf 127558314950694) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 10737877040) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740957888523) (lf 1144021519279570988) (lf 24740957888523) (lf 24740957888523)) (node (lf 134152365310100) (lf 7822347323339725979692) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056403) (lf 140752455188542) (lf 2056403) (lf 2056403)) (node (lf 17249067249) (lf 1153019372550635562) (lf 17249067249) (lf 17249067249))) (node (node (lf 88520417992841) (lf 1080943082922541072) (lf 88520417992841) (lf 88520417992841)) (node (lf 117111478853765) (lf 1144046255204139120) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 7674728314962298044424) (lf 7047258181) (lf 7047258181)) (lf 3211559)) (node (node (lf 972865490711134356) (lf 9371720692151699734552) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100949364644899552838074382) (lf 1062972117136277518) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177963) (lf 7674728317161321299980) (lf 16175177963) (lf 16175177963)) (lf 3375457))) (node (node (node (lf 1122313) (lf 94560953065500) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 131949449314332) (lf 3020251149) (lf 3020251149)) (node (lf 1777863) (lf 1044957720505810986) (lf 1777863) (lf 1777863)) (node (lf 2023667) (lf 1044942876427747396) (lf 2023667) (lf 2023667))) (node (node (lf 79174300680324) (lf 107215269593152) (lf 79174300680324) (lf 79174300680324)) (node (lf 1007667) (lf 8265042170506912530496) (lf 1007667) (lf 1007667)) (node (lf 1826911) (lf 140751650029648) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 140750239547440) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 7600923328666862616592) (lf 12013707411) (lf 12013707411)) (node (lf 15503843527) (lf 950373879711924232) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 8707529812508821061644) (lf 15369543845) (lf 15369543845)) (lf 3178809)) (node (node (lf 10551960982613777399822) (lf 927825094175735832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62128917192783) (lf 1044951121959649300) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 738678309348737038) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 86869471903772) (lf 123708011454609) (lf 123708011454609)) (node (lf 123709085524113) (lf 127558315409512) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 1098966279941685268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 110510650499205) (lf 139651063988252) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 9371846796239801221150) (lf 16040419471) (lf 16040419471)) (node (lf 6510288921) (lf 134155384815664) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 882795691481890852) (lf 17114816747) (lf 17114816747))) (node (node (lf 113810124972175) (lf 1144027568137027662) (lf 113810124972175) (lf 113810124972175)) (node (lf 17114325151) (lf 1008911877701107776) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 1152998479547695112) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522833) (lf 1071964470836232248) (lf 3522833) (lf 3522833))) (node (node (lf 2080579607) (lf 711652306021744664) (lf 2080579607) (lf 2080579607)) (node (lf 8560262142083443769540) (lf 122604942131212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 8707601870102859120652) (lf 15638257865) (lf 15638257865)) (lf 3375433))) (node (node (node (lf 1409392645) (lf 864780748316999696) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1080969471201902620) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1744981) (lf 1062972118612672548) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 936838893184614436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9597722763) (lf 878307491996762156) (lf 9597722763) (lf 9597722763)) (node (lf 1378164161560985618) (lf 8855301941074556616748) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 679963) (lf 122609505796152) (lf 679963) (lf 679963)) (node (lf 14093884496544902398014) (lf 1153055656032239652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 44533509398543) (lf 7822104113566684741648) (lf 44533509398543) (lf 44533509398543)) (node (lf 1630403) (lf 1080977167783411788) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 765686706665242632) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 1153052360450097232) (lf 3408159) (lf 3408159))) (node (node (lf 31337759301641) (lf 7822131139562495524888) (lf 31337759301641) (lf 31337759301641)) (node (lf 59928820162573) (lf 122606285078542) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 855760899175481356) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 7231862348606289805445) (lf 878307490654584856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15570600072) (lf 954876376337989660) (lf 15570600072) (lf 15570600072)) (node (lf 729111) (lf 17181597734) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 129753110380592) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 24740957921293) (lf 900827140743299136) (lf 24740957921293) (lf 24740957921293)) (node (lf 135252682358934) (lf 8855392013067104190508) (lf 135252682358934) (lf 135252682358934)) (node (lf 2056347) (lf 1071972722945146948) (lf 2056347) (lf 2056347)) (node (lf 141304358772929) (lf 1153029268155433002) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 114908697043081) (lf 7084261372214724771856) (lf 114908697043081) (lf 114908697043081)) (node (lf 8412670170696942895236) (lf 116009215262728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 9002947931467330224136) (lf 7852564549) (lf 7852564549)) (lf 3195179)) (node (node (lf 1269787) (lf 7822284261949826400280) (lf 1269787) (lf 1269787)) (node (lf 8191291231262545068174) (lf 950349691261059092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823917) (lf 8560226075896518934540) (lf 132507057823917) (lf 132507057823917)) (lf 3490145))) (node (node (node (lf 13745036271621) (lf 105564055535644) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288702989) (lf 7379472335485979164702) (lf 3288702989) (lf 3288702989)) (node (lf 2023635) (lf 1098994318964588586) (lf 2023635) (lf 2023635)) (node (lf 66528440393785) (lf 1062963872007028816) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 94567664820356) (lf 927851487487967304) (lf 94567664820356) (lf 94567664820356)) (node (lf 532509) (lf 927847081589702720) (lf 532509) (lf 532509)) (node (lf 778271) (lf 1099005867393450088) (lf 778271) (lf 778271)) (node (lf 3449251) (lf 1062963868517138480) (lf 3449251) (lf 3449251))) (node (node (lf 15944596496403) (lf 864770301345923088) (lf 15944596496403) (lf 15944596496403)) (node (lf 40136939708425) (lf 1062965519663857672) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 765699906978791436) (lf 7449927751) (lf 7449927751)) (lf 3178813)) (node (node (lf 105014166282395) (lf 954846691940007960) (lf 105014166282395) (lf 105014166282395)) (node (lf 62127843418185) (lf 1071972719723921428) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1098966279539032078) (lf 140203907735783) (lf 140203907735783)) (lf 3162479)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 94563100622876) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1008921229322158224) (lf 122606552662052) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722695761) (lf 936830091722620948) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268844169) (lf 878307491057238046) (lf 10268844169) (lf 10268844169)) (node (lf 15973302414) (lf 1144001175227039774) (lf 15973302414) (lf 15973302414)) (node (lf 15101272277) (lf 950363986925699122) (lf 15101272277) (lf 15101272277)) (node (lf 17248985325) (lf 1071946878650023972) (lf 17248985325) (lf 17248985325))) (node (node (lf 13892706443) (lf 116561319755860) (lf 13892706443) (lf 13892706443)) (node (lf 4362592305) (lf 1144019866925072448) (lf 4362592305) (lf 4362592305)) (node (lf 9445746397716005126304) (lf 1152999579059339272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375385) (lf 8560226103384309628990) (lf 3375385) (lf 3375385))) (node (node (lf 10268893331) (lf 83567984214040) (lf 10268893331) (lf 10268893331)) (node (lf 8560262142083443769480) (lf 950373879980359692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175145161) (lf 76969035481100) (lf 16175145161) (lf 16175145161)) (lf 3244363))) (node (node (node (lf 4630683653) (lf 954852740864573456) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 927851479636181020) (lf 11611185285) (lf 11611185285)) (node (lf 102762974726248130400632900) (lf 140752454975524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 10737877030) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403045515) (lf 1008900880973791267) (lf 10403045515) (lf 10403045515)) (node (lf 12013838485) (lf 8265042159511796252716) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608356753915930) (lf 130856849883192) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358985975) (lf 140751447654438) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 44533509398537) (lf 711647907975233552) (lf 44533509398537) (lf 44533509398537)) (node (lf 55530505183301) (lf 1144030862041055308) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 936823494652854280) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 1153052362060709992) (lf 3522847) (lf 3522847))) (node (node (lf 10330573028832560988180) (lf 7084324427007554584600) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344827939109294114947084) (lf 122605076348942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1062926485121531916) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 954870333587488792) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 1144027563506122780) (lf 15772000427) (lf 15772000427)) (node (lf 778311) (lf 950357389318963242) (lf 778311) (lf 778311)) (node (lf 16443662549) (lf 104464342564920) (lf 16443662549) (lf 16443662549))) (node (node (lf 80999653353768227677749252) (lf 927848738507571264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524816023577) (lf 1008900882584829996) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 1044951125986181200) (lf 6510321741) (lf 6510321741)) (node (lf 141303419248833) (lf 1153049059365027882) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7674566190327676371080) (lf 7084324422609508073488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 6912811079) (lf 950352988990685192) (lf 6912811079) (lf 6912811079)) (node (lf 16443580645) (lf 720654015100207116) (lf 16443580645) (lf 16443580645)) (lf 3178801)) (node (node (lf 10671579283) (lf 9371810764144247308312) (lf 10671579283) (lf 10671579283)) (node (lf 1712209) (lf 116008409235476) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1153035863212032012) (lf 1957999) (lf 1957999)) (lf 3228003))) (node (node (node (lf 9739988966106397196292) (lf 10939367452) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403915789) (lf 8264916051025648255006) (lf 59926403915789) (lf 59926403915789)) (node (lf 1826967) (lf 122608297689136) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164280) (lf 1062977066146562152) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 17043571204103) (lf 109964249989192) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362592287) (lf 105561169952832) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 140753327775852) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 1071984262045827120) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 1080943082922934288) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729259970569) (lf 1099000913752653832) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 882793497290637324) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 9371954879332323426328) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 62127843418129) (lf 122606553661476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 936826793187737614) (lf 16175194319) (lf 16175194319)) (lf 3457393))))) (node (node (node (node (node (lf 90119) (lf 3342709) (lf 90119) (lf 90119)) (node (lf 123705863954585) (lf 864777994168942620) (lf 123705863954585) (lf 123705863954585)) (node (lf 123709085573321) (lf 14966587440) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718439) (lf 8560226076996030562318) (lf 17114718439) (lf 17114718439))) (node (node (lf 84122371432583) (lf 123156241842204) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 864777994974527518) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 122609505796144) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 140753461575790) (lf 1040507) (lf 1040507))) (node (node (lf 87420906365067) (lf 13087211596) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953575583) (lf 927847084408291392) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 720652915320127496) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 140753461166128) (lf 3326217) (lf 3326217))) (node (node (lf 14295408787) (lf 8855391997673941401616) (lf 14295408787) (lf 14295408787)) (node (lf 99135754527527676485861384) (lf 122606285062156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 1098966279404814348) (lf 66528037642343) (lf 66528037642343)) (lf 3195205))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 94566053412892) (lf 417827) (lf 417827)) (node (lf 696403) (lf 122606552809508) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 1153035863748902932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1138699) (lf 954870333990141982) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 9371900839435329765406) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564270233) (lf 1071972721737187378) (lf 14564270233) (lf 14564270233)) (node (lf 140754267570412) (lf 7674728330355460833316) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7600770206283894702214) (lf 131954482544752) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953567392) (lf 8265069196502723313736) (lf 12953567392) (lf 12953567392)) (node (lf 942187) (lf 1098966279136378888) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 1153035866970128452) (lf 3522841) (lf 3522841))) (node (node (lf 1237139) (lf 83570937004056) (lf 1237139) (lf 1237139)) (node (lf 5167996939) (lf 1071979316256817164) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 7231889365801174908940) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 83565232750616) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368157466630) (lf 1144024264971190300) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 9003002018649834406084) (lf 14965735462) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731804368) (lf 936842191719497770) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7453250302387237781643) (lf 1080958476085649452) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16376021156) (lf 1080958476085723180) (lf 16376021156) (lf 16376021156)) (node (lf 1810587) (lf 950373883335802942) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 1062942977795948586) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 79724190736521) (lf 927820693310242832) (lf 79724190736521) (lf 79724190736521)) (node (lf 97926681115941660810297348) (lf 9371954912317672259668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 936823494652919816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 119307817394313) (lf 8264916047727113371672) (lf 119307817394313) (lf 119307817394313)) (node (lf 100948774286038799349235726) (lf 1004417075643023374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 1062926485121597452) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 1144021517937393688) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 1080987063388209180) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038938879508502) (lf 1004410480452206634) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023543) (lf 17181179960) (lf 2023543) (lf 2023543))) (node (node (lf 95117487743115) (lf 1080969474624847936) (lf 95117487743115) (lf 95117487743115)) (node (lf 516139) (lf 900825483691229248) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 1098992666072997968) (lf 15101305045) (lf 15101305045)) (node (lf 3219847) (lf 129749620293680) (lf 3219847) (lf 3219847))) (node (node (lf 1204243) (lf 9371720687753653223440) (lf 1204243) (lf 1204243)) (node (lf 13893181639) (lf 1004407179635572744) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 6272559594774731063308) (lf 15906676901) (lf 15906676901)) (lf 3195187)) (node (node (lf 1302559) (lf 1143997876692156440) (lf 1302559) (lf 1302559)) (node (lf 53331750412361) (lf 950367283447365652) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 1153052355886694412) (lf 69826572574799) (lf 69826572574799)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 954849988058529820) (lf 106113677861009) (lf 106113677861009)) (node (lf 123709085573265) (lf 114359947485264) (lf 123709085573265) (lf 123709085573265)) (node (lf 1974385) (lf 882793497827508244) (lf 1974385) (lf 1974385))) (node (node (lf 13490004103) (lf 10939727900) (lf 13490004103) (lf 13490004103)) (node (lf 129753983254668) (lf 8855301933377975222302) (lf 129753983254668) (lf 129753983254668)) (node (lf 5973385241) (lf 129757338239024) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 8707628904894762926116) (lf 2056435) (lf 2056435))) (node (node (lf 9731956871) (lf 1008919579315667022) (lf 9731956871) (lf 9731956871)) (node (lf 140200686117023) (lf 954868682172563520) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345441489) (lf 7674476113383164837896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293453) (lf 140750239547448) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 1008885489422041104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128106595131529) (lf 950352989259120652) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 738667308461096972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 89619861569552) (lf 1409359877) (lf 1409359877)) (node (lf 1315075282931302404) (lf 927847081589604380) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1728707) (lf 1004417077119418404) (lf 1728707) (lf 1728707)) (node (lf 141303419363565) (lf 765702107344224292) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2885804043) (lf 864785690750451747) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660481040) (lf 7600923344060025405484) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 761883) (lf 116011630624824) (lf 761883) (lf 761883)) (node (lf 140753864851676) (lf 1153035864822644772) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 44531361898509) (lf 6346364587667236257808) (lf 44531361898509) (lf 44531361898509)) (node (lf 1597507) (lf 8855446071655795523656) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 8707601867903835865096) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 8781695128555888640080) (lf 3473693) (lf 3473693))) (node (node (lf 1253401) (lf 7379409281792660979736) (lf 1253401) (lf 1253401)) (node (lf 1053955576127045770) (lf 140752454778892) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 9002776796880513089548) (lf 15906726091) (lf 15906726091)) (lf 3490127))) (node (node (node (lf 11074183301) (lf 864774695634100248) (lf 11074183301) (lf 11074183301)) (node (lf 15570600072) (lf 131948912148508) (lf 15570600072) (lf 15570600072)) (node (lf 9003002017000365523092) (lf 129757338239014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 104464342564912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932939) (lf 900825483422728227) (lf 42333143932939) (lf 42333143932939)) (node (lf 16375906452) (lf 8265069181109560524844) (lf 16375906452) (lf 16375906452)) (node (lf 1728667) (lf 950373883738456132) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 1062942977796014122) (lf 17249067233) (lf 17249067233))) (node (node (lf 114908697059465) (lf 79172890492944) (lf 114908697059465) (lf 114908697059465)) (node (lf 1026937276696404162) (lf 1004380791356112904) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258149) (lf 8707745983091911983112) (lf 7047258149) (lf 7047258149)) (lf 3227943)) (node (node (lf 972861642219094152) (lf 7379562404179991855128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 131405666967695) (lf 1071979316391034894) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057873069) (lf 8707745985290935238668) (lf 132507057873069) (lf 132507057873069)) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 94568939094044) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315234859) (lf 1144046255204073500) (lf 7315234859) (lf 7315234859)) (node (lf 2023641) (lf 1062965521945559082) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 1071964474192019524) (lf 17114783975) (lf 17114783975))) (node (node (lf 774698310208405636) (lf 1144019869408149568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1007659) (lf 8855337980866691924032) (lf 1007659) (lf 1007659)) (node (lf 794719) (lf 1062977070374420584) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1062957271447273520) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 7822284257551779889168) (lf 12013756563) (lf 12013756563)) (node (lf 13893165191) (lf 936823495659749384) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 1153002877862707212) (lf 1892455) (lf 1892455)) (lf 3211577)) (node (node (lf 10551960982613777367054) (lf 9371873814539030609944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750412305) (lf 1044957719029415956) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503584177088541573198) (lf 87970460073998) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3244397)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 1144001175226662940) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 132505178546321) (lf 129757338665068) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856913489) (lf 140748226986004) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268778629) (lf 774706000279396382) (lf 10268778629) (lf 10268778629)) (node (lf 16040583311) (lf 954849988058906654) (lf 16040583311) (lf 16040583311)) (node (lf 8120901705) (lf 17181597744) (lf 8120901705) (lf 8120901705)) (node (lf 17249034485) (lf 936838887815643172) (lf 17249034485) (lf 17249034485))) (node (node (lf 13892722831) (lf 1008922875703066708) (lf 13892722831) (lf 13892722831)) (node (lf 17114325151) (lf 9371954901322555981888) (lf 17114325151) (lf 17114325151)) (node (lf 9445746397716005191888) (lf 720654014831771656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3358995) (lf 140750642249784) (lf 3358995) (lf 3358995))) (node (node (lf 1677910023) (lf 774702701744455704) (lf 1677910023) (lf 1677910023)) (node (lf 7969930299079227113608) (lf 882782498349154316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 9002749775282748817420) (lf 132506789388489) (lf 132506789388489)) (lf 3408201))) (node (node (node (lf 2483134469) (lf 878307490117713936) (lf 2483134469) (lf 2483134469)) (node (lf 1417381) (lf 105561169854492) (lf 1417381) (lf 1417381)) (node (lf 64327403610181) (lf 1071972720797663268) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363537) (lf 1062939682751217700) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403029131) (lf 94563100622883) (lf 10403029131) (lf 10403029131)) (node (lf 1466515) (lf 864785694508711980) (lf 1466515) (lf 1466515)) (node (lf 1007691) (lf 127557509644344) (lf 1007691) (lf 1007691)) (node (lf 14093884496544365527102) (lf 107756703318054) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26939175837705) (lf 8855121781696298680336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1663171) (lf 1008922871206674508) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7231889363602151653384) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 1153055658985029712) (lf 3440927) (lf 3440927))) (node (node (lf 31337759285257) (lf 8855148807692109463576) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928551661581) (lf 1004392886386851854) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 882782497342357516) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 1105927) (lf 900827138058944536) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008919572671741980) (lf 1400875) (lf 1400875)) (node (lf 680007) (lf 17181696038) (lf 680007) (lf 680007)) (node (lf 13724918087124272316500) (lf 130852622024752) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 42333143965709) (lf 105564055633984) (lf 42333143965709) (lf 42333143965709)) (node (lf 16510238870) (lf 954857687056285740) (lf 16510238870) (lf 16510238870)) (node (lf 9224371956932425629850) (lf 1098994320709419076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248952545) (lf 8707800044979138199594) (lf 17248952545) (lf 17248952545))) (node (node (lf 114909770817677) (lf 7822131135164449013776) (lf 114909770817677) (lf 114909770817677)) (node (lf 1026937276495052932) (lf 1004392885984198664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 1153035862943596552) (lf 7852564517) (lf 7852564517)) (lf 3260715)) (node (node (lf 2080612379) (lf 8265006119719660945432) (lf 2080612379) (lf 2080612379)) (node (lf 8781650092566125297806) (lf 116008409153556) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 8707800028486463782924) (lf 16175177901) (lf 16175177901)) (lf 3514795))) (node (node (node (lf 40133315338245) (lf 107215269134364) (lf 40133315338245) (lf 40133315338245)) (node (lf 7315267629) (lf 774706002426953758) (lf 7315267629) (lf 7315267629)) (node (lf 1728663) (lf 1099000916034355242) (lf 1728663) (lf 1728663)) (node (lf 66528440295481) (lf 1071971071261786192) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 954873085252239432) (lf 1171471) (lf 1171471)) (node (lf 368669) (lf 954868679756578880) (lf 368669) (lf 368669)) (node (lf 1843423) (lf 1071986467847127148) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 1071971067906097200) (lf 3514795) (lf 3514795))) (node (node (lf 46730922074131) (lf 9371810759746200797200) (lf 46730922074131) (lf 46730922074131)) (node (lf 57729259986953) (lf 1062972116733624328) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 87970325856268) (lf 7449927719) (lf 7449927719)) (lf 3244349)) (node (node (lf 105014166282383) (lf 9371900836136794882072) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535388905489) (lf 1098994317488193556) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194343) (lf 140748226936846) (lf 16175194343) (lf 16175194343)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 1008911880453030032) (lf 927836086473162780) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1080978823360086160) (lf 950352990869733412) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129722695729) (lf 1062930883168043028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 110511187435657) (lf 900827138461597726) (lf 110511187435657) (lf 110511187435657)) (node (lf 130854635782286) (lf 7822347315643144585246) (lf 130854635782286) (lf 130854635782286)) (node (lf 14564368585) (lf 1004410480989077554) (lf 14564368585) (lf 14564368585)) (node (lf 17248985309) (lf 1098968476816900132) (lf 17248985309) (lf 17248985309))) (node (node (lf 10671480967) (lf 1144030866671910996) (lf 10671480967) (lf 10671480967)) (node (lf 35738356228145) (lf 927851479636213832) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397715736690848) (lf 7674512142180183867400) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408153) (lf 8707800055974254477374) (lf 3408153) (lf 3408153))) (node (node (lf 10671562903) (lf 927825091356753944) (lf 10671562903) (lf 10671562903)) (node (lf 8560262142083443753096) (lf 1004417075508805644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461640) (lf 855760899175399436) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342667))) (node (node (node (lf 4630814725) (lf 954870333050617872) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 954873077803057180) (lf 15369347237) (lf 15369347237)) (node (lf 102762089264516544363790356) (lf 116009885581350) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 114359947362342) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11476787339) (lf 1008900885470511148) (lf 11476787339) (lf 11476787339)) (node (lf 16443138213) (lf 900814491527741484) (lf 16443138213) (lf 16443138213)) (node (lf 1827037) (lf 134154579509304) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 93462246850602) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10035389073414974177288) (lf 774698303697944592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 42336097181701) (lf 1080987063388209228) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 1062924286098276360) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1153052362329145452) (lf 3178789) (lf 3178789))) (node (node (lf 10330573028832560988168) (lf 7379472332187444281368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100344827939109294114897932) (lf 950357387439915022) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 1071933684510490636) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 1053936882281627786) (lf 1008922871206674460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 778263) (lf 116009885696042) (lf 778263) (lf 778263)) (node (lf 2007283) (lf 107762877497400) (lf 2007283) (lf 2007283))) (node (node (lf 81000833945388945089052676) (lf 954868685058244672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 171528109367320) (lf 9371954890327439704108) (lf 171528109367320) (lf 171528109367320)) (node (lf 6510321693) (lf 1062965524495695952) (lf 6510321693) (lf 6510321693)) (node (lf 1157564758318907584) (lf 9003074050948594499626) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 936828446616682632) (lf 7822194185559232315408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4899528711) (lf 1004396184519131144) (lf 4899528711) (lf 4899528711)) (node (lf 15638241477) (lf 639588116121894924) (lf 15638241477) (lf 15638241477)) (lf 3211569)) (node (node (lf 10671579275) (lf 927825091357147160) (lf 10671579275) (lf 10671579275)) (node (lf 44535523156041) (lf 122605479002132) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826572574827) (lf 8707908114877520871436) (lf 69826572574827) (lf 69826572574827)) (lf 3260771))) (node (node (node (lf 9740205138888510980100) (lf 13086851100) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234829) (lf 8855211861385427648542) (lf 7315234829) (lf 7315234829)) (node (lf 2023623) (lf 116011630624816) (lf 2023623) (lf 2023623)) (node (lf 13872496543863466033208) (lf 1071984265401319528) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 43431850270727) (lf 1144024269602144328) (lf 43431850270727) (lf 43431850270727)) (node (lf 8523358271) (lf 1144019866924712000) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 140753327874156) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 140753058463792) (lf 3211529) (lf 3211529))) (node (node (lf 46731190509573) (lf 7822347307946563190800) (lf 46731190509573) (lf 46731190509573)) (node (lf 57729796874249) (lf 1004380791624548364) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 936836692819181580) (lf 16577798375) (lf 16577798375)) (lf 3440961)) (node (node (lf 8191210140627843072142) (lf 1080947481506611224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 62128917192777) (lf 14966587430) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485263) (lf 1062927584633159694) (lf 140203773485263) (lf 140203773485263)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c40b86fc9a5b19c43624753809203ca392c25d0a8d1b9e3eb8724848702e4075422f9a6634f4117873f102e1d4c3a580631a5a08847e18243048234e429286e69a7b34f403182711a5935462d880b9050a097a3bbc2ab0eab3ec43a047438aee3d2207ac0c309ad03c6078801101e914863bb874286af169c7d1422f80c634b4110822e848b01841108357048a148429282311a963e8a1abc2210e961d3440b88190e7e1d5411885231f4508be1188807045e154c6aa83571aa13e0e236846f1f051de63fb87789f5b1a343544fa3815e09627bbc4e708953d2611082428b9316842e44d4d9e8603ca6a5cf990e7d1e363e5878c9a8b1d3c39f4d1f86d20e7268dc6110ee91fae30887ea96df0dac0144b6b866210ec1a343578ac6018c696802b007e00ec6a68d1f066611141ab48078442155c11847758b4217123b6c0a9025a0372385c55b049d1bd6110822e8de7153c7a046e380a23dda2bdc6f3100d149e02b802880c73d2469c806305d63512031cd471a7a0c8411b80630a4e3d246998d391f8234f411c82bd1a3e15ec6a885a30dea1b8c3ae877505563e8c17c457b84a615842bd85ab0c5a1bee11b85da8af708dc0318d470a4e3d246998d391f8234f46a985a70af61bd4371875d0eea0aac0948239057a347c0758fb88deb08943a58753048a1b9e00382588af70c8469e457990321c2a031cd330aee354c7a48d391f5a34cc2bb8d530a4a3d2469c82251f8209643aa86e70e9a09040308d1b052e352c6998f491a7208947e0852504b21d54373874d0482018c03087530dc61db43ae86f50aee15e42bd82530b0a351c69e8b6f16d60c7c15682ab05c20b7c24d84670f7a1bec38887f9027e032431285bf05191bd669985771aa614947a48d39044a3f0437a82591f5b0b9c0578fad1a951bd669e8d47064234cc2bb8d530af215ec7a48d39044a3f045b78b6b0ea61d5437186e70eda1d3417082df0482126c03184670f7e1bd44118d2505ce0bbc6ab86b71a961b041928ab89f4704a40f180eb1a1d149e7d180111a663f0469e8d4706423ebc3a986e30eba0aac09485270aee354c7de8d1b025a03d46874fbd9e923f3469c45279a7a351c7e28d4506423d247e08faf0ea61b8c3ba82bd1a3e149c6998d391f1a346c05a8fb89f5f149c0538f491a6634e41128fc104b20b9c29285a71a963e347d745279f8a351405380111e9234e41128fc10e961d3437186e710061d5412c85230a4e168c6a88567057a0afc68f8d551f7a19627e2cf4905d634e27d1c0a71e9234cc69c82251f823f147e78d51051a168c05a82591f46346a7e7cfc5014e3d246998d39044a0a1c68782431e9234e41128fc11a7a1d2c3a686e30dce1d743aa825905ce169c6a58d53052e351c68d83211f953f160538f491a6634e41128fc11a7a14942bb82591aa61d4c3718d470eba0c841558fc51aa20a1c687812d1a363f3614b82e71a953f167a48d39044a3f04053852504b234cc3aa86e70e9a16fc14680b51a36018412046e18dc200327a4cd3d1a8e0c847e2875d1e923f0469e80b9017e343c68d8fcb825a0aaa7a4cfcd0eba08e47e58fc11a7a0ab41558f4902520a540758d1b025a343a7e6cfcb045216c412f4fcb9a7a351c19082831f823f2c14a8f491a660ab47d58fc29f9734f46a383210502343c7e08d1b025a0aac7e2875c9f931d2c40b875d05551b96372800c9f8f1b8c3a58f9a8eef20243bb4fc184c234f41328d3904ea3f046874fc58dc61d2c6998fc38446090c120857700c2354c14a8d1a9f8302e47dfc04b01e53ef621a843b1f6e35327ddc3310aaa10ec1a44727893e112a37cc6f90e4d1fae2d085710b8a14ac3f588170fb51a9e35384c50d5d3ee668781e305f101a603484849f6f0ccc1ab4fb58f1620163fb88049f67171415687ed1f6320643af4faf9aa63eb614b8d1a8fe71bcc3f9474f902e1d2a375c6eb0e9d1f8e29586f30fc516b62d685af09ad3eae3a588170eb93ea60d682d89f4f1d347d2c8190ea93e8e3aa86e70e9a3e327d0c33300a615b41a94f9f8d821b7a7cec33300a615b41aa4f9b8446090a7ccc8170ea51d9e40c87669f2f11c416c470f8f961c3a7cac70d0f1320243c44f9390121d0a7c8c5bb018a097a3eec6eb0fba14aa7c7c4e7093a14627c6c22500c209127c5c81f0e653e262be859e9f0f094c12585610b3d356e06284d69a93352433c8d5a9f0b0c8c40788110efd3e0e27b85130a221b0c26883d28f371ffc3cd4f8189ee128c20a85189eff13dc216849d09093df602481c5093e063a640cc8118fe12127bdc5b50c193de67aa8201073f077c0144399873e11b41cc4f77866611142b483568b6b16d42d984d69eeb129c0e74f73894e074222fc45f08b6115426d8505087e3dc63e78f6f90361ed27b6c4e3087e07947b5c7b710221cb27b4c4df03ca14147b3c72b10361f3a7b2c3a307751ebe1d683da8def1bdc3d74f638426281a7b0c18b039d3d7e232845f0d693d761b384f7080e0f527adc733103e1c727acc4f503b61a1c0f68f578d6a074e39d87d7104d07260e9847103913d560d281dd04013d4e2ae859e9ea30bd41798a229e9f17442ec85469e9b13bc24484db0a0d3d2e26e83fb07753d266a98d510c2a34f27a3c4ef080a12542854f45892a140a7a1c0b70176135a7a0c2210465) (ReplayFast.packedGroup 6 0x119a3c9c7c308cd1e463df846687531e741d447198f3e0ea21b2c79106c91c5e3c9836482d31c5c0b446f18e3205a2006c6f100191bb6376800c8dd31ba400650eb8cd243a6343905d83b64172873c573048f088c123450389de140a0f5c4f503d5439624a850589de141235cc4f30d710d2e275834a9f7b13ec7de50b18dae42c2811c4fb2045409627b90249f7700f47dd4357844a0d5a3d7c4f90f5d0d3e199834e86ab0ccc1aa464f8862193a0b8c43302e1147627b851c8a3713dc28d451989ee146228bc4f70a2d113e216844e889310b4224444d885a11321d7c337075d0d46199835086a70ccc1a943d589f20f5228fc4f70a3d097e115825e87af13e41eb43d389f20f4a1ecc4f907b10f6e27c83da8d9713ec36546c389f61b0a363c4fb0d8d07fe27e81fe83f313f40fc41fb89fa07ea0fec4fd03f91b1627d86c48d9313ec36450e3861240d26a8c22b1aa13e461158f909eab13f47aa50e1833a072a86fd07f156943760088126a1b703240a250d983560c44100c4fd0401435e1db8aaca1ab0da424250d383d212e41e350d186ce102c1ce4f45892a13bc0df90031e893fc60ca8ff0a19f0c547f150958d0e1ad40d59094869710b4330834a9f7b19bc7de50cd8cc219742fa50cb8cd22ae4864c68d1a59431e2e6903c8d5f174c33186ae812307340e8818501213f8627e8fe0a18b0ce41cb50c38876324a860c585072941a627b85dd0bce2abc1b3840707a6130c28c47978f2e1c7c0dd8463032a0e14539840320d142fe1ad8f6507063f367e687a2a17b1ed41c04fd789de3f5a85dc107021a00a2283c4ef0a0d42e627a819503d542de4e4817d15a942d61f3908ca1670ffc3144f8f9f1e0c8a857c6910d1e151a3ccc8110f311e162e990ae8e631e14398506789d2419a803c4c7200d42c62749026a15f17342a350718d1a41c2856c6cd21571a347f347fd8d1a0c5c3fe50a98d02202c40ec81f09e6207435a502189ee40827f3c4fb1fcd1da64048768a14f137c34381d906063f067e090a588aa114c7ab5073a0e62572813c4f70416409a851c67109f6177418986caa143124c34383031f813fee27e836708163fea84fc5bf0d55407e250901e9a5b13f418a8d2ca13b03241de509b8f4e1e52830c68709e613f435a86b305f6179c83081fe887f109c21f509989fa13a425282070a35425e1d183bca12b13f417d811303fd424e27b851b0a2e106410b4faf89ea3eba848c4650d01423e19d8f2aa11b0d6c1c2504f89ca413a3fdc80f10221fea845c2111f01422611482c6a10f0cec1c05085809e063a841c4eb155a420619d8ab0a0ff0fe455646ef801a1f2c377507d89be075c804c4f52011407e332901ea07710b4275903aa0f703240af50798cf619443565077884e05cc220507592ba18f4839caad01e2035c1fd8d7ea05740ac556507185f61ff2837c66720db068c242506b870a1e6c39147158f0a1c523d3c81f0f4d070602080ea8373070422a81b8a0d3082c4ae50678dae40e23fec4fb0ff9419606b83e502811ff636685fb0d8d111e3ff87fc86970d2c2234727885a13ac3328726a05b123c816501f885a13ac80f5063808a0b3a830c125155d417e343905d86063d5e2798f56a0b7411c33f505982e606ea82bc18d030e00a282ac07b20a716341c2505189d61ab2827c0d703c9413636c832885a7118c0de42d185a2120c169504ba02e19ea7abcf5703d540d633884fb0da240d2225c42d0cca112a7d7c1eb1f5e0c8a824c0f71fe93f8e26384bf1fc5411e7b7880c812302440438028a08b1b64196477390361dca821c427067610f2820c601207940fe7ec880a8f7b207c3de8466a07b19ac33785469fbf3f7c191503b8942112a81cc4f70826128c28b5037904a1eb63ff87aca06b1a34362503380f606fa818c665205f13ac354502d82fa06f2815c0f101ae3622814c49309be141a813c4190a39409636d9020a0471b3c810c4e90a35407e0c5844aa03b125c80dc58d0d01140e24883ff0a05406620883d8a02f11841c247df8ee214ac3fb87dea02b0bec1944fdd88c606ea399c7330e6a207c40d87290f661f1c0f28fdd087d404e03d81baa0230cec735500f892210042824fd789be3f5a806c113043d402e26384d50d593dde2168f76a0133f5c0ca87d903d61cf63c2873ca00f1354354500589be12547eb81bd20071f44390c8110e414006233871d103e1ef27c7cf8f10393ffe27d830f03f613543624fe59fca1cca7f8c49509de076c7f881ea9ffb1a5434985469ff704541ea4ff9885a112a7fbce5d0642393a7fac0c902b53fce21684468fab1f5c3ea4ff19eb606f27f7c1951fa53fb61b584849fd713ec18b86c49fd3180430385469fcf17ec36145f58be217d42a34fc189e63f027f2c81f0f993f8e0d581fa9f83141c3e6881f0e6620747e04fe183be041c0fc4fdf8faa1f5c3c14fdd876212f27edc7cd1fb3207c40e4fd7892a141a7eac36707393f4e27a82fd03b607aa7e8c0d700f6341a7e7c3870f6b1ed47e6c81b0f2d1ede40887b69f8b109c24484411ee23d327e1c7b510361c7a7e0c1eb08ca1ad27dec57d0d853ee60d181cc8e771f5c39d472b90361caa7d8c7d50fae20527d7c7331f1f207c3be4f498e66207c3944d3d89ee3e3a119c03f046534e616e849b037d34ce1d68f5c8e97)) (q (ReplayFast.packedGroup 6 0x10442278aab155e2ab419c807306b63d941d180cf07020ee41e286ef0fe2152a165c6ef0f7d01e650c89bd156e126c03c82cb041613a453981d7032a15ec85c87370e4206ec0b98c8382fa2ac424e844a859701e450c89bd156e126c45888b51566086c80787cd0fa23f6439081ab059606ec232822f029a022404987ff05f60c5455c88198d0e1ad23c9c4410cf20e1455580a1045d0b2e4de8ab715661e4c50c900f0fa21e6410d8079093622c445a817302fa2ac427586651ff2113c236849f06722aac1c1838706b619e45578fa11aaa04541ea82cb0112024c1d682b700511e4e4de8a19201e1f44390879909be01e455b849b1e8a06e4231817302fa2ac433284eb089e351c19c80a107062aaa03cca19137a2adc24d8079041629cc27a81d7032a110c558849d10361b5c3678ab5157219a42bd90b91eae1cdc39d84b30f22209c1ac86b90bba179c557811707b11c5e2ef87170f7d1da67c5857b03d5110e4de819503ae13d4036849b084e138c0be8377205a110c555857b21721cd439e8f6f087e11041ba86750f2515ee17d830315721b3c87c4443884e26f40ca84f509d2126c25185170d9e2ae4334830321721cd439b8f6f0f2210fc1ac90c486ef075c7b4407980da28644de8ab7093604a445888b51566086c27784df201e1f343e787d10f4e1e7c3cc8769156213ac675860f196206d43328079031a434455c866910322aac70e846d088615ec1bb837506b63c847938aaf0c6604541ec457b8f7a38642148c8319ce15542bd4e1d9fe63e84802859904a938663de83810cf2339a40cc49f0b3a206203cc9bd036e183c03681291ec638742278aab056201e43b08f930dea3e8470c4cb18ed22ac44de8a191566086c0368ab7093622c445a8cb1036207643fa80c902be38840868f7c996333ac3b48ab1137a2864559900f0fa21e8c3e684df09de01b455b849b1ec62aac6588f190d9a2ae4334868106ee1ef22bdc659056215ec3b24ceb8ed22ac44de8a191566403c3e684ef043601b455b849b116222d455a8f0b036e06d43328f3715561634711818d21a21b7c8658ceb1e621ef41ba8f271c4f157c1a94e2389d6389c7fc844f1c461b7c237855f0b3e1a3418a857d0d953cde3328ab709d622c445a849f06963fcc7fc834d21a21b7c79b86791e621654857902ea1a306ac18a86711f521ffc7bec10720ad3c2e80787d10e421e8c3e7879f0f9a1e9c26f849b1d4606f423184650d0216142c6910515560ce424f90d1155a2abc1d183b91dcb18441e24ea389d6126c0b990e51556199424f8ff88ed326f450c8ab3201e1f4439087cf1ede1f3426f84ef00da2adc24d8129084e05f421f8441067200cc3298f7d0c1e1da40da86750f7a0dd4555859d07311da64de817d205a064c7108ee505621d847c987690dea089c75182bd1e153df655b89bd1566403c3e78f6f09be05f424d84410caa10fc0198339084e1f4c22387d10f9a13bc10d806d116222d455a9105212206d433a87bd03560d6402f8375155601fc1cc83970dfe166c2ca846f0e821e1c85786f5068a44247be86df20323aba7bec46f03560c5436582d50bba0adc15e86251efa0edc6c851098356389c883c6df062a0b62848c7210f46126c848902ca20b16142c6839915553f0e7e181baa20702e407950f5a1ea19ea7b4c71d0e3e3e2c3958f689ec71f3c3cf87cd0f4e127c2ce90d1073a0e645578aad06b20ce41d183c71ec60eea880c58d070d43ce2c28252a1cb1e8c87290f3067243fe328844ea1fb16dc12f50f1a1e206fa87dc7e30ec943c639090f0a1f319c434686c4a1ef3ec415a50f588c20e02879c58d0d0543c63e882b4a1df3e2c876c7cd056943963cc87a30b1a0e042308680a1a7126c15a50a18d1a1b0a83dd0cd0d8540a61d183c4a0330af416b500f89be4392802cff31ff206341a94fc58b0a0e027d1c05106a53de619d81bb1edb3f0c21f4f6983d207947b1c0f720f53d862f383c49eb3157c1a74d1b847608e47db46e58dca1bfa40fc043008e112240dc4e70a2d20661ce839921a20d6419c8aaf155a0e8c1f083b9078a16fc2ee8642902f069c014481187720f143d387a0901f13c4869409189420242404c4ef20091ffe27e8f788fef109c7b647f589de3da23f6c1db21411fa626d8fc48fc30c0c7ac47db89f240623ebc4ef201d08ce2ac82328f9713bc814454b8a96346a3e4c2231f451f1e2508f608a17081c7b141ed89ea07b2120c22304810ad6277850a844f089c15a4259844a09621a2c33106890d1e198834686930cc41a44231844208c21e3c4f1078d11062138440887b109c21e450989de142235ac4f30d6907a627a81e883df13d40f746b789e61ada359c4f30d651aee27986ba879b13c41e643cb89e20f2a1e2c4f107890f2627883c8846b088411a44bd8fae12f21b2c80906c91ba640486e88e03202438046e590321b923c3c8190f0d1d0640c87408f8b20643f647a58ffe1e92389c7ff0e251e4640887908f472044407479d90361e72378c81b0de11e7e40d87a28ef7207c3cf4169903e05a238cc77b0e311f0e3bd87e88f1f1dec3c747178f961c5a382c7cb0e091dc63fb87708e371fdc38d452b902e14aa370c8170dc11f0640b87f48a571f6c29547bf8fc214aa25ec7c909791e7e3e284bc8f3b1f1c25e44678f82) (ReplayFast.packedGroup 6 0x2927a4c387070a0ce42318461037619ec0b990fe9e8b12542c68387070a118c23081bb087619ea79bc1ab04020bec18a8ab91e171a1c751c6690d69388e1b383d499070d641b38c829a670d6c1e34c838ed22aba0d6c58d209500b601683dd19062ab40d684e91f02147455586d707ea2ad2221c0a10b3a05940b18399009a0dde05a80f2835b2ab4641802d07ba26f41058a731432065427281ad09d2419c36b8aab156e145c24c849d156205f42218f78835b2ab4641802d116222d455a83f507c62aac55784a301420d9c55b8d3309d20ddc55886651ff2415c0d6811100d5205e0d688169a67042c6994d59822e0f5a1bbc9bd0936320c1058a73032a286401683dd09c6110c0be83770375320e01683dd15662ab41f983e115562abc0508c831aab045c0b14c83805a2acc55683f315560f740508c830b3a0e641f08aaf04363fec08a83ad02be01340794d23832a075c0f44d0d9ee210f2673c4df0a0e075c3e68f8b03d1320e55990df0059302e0f28f4903d120067ed85068f273dbc3e78506877343ec15541b1867610fc1dc815d8f4a1ee202dc43f1ede1f3c282402d82ba00b420c8ab5082a2aac55b858d081e2abc1ad89bd09322ab402d81b109d21bdc558849d0cca408c8028ff3157214b4297855f0bce183473f46f789c20cec85e843e88bf12f441341b3878a189437b8800836305cc2748c83143101ce1c08fcd077100b602d89bd1566125455b90d30f9a1f443d38fd90e4201cc0d881bb00da00b20d8c19108c611940ca8a7303622ae418a867103fe07ec07b811509aa2abc22f86ca836313bc84a402d80e626f4559815d156e434c3e887210f9e3dbc3cf87cd1fb23e2c24a84ef00b606ec0de8a1909be1e4c53981d90fea00b455884eb0cca339c6058d4680e72adc0ae89bd00e601b455990d30fa21e646868a1880e7016c4de8073036606c46914073937a286455b8ab302ba434c3e887991a1a06dc0394d49834a00a2607c4d307b51e4e0eb81e920921fd222fc5dd07950ac624a82b482bb016c0ae8d3d15620ac469280930142355455542b182ba13a44de845f036a016c0ae8d3d1562352455b8a1909c6303c24784271f02147455586cf08862ae45398669212a20844118f6f0f220dd421f415d85621e4c55889bd1566125402d8e11156e286480787cd0fa23e2c7ec8721181629cc0ca815d00da06ea605c18d09de22c445a90d1157219a484a42b18f262ac44de8ab3092a13bc22f805b02e606dc0d98d2501422aac55b8a19201e05ec3e687d10f32302c3b082b1156a16341c383392106199422742b18252183c1588e529817302c7c986eb0dea38d41248e731c7e19dc873835f0f7905c615b81708f2726f422f8ab71a922acc26d84950a0a1f3c3e88f6f0f321c846ac81bb08c61e4a6acc05b156626f424a8d49156e117c21384db0a0a1f343e78f6f087e110433a86791ce6286473d83391f1613bc03681b50f7a05741ac837514e62aac0d583970b3a11bc883415d83ae1fd40f480c901ee05726aacaad06a240426a4c9bd02fa28623aacf410eaa0ac23b4c3a3078d15ee25c83c688bf016c7304079834a05c202dc9bd156e126c50c807900b6117c10584150832103c5398aab156a2abc0eb81950b1a0d6c1c287690f29117e4de8ab70af6016c03c815902a2286424d8ab30436137c80787cd0f9e1f447ec872b0f3e3dbc3cc872103b234340dd81e508c6064c0cb845f156219946738aab1aaa0e141c186791a922ab431e83b71ab1117e231845b03b21e9c26f84ef116622bc22f8441007215543298679070a2aac20b840b156a2abc55683a3019e1dec1e286ef0d1617943df4d0d893605cc0be8ab109d61994675844f093e0ce45558383070e0d6c2c68aaf08222ad22bdc05b00f2055c0ac8a19137a2adc24d857b0416105420c840f14e62aac55a8aaf032a16341ad906b037d15ee4de8ab3201e1f4439081b903c6343202dc079143226f455b849b00b6143410584150832103c2888a73155a2aac55a8aaf03ae16341ad857b21721cdc3cc83811c430ce419d8ab11c3b19947f9405b937a2adc02d81b5036e01e40a88a1909362acc10d84ef09be403c3e687cf0fa21e9c7ec872b0f3e3dbc0ec81e5005a2ac46738aab1aaa10445578aad06b60e8c1e28e198bba0c441504d558cca13ac0d58ab7116222d46a3818d21a22ae436f86690d0e1aa435a84d505f608026a3c44f1f420b3a673c66509d622c445a849f082e102c7fc8ff3155e2ab40c690d106720e8c36f83b905db16fc353402d83b2109c21f84410cea1e4402f83751556102c0168aaf155a05a41d182ed0ef5016e03c8a19137a2adc24d805b0a1a082c28a84150832103c2888a73155a2aac55a8aaf03ae06541d1835b19ce2ac467581bd0e3a3e2c3d381eb078a0bec2ee85e715721a343634ceb82e6112a673c4e502fa40b419d8f6c99633e4c37a405b80f228644de8ab709362acc27784df201e1f343e787d11ede1e8c039845b08ca06c402d819303b21fd40168aab19622ac4275866520362ad42088aaf155a0e8c3bd86850d0e1aa43668ab89963137c24d843f06fa4242016c02d025222cc457837300fe2ab437e80cf0dc101ce80787d10e421e643e7879f0f9a1e9c26f849b116622bc81681bd156205cc0bd81751d4613ac55a8665082e))) (q (q (ReplayFast.packedGroup 6 0x419c36b8aab0a36147403d849d07ba10345588aad155e138c06b833b217d059e016895d156a059c1fe8aac82cf2ad43cb89bd005a25741a690df09d22adc0b3849d204633ac55c866905a62aac03d858d0e9a06ec39186e70f3620541c3867b067219447f942d3869a1e5c55b849d20462ae427489bd143233ac69e90df005a25742039069155a03c4557866501ae3fcc6c3833905a6343c38f42d38746035c3288ff306720e2c6878d810f5219e416983c482cf2ad455881671556437c50c89bd02fa00b44ae807b156e16347e78aac8e9b26f4016895d00f60d343cb8ab721be16340c8846308ca06541c28a730f2a3f648308ab906c71b3c864416794322ac427189bd02fa109c1a68797156e13a486f8ab5005a25742518aad01e2408c28c80d71572101c5c2866920d22abc840844102ce01bc0cb83631ef1059e016895d14322ab406b80f1069a35cc120874d0e821d9c4de802d12ba28640788ab102fa0d3455680d71aca195432982311ae208e415e818f1af2059c1134797956643fc55b8797156213ac7a48a19156626f424a802d12ba0d3480787cd0fa23f643cc87211f5a379c555807b037606e4231846520560e0c1c28ab9067219e43328d271c2a3fcc021868708de3ea40524de79f5a26f450c802d12ba2acc80787cf0f2e2ac4275849f155a379c6874fad937a2864016895d1566403c3e887210f321f347ec8ab70f2e2ac42758f49092a0d340b98ceb08de127c3328aab089e01ec19c8f690706349c230902b008e2ae405286871f533eb47d4507588fe0f6a7a4c797156226f45598495005a257450c8ab5080a403c3e887a30f321c842758ab71e922acc55a8797156213ac4de8a19005a25742028495093e33ac825caad01ae39f60ec87f49a1f035c8254797956628641a6802d1a1e1e5c1ee90728f2f2adc50c89bd02fa109c26f8495005a257480787cf0fa23dbc3cc8721088210fc73e8aab00f61e5c0dc4e7d937a28648158ab9067200b480787d10e420d342ce9107037219e474190751cfa03c486b8d80a20f16744de8a19201e1f3c26f84ef00da0e642048aaf155a0e8c0ec86870f3940ae3468f7d8d9a3df2687ca19137a05f45598495005a257455a84051a1e07543fa80d715593d1603d8f449a1f343c50c802d12ba0d3436f902a9a1f26f450c802d12ba2acc55a8405201e1f44390817d092a0d3468781bb032206545399105862a07ea687c68d15662ad455b89bd143205f4016895d080a403c3e68fd9069a441453990731a1e1082882d00f0f9a3e2c24a819503ae07a409587f4a1ff00b44ae83fb15591e5e33c8796a1f7134435650df937a126c55b50d38f5a209435c4fcf867613847e7843ea1a304043f0505ba0b611027a4caab00f63d22865c5dd0d65431618190b89eff01341a9437186e23dfa85ec3c5206e1aca84ac721101d420e24181fa9fbb06ac18881fa9c430d6c0808e21101d3f0e7e184409f5b0bec35a4e218f320e123cbc387070a10ec7ee434d805a25744de834d07ba1e5c7d68aab00f6126450c821f0a1a14442068aad155e035c2728e21217d3da624c8651089e0ce41c38f690705418e23181be9f5b1e5c1a6802d0826087a7b6c671062a1b2a3dbc2ad0dde1d8a3cbc34d07ba00b44ae89bd156a3db42868511155a2adc24d87b71562286427280d719d6418c397872b0f4a3eb45578407155601ec2c687969f5b3d946f3c3391c391ede4de8ab709362ab4016895d09c2286406b817d20c61cb43db843f08820cec3288aab155a0d347b68407143200b44ae80d701e22adc28a850d1f5a379a840c7b30f763f6439886b3097607926f3cab515722abc2f38de7116222d483b859b0b2a42bc30685ab0d493fae3468feaa0ef37a46f086791b95418e0ec81e48b6b19a42da50058f5a1ce27f6c0671fd93cde32890769a1f3cdc18a8671079e1b2a5cec585070916d62f386b2869b00b44ae89bd1eda0d3483386d710362ac45568a1901e205f406b8d0e869b00b410b81ab069a11bc816434d805a085c4ae834d15563db42748ab7156a16340d5840314322ab407880d71baa0c4416c86731ea6167c2af8ff321023732233c04320c50d367b684e9156e00b410b90051572286455a84f712ba22c445a84a3155a03c406b83fd173a119c675834b035641ac1a68f7f0cda19cc2a390af21062abc2f38dd90b6a0c440f987ff011e01aa841c3ab09ae07cc1ea504b89ca1cac3cf904aa0d72e742728ab9156a0d641b38369155e0e8c2f383c51bb21ea4306872b0b6a07540f2504b83ca12e41dd4467956a00b44ae8aad07fa286406b80f1157226f4558817d1ad6119c117809b031e0adc18882d088cf00b44ae8aad07fa035c4de8ab102fa35ac0368467072e0e7402890498b363eda233c02d12ba0ff406b8b9b0cd226f424d8467036a3712817c04901d540b618882d88c9f19b415c864e88cf13cc1ac836708ce1e4455787ad1046179c1e29011896e1aca802c4e90d9e1a3428b846f1fd50d3604d834d072d40063678fcd8d1a3df633883130d89343e5588aad005a25744de8aab00f60fdc19d8d0f1ad6373402183509037127440d4f79a00206ea7b8c6690d651ed602180a4834f0e1c3da843c82e3069c0b8480f8e6e1eac4074f6d805a087a7b4c4630cf206fa7a4c58d1e913d8e02080ef0032) (ReplayFast.packedGroup 6 0x1a1482e4f45944e1b6c274820d140a085449f84a30a2e101c50f810121c628a46e2c6690fc1069e247840300f6069c19d8a1c9433288c4cb802d1b8a438c4ae8a211436136c1ff85050f9a1f443d187990e42289c6e68a189bb7120c1004dcd880a3d1255acab506893716511802d21c628845148f4d0f9a3f6450c812904320c1c0d58dc50cd2289a6e2c6870d6617742f38a1f024a0d9c607820094333e2c5148997155628626c3c1db06061a1c7e04c0b8b2a166c2a34ab78b56151a55ac78907510b4e08082d307912ac625c83bc955f040409f4aad820207a2555c1db218929ce1828328943324fc1048a0492bb25744e2849515a525762478489138d18163c787488bff18142ff85468e5f15941a9402f8052077c08d81f8805b00b4017818b1b0d1b960eb81ea805f1b94016802f094a4084372802f155a13a436b8ab7156a28646c3817315621234016802f094a14641ee84e10e5e29cc4ae8aab0b1a37147e7495d83ae00b401784a50a32028c845840703a22574557819101ae04046054d87805e1b9401684a51f711cbe016819f1562138401784a50e5e07447f081df00da028c4ae81f91556035c1fb811b09160cec85f8aae9afb0e5c824839c9af30404699415d89c23d940ae843c9ad710f445ad0470cf522ce06b833b1af922c63bd87a08e9b1e643c883850322361a397c02d005e129445888b503060624014808b03a11c8e3a681e88dcb00b480f802f09d200b450c820714e608444ae84a515621b9483386d71556145c55680f1081a035c19d8aaf1ba604041a88d63001e4372372c02d005e286455884e309d2081c53981d7042225742528ab50e46145c1ee86e502e62ab406b81e50e521cbc3d387130f4a2adc24687f706762aac2038aaf02020e8c1e488afa0ca18541de46e58e462ad45588427005a00bc50c821112ba2ab407880d71ade05fc0bc8ab7091a1b94555833b0b1a374c7ac8de08dcb00bc274802d094a145c1ee820714e608444ae81af116622bc1b980a31eea101c68a81a1155e04046b58d6300be049c04080a70dc935ae016802f040e29cc108895d020213d425284f7039e35e40c8880e8e472ad4558802f09d200b450c820714e6075c108895d094a13dc28a86cf156e123455680f101ae0ff4391817303861fdc19c833b155641ac1cb4723805e00b4108895d14322ab406b80f1156235ac331872315560d3c19d8dcc9ad700bc016821101e2257450c8aad01ae2ac46b58ddb0876373468d82ce9e2b10ec1c34f139ece141a771c8150faa141a73ec55f04a9397e2e983529c2b068c0e74de7816a03aa6e4c47f073937160d18d8780da0742641c5811ea500be017901f00592ace1b383d2937b1e8c3cc90f48fd7174c863479387461dea2c5c04d06a10efe08081ec87130d6c814435d89b612241f9833b00b5047e088802882331e4c220402f805e05cc1c48aab15662ac426d848919063d3203bc20100e3046408f8028805f0e245558ab31562136c244802d005e2ab41f9833b0a0a1f3c3e88f6f0f3210f455b81c900da0e1c33c809706a2397a017c38915562ac44de8ab11566122426d8389155600bc7a687cf1ede1f443cc858b12ba100455b879f116622bc21f843d0caa194c1df8387070201dc038835d155a28640bc80d71e960e9c1d282ca877f2ac4559848909b60e24555802f1e9a1f3c7b7858b12ba100455b843d0ca619543cf88b3115e19e45568a1901e2035c1df8dcb1b8a1fac31b8dc89af300b41af81cf032211dc83787908b172aac0168203143229cc04e8ab706be162c1f98aac8b172ac47a681d70fa21e643e68f8b1556136c244858b155a0cec1c0846306b607a455780f7157317f43ed458b805a02743e78f6f0c1e2aac55885850b16095411c823b06aa2ab419d843d0cf23c5c7888ee30d9a104431e863715722abc7898f150bd23eca6b9c10d00d5320e3e78f6f1905349e7f285049a1f02740e44ceb813a0742641c43f137b0cec55645c1879604c4314402f94322acc1c48aab156a0ffc558802f02522adc2c68aad084a03c419d80d71baa3d646e6402f87fe122426d85050fa21e643e78f6f0f3e00b40d788b3115e2adc0178aac86bf11b424081ce805f163419d8387087e10f41c0802f02f21954329835f06ba01f437e86e10a56033c1d385c107791c6638c800c8887182c1ed438995662ac426d8489071228642ce89bd190605cc55b8aad08860f7420b850512ba03c43e780d71b023dbc22086791af5110e50c844320e5320e01680a3039126f61c48a190b3a00b40518ab3156212244de8c8302e62ab4675895d01ae0fec73e4ceb8b3a105c1cc825500a215b47db4c83805a2e160518f74937b129c240819f073a105c10e47978f5a1f4a3b3c19f03a11d3623183c68bc30f848144389805a129c5588a1901460e241dcc1a303a10e260168ab3156a122405183890252101410e819f1eea05cc8254389956a41fc016895d040629cc0eb8ab70912136c28387cf1ede1f4c22387cd0f4e028c25388b3115e1c8c0b98441087e1fd432a86530672032455683b70e9a102c55783890736161431586250bca17841dc4389805a028c1c482528e9b00b42538397190603dc0af4723805a0d3605181a31ee90b4e25c81e882cf16ac2ed402d937a00b44ae834d14321e5c0b390df09d2)) (q (ReplayFast.packedGroup 6 0xdf473845a59f4a1d7a2c3cd5d1a2e04dc6f741a7880a14220c9c4930fe905d605181a31ee504fe168805f857a092a002c02d034e001402f89c503260854106895f14f600b48718ad915aa419c55d807b03ae22ec45c8aab15861cd439c84e501ae0fdc3958713027e07940a280f901fa05ec0ba87b68af33d241ca419395aa064c7b38a7a8a53198c353419395a6137c8718ad90fda2b5a02fc005034e00b402f82150326272436e84e920ce26fc49786af138203c41a780d70676374a170c4a3082616741ca4193805a017c0d380051e9605f4106821509c6258c53f81d705c22aac39a872b03ca035c563405f834e0014016805f13923d9c0c94365903a1f320c9d0e3139a26ac4e384e30fda272a02fc05f034e00b40c983650a522b743348a7d03ae065482f452992ba0d9419482fb0a5219a47a687cd1fb22062294c4f302fa138c2138a811592075c343873315550ea63278546874f0fec06b87f48327069c02f802d21c6064c1b2c3070651064e56f819315050bb63cb83ca85c3438c5714193a02a41f202fc95d034e138c2138005005a1b6436889c9216e23144638adb15c22b8c2778f4d0cd21f343e787d11fb21cac7b78721087e11042aa865303b2429c343877b03ca29fc35a86b3015a16941d882e5007208244b1805f0326065c37486ef075217ac3df405f81a61ef40dd86f100be0dd43b74005805a001403ac6db14e501be32882ec8017122c0d84005834e00b44ae8005138a2b4c26f8ad70a0e1f343e88fd90f32438c56c8669214e1a1c53d86b304120c1c0d585dd0bce257c5668405024a080426983db06b20d9c82a8aba800b00b487181a709c6109c00289c7139627342778f4d0cd21f347ec81d9214e1a1c4d5877b0d660c1c0d583a10bba179c4e1812507b611fc16c4005805a438c0d384e312ba05f41d38209000a22f44608add12c22b7c33482e100ea20843958f6f0882194c32a86790016118c0c98197036a01ba03ac687060e1acc2ee85e720922b3a037c06f03b213cc27181e50b0e034c3b7879508060e12037c1d909e6138c21f87f70f661eec0698731201d002e0be800b0d0e138c21381bb00ea01bc03d85290e521ecc1b2843e8a5313cc7ec87bd0d66179c2f1871686cb1a1c0ec84e3084e079406b8139026e1dbc1a2878d0fe217243fc8fd902d20b9435a42e18cd205f4271905b03b219a427988c1117a05f427186530caa002c0de81b90326065c036807500f60b840f2900f0ede1ecc21f42e18e5a43cc848400b8d0e076427984e3084e1c7438f8fd90ef61cac359904703c9001601681a712ba438c1d3820905c2138c0be8f4d0f9e3dbc220843f0aaa22dc33c867506621f4439087990f461cac3e68fd909de109c3c383650326065c0ec86870b0e07943bd86b3000a002c294883301ae179c6e68ab486cb138c0be8f4d0f9e3dbc21f83310fa21c8439587cd1fb213bc21381bb0f7a0dd402f857903b21a1c0f2877b0d66035c06585e70bc6177c1b283a88af300cc2718427106601fc37f81d90d0e161c2bc81e50ef600241d880e08f0f138c0be8f4d0f9e3dbc220843f0aaa1f4c22387d10e421e643d1872b12ce10146e681d903ca034c06b83450f1a1fc42e481370376064c0cb87868b9318ac2e48628916f3d343e787d10e421cac3e684ef02fa20240dc909108ca064c0cb80330b1a138c3c381d90b0e079441980d7116d1e1e1988967119607640f2876f81ae032c1a2878f00190b860d3817d12ba138c7a687cf1ede10fc198802d21c60e9c1048ae512ca412c46484e302fa3d343e78f6f088210fc2aa87d10e421cac3e684ef03b2079406980d705c206ec2328193032e161a170c07b05c20d143c3876ea09708244b290e315ca23247a687d10e421f3c39587cd09de05f440481b908ca064c0cb8075201d1c6602580ea874f069c01690e312ba08641d38a7d15ba2b7c295c1d7032a19a482f43a7825205f401690e309c6109c2778f4d0f9a1f3c3e8872b1ede1c84220843f0aaa412c32983a70cea14ac0c98197032a225c541858786623f64271842703b21a1c0f2877b0d6600e405683b10e3114ae277802d21c606ec3de803306ea017c03f86ff0f0e0d14277858703b21a1c295458789de2a0c0eb907d05d214ae0f283b10ef50e9e19c83311e9a1f4439087cd0f4e04a40be8809037242442318193032e065403680330b0a16342c38897150629d403f83990dfa0f7420586e10a5629e453b83a70bbe0f12825ca811b0e2b92824c1250541411e06b80cb0bce1f762f185df0fba0ea2807cfd909c6109c0ec868703ca1dec35980d701961c662f385df0e313ece2ad86a69f5b04941ed45a985e216a412c4a198dde178c2ef87be834f00b40d38a19041a28144cb8a251442419c50d8a2721c628a4334848f084e065427a86871556076c18187350e6e1cec3c8882706b20d6c35d8a1f0bba10341e983a10f3a138450e4fa9881a17f43234f798986145a50cc1a7005a289451090e3145228645028f67860e413250cca231e9a1f347c58a189e970c148264f49808e3eda7a2c33709ad28665558996887317ec364438789b614120d3c02d14320854106893f140a265c5108195091e13a436d8a271e8a286c201807b0b1a438c51486691e92194433d8813102a1e6c3738387037610e40d34f498d52) (ReplayFast.packedGroup 6 0x111645b85a718cd0e3e160804d0aca0d4c1b987c30ae20e3a160c6f5058208c21c7c565009a0d4c1c785a71f6e13dc27e873f0e8a3e6438d8259014e000c2228761031603b409482ab055e0c6430d821b182a44cc1c58b708f870dcc2b8838f0b4e00c43e18d4b0de90e3e6368baf071d15c62a786190ae2416c11847c386e600c437a87470e921c143e18b7d0a9e18642b8858e96fb2df46368baf871631a430d813d055d2df61b9804d04b2029c003807f16a704a407648b798ce09640038c1d189111160268fb706a610d4222838f96be0e3c636444584b2029c004818101da04a417a82aa8583155c2a785590a9200ac018803b088a22dc5f48cd905820bac64f48b786a61d843718cf522662df23b0cb53071e2fba291c22104c21d843ae8f931f3208cc37a8231000600c401d85490a46153c2ab855317560a1412c844598ce2f6c63b8445116d2eae5f98cee973f2f7c2a5823704c20a3c46384fb09ee2eac11887410ebe2ebc5cf83190dbd2e7e27c84f7055a0aac30d812908422e7a5d5c55717561a745d74bdf9872152c1308c7d192a316c5ef873f0e9e3e648738c91052e31041228bbca1cf169c12c8007183a310267dc0611839334e0308240987330e464ac54b04c22e541428c8f0aa608c439f874f190331047cd82410aee01846488295177930e61738c5a97bf088423c847b08fa11ac11986f5100e320401d8c950dc62f7a5f9cb7717e633ec669844522792d5e03082468a9708dc2a58bb716ae30e41458c318afa13e427d85ab0c5a18325abcc3121ce30ac5ab8bfca1cf177417d829a98630a2c27d84f7187a18e436f4c1d8aee091a2d2c5a70b492ede11b824c96af0c9461e47c58bae1b7a2a5c237171609841428c35184a09745ab854b0642309a2a5c285186a30c4612861f04c20ab43b0875f0dd61f145db854b18712ede14a8bb7183a30be03090e696af307427c84fb16ae2edc6178c390afa18343198c3c985f18542bb8c2e96af02e427c84fd05220a546158c39063a18542bb82ad0ec21bac123805700ba049c0a38b56985f13e427b8061228604a4098813516ae30bc1c984230c7e30f28aac1d709be07928a9c1cf04350e1e2448386a2a313dc27e821ca29f13747e0514d80ca049a2d2c5a50555452e01b86f49f2b129428d40df80720d147ca80dea29300dc7a051479f420d4c0238254a28b0e347d045a58b4a09628a1c2af1f56091a8a0c78f0e0d44fe0558258a20f083c1934b298082051c8834b2596522c941f38b34963f0fe458f4b2387c60fa45914b1f87da0ffc58f4b2987c20fcc594513d871e157c0238354955f0f94557513b82d602f4014513989220ad27f2c45108c614147f281eaa26f06ac183820903fd44d61f685e7226a1acc22984610a0a1e5c1e25135904a209c3d687d5078a11442825133808e157c1c78352a26316c42b382830bb53efe1408fbea25f22342c6887aa25b111c3e9512b89d63eda894c3730b3d449e23f846f224d15a62b285690d4d449e1cd839502b210826cccd991d4209e46e14e999d3e09e46e04d9984e209d46cc4d939d3236ec1388d929d3309e413a8e98a24b063c1665123801e006c0c751218046005c079511f9246163447c4ed385d63b4a88ed11d223e23ec1fc88f2a23f0ffc1f98904a23b248447c83e9121d446e38a87d8a23308140fd51178426409237fc6ff0d014456273849d0a35444e2498506a22313ac2e986610d49443e1e484ab0a09443626e8504a21713741fc8504a21313ac22741218242046c0145107816a03b287fc0b901d943de114824ea1e7013c227506b8d5641ac35450df9df2055c6e1501b89260ffc87b901a8f0f1e1c3e750dd8b2617dc32350d78e721eb439b84f502020d6c3c884b1078d432625b83c4a18f1e8c80e50c59e9e1aaa7aacf55217608043ff84d306de0f5285dc48103520f54848c3ad0051422e1ec83d7090242062698200a0ff16bc1d7507b893e0e72839c5370b3d41be024804d089141a67ff9068a0d71a343f5907aa0d342ec1cfcfff03fe07f40d4839ea0cb40f436450618212043c01450418126022401446c78d8a4104363505f892a141a82ec0a102c5416e2c787c30e91362e1048d8aa0ab1674323504b8d0e0d92823c0a1072d403e2a78f411a8a091a464c0a111913ffe0ee81a503f5046626d81188c0b18141a2407983ba01e21e7c3cf08413f3e1f08fb387460f227d2c5d70d553d8626886c69e93179c35c4d4983523522772c3f507460d6c7b041b187ea0e8c77281b09acb035c6b24ac9881e147236ac6d51591373625190249b170c2c68bc11303fd2b26564851b08de11c47ff4ac9898e13141879083061e1b12561c5fb0c812aee0eb90b8956b175c35349c989d214724b1c53d0bb5257e12f82950d2a1b2a4aecf930e19232e14a86ca9193167420b8398918f175c14748c5918a09c413582791b4123164628d8d04da3a2a462c26504ea362a45dcdc104da3b2240cc493103122e62eb828a916f01447db4833895a141a40cc48d093627c22bfc5810afe12123dbc7b707a91fc61fa8fce8f7f27d424a8b448f6f0a5c1e947878f3e0ef23b7c55d1f651cce13582711d951cc611885218a420be21b2c3650a091c5e19d843e8dff3ec428241bd89361e8c390868108ca06f2378c40d0a391abe251851a8b93)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc5bb854b184a09ac13d8c5b1aa2323a2a5c057058200b40598b770a96099413b8c211aa230d22a5c057058209c401644ed8112092a23ec5f70be6151a059c47d01662d9c5b8447d80ae0b040168c0708f6099413b8c031aa2305a23dcc0704ea2e1a23cc22b04be14fc014438f802a03ca160c319071e45441c784ed08f20c64160814902a60a743ba825288f3152c23e847b05ae0adc11682c100ae11e405c829104be0e3c29f8b7302a601ac125804b0051152e2a58b5a8f43054c10e42c1871e0b0418c8b7b0f422dc45be80b3857a02ca5bec7a104952dee5e1832117792dde5bb8b9504e22e2a5bbc27904ea3092160c2c109d92dce18c9150969f076c85c44bf813a094a160c38f01ee0c64160915109ee13f45a7915109f613dc25f4b7189ee11f427e846b22a512fe0af863d0dbd0b06160847b08fa12fc5afc2bf05ad0b0618c82c122a22d7c5b3d15109ee13f45a74b5f82be18fc12a4b5b98fa0c846564b4f813a086a4aec3b5143922de03f88078e0a1d1a3e2c5370bb512fe26484bf0d591f0e01b80a90f83148c7a047a1829a45423bac63305811d8612e828a8c6f1aa43e286ac8bdb2a2c19d8a848aeb1e648464171830605c22b8c47b08fa0b621a3c05900fd015e02b80c9068e0f3e11b8288868f0d1c18c805704c2096c1e782370bda0a441498571184a2ef46208575192117b631b8c7c8ae317b42b8463789f213f4615914b0e821d7c7e582ab178a04a409b812700ca2d9a2f6c31905220a4c19285ec8bdf3e4c8a54571864e2ff4148829322962ed45ff8571183117b66818bd118ae33ec7d58fca879f0bec12d834700ae032411b828f064e0f3c27c84fd049605348a6444586e6106a1e7c24d18620a821a3c4450a96111411b80570192098414483cf05260a441a385ed064230946408d45229517b66138bc3188e15d68a585719a8a33ea1e7c23700ae03241e78ccc8a970c7418d8c7a888b015c0648237088a45440948261079e326461e87772295148e4ae80dc89db330c1908c98888b08dc02b80c918360f3e27d84f7118e1b7a1c7cc07064230221a3cc91064232f2122c4db1b0d02ce23d847d05ad02c602e8c1c815f02bc12c40578a9608dc13080b1016600c437a873f0e9e091402b828f174e30c41a38ba080af08dc2a58bdf016202cc13080310dea1cfc3a787410ebe091414280b900ad0bbe02e8246858313ec27b86de80af13ec27b805705560abc18c860f05de1b7c681405789f213f40948131027a0b04093829500ae090462942c189f613dc5e78bc705de0ab418c8bd10c6e1b7a122c06d05160914618824e848b314c02e8240816702c45ef854b046e0b04145828904c20e3c6398b7b04c202cc5e7824518a502ce27c84fd01650e3e27c84fd18620e3c6368b73079e02cc5e443cf98620914626438f8a9e08c43a0875f071e2d7c1e78b4f048a2d6a1e7c4f7088a183c311822f02960f3a222c2ad063a0a5c5b3438f89f213f4276838f016702d4059438f8a9e08c43a0875f071e111415644ed89f213dc318815508410e3e2a782310e821d7c1c782af088b188c6348bc7048a312a160c0b10a9609841608285174e30c45d0854f04621cfc3a78347971a15cc1238061052a2dfa160c0b117be152c11b8261051e11143a0875f04c20b0409482af088a1cfc3a782ef16f6054c60c42c184c213e427b82c1055a183c222873f0e9e0bbc5bd8cf90c3e18846798ce50726108a177c60f09f213ec2db860d052a15bc2be82ef0c3e2f345ab8c4e85df31345ab8bc885830c74130844506421cfc6238cad0e9e0a441498cd3179d02c62a58bdf173e148c13080b1050a0b041778347055a13b41908c46868f18541a38b7689db13b46a2844485df04a417782af0c2a2dda276c5771f35111611082330dea08c4403803b0a9e154c5d5438f864232d409a8bc285df04a40aa82ef055d0d1e27c84f70c1e185430c82ef08460e4c67742c1850a148c13082c105de0ab41578131027a2f1c18e829119910bbe30d861519c10b0613080310dea1d1c38282850a460b041b9857105de04a40a582af00fe185402c8bcc85df00c437a87490fe613e427b84210c1e0bbc2a9877485df33bc31f8cfe858309841a340b18a962f7c5cf8523046e098414582c10e7e1d1c3a78f990f821e34382838f088a00fc05882ef09da0dec1a38c690b4e0964003857489db13e427e834709da04a4098813d178e02d409380570aeb307462544ed855e01fc30d800718d20d5e2d38258868f13e427b841b09da183c09482ae85df01b427c847909ee11ac1b98397073618ec210812902ae052c03f8059176902c61308445007e15642df852305de0dcc2b880b085df09841a3834505de09841a384f909ee0abc09484ed06ae0fac2008b3289db13e427b841c86af13e427e8356868f13e427b84fd05de0abc094841d068e0d5e6348b710b4e0d5c12c8bc7014e45321a3c4f909ee0fec1f283f7164d0bbe27c84f709fa183c30d841b18d22dc42d3835704b22f1c05380b3828e4532058c44506e60d1c1a2842709c213b43b085a706ae096405980b10aea186c1de87a105de1dea2bac4ed08f211ac157857507ba1f0c1ca4575877a1e843d3877b0d0e17bc2f68575078d1f0e27c84f707f60f942ce8b408ec32d7c636839318d2186c156832118c1) (ReplayFast.packedGroup 6 0x1804303866506960ea28deccf51e9a292a8dcd1b7237246ee17a899aa37306547e982f51f161f3467a8a3aa36f0bd45204ab9822e2ae28dac06d02e607228d9c10902c546c61ad83df070546be2b285631fe546b6024818ea357028464a47b18f621cf40f451a9a34e0c4c64a814f2345469e17b802ca34b0cfc16551a39eae32540498c98a343208c3d1867aa33f41840ad519d80ca00a28cdc0d706761fda8ccc1d70fed20ce4198ea29cbb0c4c72e5197812e06240e451958e3a34e20dec17303790efe0ed83bea32708dc4cb51919e860eba8c6d06f01d93e0e7c185f9081a130c26283d308fe1b0a1c4c3df07113d5e338831305b12d6e24983010cd206546708b5b0f9a46347ab518f894a14628c6c4af0a0d462e305916a901b0fd4406476987c21da2406c4e1067616344065173874645ca8c4cdc31a8604ac70050d58ce643528c3c4310cda12128c2c565069d203624b880ca307198c32f8546a303125c270833b087a19e41c04f1786763c5a8bfc6d7081a206a8bec66909ea076c18186870fc23a8c07b88211eba0e843ce4d6b891a35aa8bdc6eb0e1932061528c80a2f316348bac3f5210d43d68ba89d4a13b0a2c14485bf213910e633883130871203621e87b91ede1e6c40690f49f0b3e1433f45bb8b760eba8bbc3e51ec945d619d9166a2e70f941e34d7987ee0e8c6bc4f77893a3dda5b7c33516dd3e9636b8fa4a2e3202c80e516f8dae2ad22bcc40706ce128c2bc8ceea2db08dc126828b04ba302a8b5c67106261b2a855c671215510e63698438a2d3170c1de51679cd63d647394f838da617e420686f11f06145a8b2c585176d33ae27a8ceaa2c7115c3ce4ceb874604041f28ceb03d2115c3ce8734a2c319c4850515f814245762ad859e89db08dc276515b87461a0a8acc6ad0c9e3d3a856c237118d313634686cd189a42b28abc6630cbe3fa28a9c6610bb21ab266ccf8b1fb23362035c36f00d51fee33e87fb0c4945461d187a70ef6115c814514d85fa0c0c58b51438a6614ec2cf513f8afe167a89ac59f0499447e17d8f0a9cfb0d441a78fa1008e39f288cc569069d445e3348687060642a2882c2b304ae0bc2873c239059d43860508252a12308dc16749638ce619b47a745358a6a15042ed45318a62258a836c2711d6541762d8825ea0b708a41158288a08f16347984d038cca340a81fd03f2039402611b828e9c4f0e2c7134bdf88e22f7a7fbc101078d3f560ca8aac88d711ac26b4fcb8ac615942274b2b891a125c595436b86d60e7208fc3e12219042e085811e9d233b2c1388e909f7f1a343554fb796e219ea7d7c66919e53e5e20885fd1ab13e4e05f82a09f1f048c0144f5b89a60f52796c6d92061173e2e785469dbf11bc7cb4c9199223b6a76bc3031e153b3e1828326989b1fac355440988123132711c3e1160935561b386f69a1b0fcc19d8d0d0a09352e30586cb09a2351e1eb83db06ce1092681cff9093e351a67fc229058933e604d8239049533d626e905e99e706548744cef8946101c7ea4ceb874604040f49005078d33867c58fd919c133960ed82fd1f5d2076334830106463ebc3be84bb103933861808cd99d4612ec85c4ccd85fe3e3c6044cc985fa06545a78f5b1a71330e24d82dd0d0132f611b8c950726093265ac3a306b630d2656c5fb06260a8264fce9b04d63b1a64cc81704b60a6264ac2370495324676786791dbd323e19a842f090932062e1862698fb039c0748028830b12840c290e098f70dbc20d4c779b8210ec6b44c739d2a09ec7774c6d88d211dc0e64c67834201aa630c4111aa9315e0d18bdf03a1314e1b5806a989f157c7db498187fa0fe41f189808d07109c270879c810b220c44280288107020c00080848cfb19f42298682989b17f45594c4b8cd2179c35c90371f6531260d18cea988f0c4c33881a305b13106810846f1fd530f608b8c398816388a61ac6690d0e179c85e4c318946101c28c4c2b8356309e18881fe984b105c82e4c21881e1464236847107aa134c0fc471789c21c5a4afc0bf12bd1fc624587f0983b099c89f4b25963e2c92591c3ed16451efe40c87be82d310ac0b44c1b833e446260cc0b91f7d305e0d5910484670884119405b8912136c02d4b7d893a2df260ac4a5222d1b5610686d48697127c1a54c098d0e0bfc7514c078bce432435b4c0387b20f5c1b7909097ff1f4c223862a90230e8c4084bfd8d0e44d25f9cff706360c747264bef87b6106a5f4ced704ca3bd25efc46f05ad2f6e24e84e71fe52f4619b8335081e045c1ea4bcf86660cd42518415208d2ef60518bbc979b3cb477986151e5d2f2607b806d02b52f1e26a86aa90af21842c68856978b447c4904bc3882e2e9a5dec333066a129c1cd4bb586061ad45d7c46503d52eae338906c877f0c0c1df478789ba0f841d18787070d2e9e1998335013e129c1cb4ba1846e09525cfc8d9067623825c6c90b11fe0cec48f4b8b846e0b1a37bc10b075a0f520d8c35b09ca126419d817d087e1bdc3d987a703612e1e2ee8b7f8b0a19025bec4e7089129de06a80d714ed16ce2be85b30a8d2dee25290228eeb086419345718eea15c25b9c06d04952dc62c2824c96cf1d143b882de96b712b425d90088eeb0c1402b454b8a9609941388c208a9730941358c5a85830134059c5651f6d015e02b82c1005a)) (q (ReplayFast.packedGroup 6 0x16442a34f1385ba06f2772c42f1e8933960ca82dd19c93b8e33382d89d0315b41a683549cfb101415a4e5d9cba25a42028aee9ccb16343124e638116385272ec40107fe25ca67fc22d19fd388e0468f748f171c6c3c5443d89b610f2391ce2305a112de3d38f8b097612dc3914e238ca20afc7db4d7b880201ec87841bd8926163463083ff0fa206f48724c25823a3e3a169cc2507de0b4a681c1011a0506b603d81ac9a070b4c612c4630795304e1d181010e452f2639c8f8b0f5a1f348874b5b89be3c4c8aa48b58d1a45aa220c8b5088120261dc8fb900da05cc3f847bb86da121237cc5e721a640a2352c3f91c45017e039809d00be01ca0e5c19d0306072a33ac1891af917d62f38a2e875305f4220417b8b1a0ffc31282770c5101ce276817b09d246ec7c0807313a227644e783f50b1a0ea44ee85f513a6103c69e90f48beb19a424b858d07ea0e8c1ad85e71dca06cc85e87ab0b7e1a143d19078875313a47c089cf237627642c683f50d1a1b3c81191150a3a11bc4ea840f0d8620344e985dd0ca20e8c1ad86a50b7e06ca039c17b09da0654800807321d62bfa039c07302f60ea427691bb09d23e0480085f5032a45c48dc833b07ea16348b381b1081e19d22fac1951dc50ea61d4817b1a7a103c800819509da17d433ad0eb161117d627691bb032a40048dc858d09ea126c1ad8d3d07ba4724332818d17b60ce4713838118263a0473187950cea1ef21d4c17b200206542748f8109da3b8a0bdc07309da05ec4eb83a9214e27721d4c17b09da01cc4eb849313a2139428387cf1ede0ea44ea868d0fa6111c2fa89cf0e2e0cec68681730ca21be44ec858d1cca424401646f98d9a39f473845f58d1a214442a91c2875301cc276817b13ae274424984e50a0e1f343d38f8b03ae0ea44e78b5b0ce21a3417d86cb0c1639744e943a990a221541d4417b80e613b40ca817b0df217d403981d7032a3f5c3e68f8b03d203dc3e887210f9e1cac24d84ed1a0605f48b846f9832a13b461285f5a1d62c5a0bdc49b032a01cc0eb84ed02f617d44048af9161605f419d87170fee1ecc3dd80c91f161be40f48bc903752026276849b0d1a075c0ca8fd70f9a3e2c0f480f70fa21c843e7872b1a0605f457b83f322d617743059117160117d633284ed184a13ac1b9868d093606540eb88090bea3fd485c873705ee1c840168d7b03753fd6327867111c6239417d8f570d963fa4238860704763fcc7c38e3da2660932404c66509d62022612c1d7032a3f5c3e68f8b03d203dc3e887210f9e1cac24d8c251a0706540dd806d1fe9309627581731a0520260b98ff9037f11c47ab417b80e6126c27690cd02f62bb405082f7192a00b20bdc19503ae04a47eb907d0f9a1f3c7c5872b03d203dc8388c25014244447fa817b02fa06dc57b88e111be0fe48d48d2482f7075c0ca8fd70f9a3e2c0f487d10e4220240df817b00b201fc37e874f048238f2888cf6f0e56137c0eb84f5161a2bec0be843f22aa0ec41748682a19b13b48668aed11c623941d450cd89da06540eb8fd720fa1f3417d8f8b03d203dc83880a10532056c60c824a9feb3fd48aa507185f6235446891a3234d39161d886828beb1b3434691110ce21b1436182fb20fa239447190cd0c9e17d2039c4ed00e628e47d7899880e713b4516899909361a3483884e91c8a3e043678a2b222a14742c683f51462103c270833b101a28bc32883a306b61a942df8072a0e31a342768a2d133228cc67a87cd1f1641c451a83f91f1628b426e84f503b62d3c8b585dd0c1628bc1749150a0e341c45a751b9a1d62c6a8b8d0eb16213b8e8758af29ccb0fe42e190a30c49397685183889c9b0ffc1fc8ae69c8b13b48dd8a349aa30cec4814ce18dbe162262bc553046113b617a84ec96b747140f5483380da094a2c4ce590642399a276cc5716b6162472e849710660b744d2884d109226a42c690eb181219a42318823104e1f843d187990faa03dc33d865118c2268c1798997232613b416782c7056e31f40ad806d01260e140c783dd1a7920ce5ad85891cba125c67089a50b1a20ca670c1951aa233841798cc9145235ee0368c9499c319a467091709aa343ac5374c6187fe0ad25adc31317e5162662b858905ba40ac4d491bb13462b468dc8d868ebb11b41ea458998ae397456885890c1e04a47268e3d1f361d3c3ae82af04ee09d41328e651af635447224ad1a05646ec72e84971066399c731863f1dc6398472e8b5b07ce3324179806d18c2325456850b38b1a42ca8e6c3f32301445e1ad91390f9a1e9c2f04ee3a22e29aa256c66921521a042568ee2a15319a48544833a22e26a23c1c4930efa1e0c7ec87d510650b6e11682daa38f44b43144e5d9cba315e04e805f9a1e017c62b51bb89d21b5c20c851c9cbb39748e384e91f0246ea8e4c6651eed471e0ca8e5d09d23e048e382f521d6291a8e3d0011cb946f62ce86de9fe305fc1654e5d9fe2397417a89a29cbb39740ca90eb05ea29aa72ec2dd05fa39727f8cff1237a1f347ec91c72391472e60c829ca3930bd460489a8a38f46f43e68f8b1fa647160c88f56a3870c4c8b580a10c020b4412991c18572302a8dec4930f96141c8dcc4dd13390ea634683a922d53fc68dc82dd032a0bf417a8fd31fe23e2c0b987cd0e4e46f2828c66520a146fe2758d028753) (ReplayFast.packedGroup 6 0x47ee10591f0a3f301ec16e84030b1a0c8c3bf87990e4247de8889032a3eb01c43ff402f833e465c79181d1039a107c0458183005d3f4e0c58f769e4b354c1be8f2487931cf441487390f5a04042f383c89ebf208439a86871ebe3f4a8f9c2dd199943ce02990f2982f305c26a8f6ca3e3044c61551ef813a056a8f6c35b07d60f2a8f5c6870d6d47a61f79100a3cf1a3c32751e582fa10fa8f1c21b00e5065e02c8197037541a681b9028903f044c834906f103e056a8f0c209064d0ea627183a8a3bf19945ed4f61824a2abe2ee908a8d933d84364478b81ae1e2c3888aaea3bb010405291db803203b28ecc4e302fa07928d3c6db0a3945de03d81b8a04b08348124f6989ca035c8bb41b99ed205cc0dc81bb0cf2443a8d0c4eb09ad46462748518a02b025c0e7481d832a0b7440e4fcb88fe0e5a0fdc19f03f53e3611682d08f931d3c7cc8f8d0a4a1f2235cc6690d713dce18b81250d96134426a83db09020802558c0d715621fd2791c0a31ee50cae462828900590a7e4d58a051f9629f47eb829f0f9a3f6419586d115022a0c4d58a051fae1f347ec86871d4620f617d8326865740c4342868d15062a0441e832a853f28147918a830632001454086691356126c275842d0cca3f2c53e821909be141c3e68fd9202a1b641928a7f0ae2464435686870d6617742f38a79022e0a7c07acf910b6203d412f51918cd21a1435985dd0bce29e481cc1170541405633284eb0d521a1480a8ea29f97199427586db23922f6c35386a9031a159434883532072176a791c319000a3516368868d206131260cf81f8975735dc0958d20931713ec5d54989a322135a13ec27d0aa61f024c3c4a5042231224c2c1df03f125fe33491a11dad14a62e9852885df00c41778d451e8125be4b78ead0aa23a9a4b7c5590aa63c8a4abc7a71fb240a449ac4610d6520fe3348502861b0fe42844213907e262c34391d912de0c344c2897f041a084c4ab893506062d3c39e88291f9525fe8ec8ecf12dd252636d832c907f47648d3483d85f63a8a186c83f107a262c8ec830d12dd20fe8ec896f107a40d44c5483d907a261c8ec8f4b12dd20f68ec896f107e20f44bf8949214e306c4ab497fa3b225bc18283270d0e26244a491d912de0c1449a84ff1fae08643e68fd91ee217742f3904912fd306e0d58305040a306c0ff915908de0b628ecc2f51291435e3288cee83f7081c25290d722b207ea400c49310023022852d0a523af2ebc3e651a7a1c625ba6edcddb0d95403637787589f973a8c4c44fbb88ee11a40e74fb583561bb23c6c3e1221a1aec3e646ed83f6403410046e185ea469a2d1cfcb089e3fe424f8f7e819f155406740af8b4602ba1a4c38b069d0886252851e81a309842ed40cf88762dac7da865a819b04bc6bb400d887608842aa8331019e3d04066800d0dda1e3c38d8fbb01b60602066c0cd01a20d240c040cf88760cc439f87450e8e1b8438d878d0302033c7dd42278c9a089a403c033100e01fa8eac1ab0976135410051d3882a47462518516a067126481941dd83ba07e2609c125043e30aa378c6d70de11e2e3d38f8b03ae304a1e6c40f07990d263c58348a39f0da41cd51c587560f6a79fc6190c3e3cfa37cc3e30df1312e1f18c4aa387027c64a51b98bce43c28d4c4db09ba137c5254807900e08ca37fc4930dfd468e26f91550e561f3c28451718926339a8b3c20b1f0145061fd80d9115e446e88d81408a9b15341be808322820d127d8cfa71f350c3e18790348a07124c2c685031f6219ea8acc1d1039a0194021913a9e133bfc33c8f08a22f445c77f86171df1445e30d86191e61365682b8f769b1b36546c6511188aa118c1c24f939f26097a887c49908c606d41c245b98b72097a880d0f51fb6302287ac493056943c63d38fd9079119fe24d82dd0cfd43be183832aa1cb00d40f180dca02302a40704d9584e209ec13c8dbc9b1b365413b827f1b19365674d82751b2933be34684e90d9e1aa2610c47d0c8122be26e83fb0a111aee27884dd0f25115e0518cee8787115c1e1879c897719c436543c987960f242309010879b0454610820b0986131c1ea848103f107be0f781ed08c6119425c84bb079a40dc35d47b187460f9408084e501ae075c0f487b10e6a1ce43cf8713115d435e0cf820703fd434e1078c48a19b0bf40ed8493199242e46728f8b027a43b2865c173036e3da2852c1db0d0e429415a4bc986060bf4584457b8f4e3e2c68144518e722f243d68451079512ae1f7857b0f9a12aa85fd0ef169d31063678c409843082c610443d891210f2595c49316551c5e24587168e9b125c3a645c187e2170285dc3eb21ad41d60d290ba937b125c4de4fc3891e3f0a838c3df217d06c61f181b08d9341d43644ff788c21aea5dac35908c2432c1ed4baf83b63f647c58687176912be18085e7175d12ae08083ef20e20ad425784ab08a207b48028ff68f6304043d883c885a704041f790710a120bec3e686cb1f161e9c2ee82d2a0f3100489c507187de14242bd87cca00718241ed4baf9f163f6435b86b909762eba7fad003037537f66b081371bf9301e35c8461180d15ee3d38f8b020207bc0f684630af53ede1388eae9aab1a348b591570c0e456237dc5670df5165e2058d548b23165c2c84f8f867644027bac765055d3d1607b8fce8b23))) (q (q (ReplayFast.packedGroup 6 0xbd4415835b002e008c00e889110620fac076887f074622c444a8c09104a1eb436b8d79078e21ac07b9099014a21348c4807b025a3452458c4f71a4d20ae45884f7105522c620c8891112a3024413873b21621b5c435822115562132415d0b109d217a63468ee48b83047c02d40fb80b603ec08fc2f510f503ee02d82f501f6170441d805b1122124408f87cd1fb2302444a85e9215517ae3fe88948bd33f6460486cd1129170643f82f500b503ee42d805a80e710bc19a84a11315016e07d883700b621544c388e500e62274227c20323e101ce43b90a7188e23c202dc0fb106e20ec199807311d2232446a805b11ca236447683df089e42c444e444f88320ccc0ca90eb11e21b4c40d8b9f1e4d016e4748333119223541f3805b0666232446a83e711da126c275887703b2199422781730fea032485686e0865f10641058d3c80e7183c07d883711da0cbc1b9914300e614fc011811306220a645db825e80e722740398faf11e101ce44e81af00e606bc215900111c910ae27f821a865f23b424d81af01f620dc46a8bcf065e2afc8f1889c865f20ec5e788e507da23b447886870bce3dc441387d5221a2362170c31523a903ee07d82e1065e13a434686cf05c213ec214cd2d1dc90d9627d84e90d1a1b3c84c8ee4865f03ec170832f188e2152197c8ed11ca124c41d80fb11d20fc443b84df0a0a1f347c582e1122a2afc44e42e1907623b447488f10bce1a1c7b888210a7e14ec306812909e2005c011887703b2236407683a301ae13945d2879c81ff0fc424b858d06b6170207dc83b205623b447886690d0e13c443b81d901f623941f7849309be14141b287cd0f9e0bec3d38fd90d6617741e182a101ee0f1c1d188d881f721dc0ec868705c223541ad8877025220ac2788333065e005c01188d901da0e8c1f280d709ca22c45be8173209e1ca43d391510ef60f1c2f585e9085210ac5cb80fb01fe0cf48d248b191b213941d184f111c22e7c21388b11ed10b86199833505c1349e34684e90ffa3b92675c4891a190f2e080868707e20f2a48ac1db1fa9016e02d887692271f3408f405b91c205f45cf805a9223349c372490f83b6076443548458746076c27884e10d061ce439a8aab1089243644a891f125206c447f4739832a33aa1e5c73d10521ce43d685e706063fdc1e5490185ea213247ac2ff0d6d23764228ba711fd229617a88948b93172474146b78d0e179c35b48819fde3e2c3e682f51e9a222242dc2f5111120ee41d88dd05ea220241dc913216a243c877885b1102076426f90e3122a361c88988a50f9e06ac3958f4b1b16244441d88f5121a476406b890091eb101488987d10e421e64249833309d619947f9849f11ea45dc41f50efa16a243c87189151102429c45290c9860e42ee1028326a16b305442d89131102438c36d89150a561e6c452509b841247c2647c4fd0356323a264c4cd0992121281fc49121693e0e88d8504978f131c5e34f8189d63fca710c1951c41173e2ea85ce9e1f13a428b4ea38ce21b7a2e0c5c12119341e0968d068f4b0d6c19d83a32362426c1e343bb8f4a0eea3fbc1d909320cec06b817d0fed37360b983a68fc71a1c7518fdb2225088e11185770fc528662f38956937f082c620486d8b1a42a240ac6cf1f7d05d60ba9001145226fc18c86e090271b6c3cdc20d21dd1b9e830829c82eb01d40ba86e1144d05d60ba89be8ceb0d6c1f485e721923dc20bac2f502e90a7e03d858d0806407440988150f361b9c8fb41758cea05d450c91fb127e0a7c01682dd1b9a1b5c4368a249b9b19d40ba8a19053e00b416e831105fe3c3a14fc1e70db60a7a50cca051f5e19d24dfc075005921b61548ccc8ceb05d44cb80750dc105d64df81748703197c8f341759b9a3e04513866910da21c460a802d094a13a45d790eb0fc2202c3ca87b30ff2118c07c8101203e287c5108f830dae2894154838102ea286c28a834d01460d9c33a4381833606642318455080616341c0897f222218a401985550ca628627c1c51707ba10342038a1d144a286c8c0901c9f0326fc439886f03f628124dfcc15137d39fe2c68e7e83f70c440fd4dcd930e3054370893e853f0a7c8774c078a2a3baa35cc66905ba40fc35c4abf83563d5a3d8c6d31f051e2e7ec87a70bce0fc460343c987ca1e2a0bac3c902ea1ec253ac5e7125e3dc24e0c0f7185524be61a916310410f261e486e114350f2660a87b083df179c1e4810103dd1ec63d88a7514351ec63d8802d157e42ec4e0899709d23e040788dcd125d42ee55f84a30f6213a47c09023005a26fc49f8a271452425615491f29b9b035c1548d76957f29d48338a2494eb1ec44dfc2f500591ec66e689bf14361b6c55f90e321de2b042958a748f2306543d844b5a1761e4425a8aaca0271264809503382020fac1ad8195212a40ca710c49900f63882907ca7f1502163453a500da01a09622dec4c50b7917c62f885bc86130c2416c520d83d21f3422a8504a0e30cec8384ee58046009c0f08ee4853f0c64002820d053d2b2610a8ac884430844110506b89d61a34835520b809a35327bdc4d70d1a3dea904c4a11fe5481e137920696d700f45b548038e9e200a903c2771c85481652580d90425480e900920304ea09946ba5203a402390c1368d76a403098407851ff85ea294a8fec21100bd) (ReplayFast.packedGroup 6 0x235239cc7ab104619d2224cff30586112208cc17d023110a60cf84288d830b3c2f4c1c3192907be1f881ee8bc3481c72a450f80da161484642d389220e243d38912841b18c43178ddd025a3be207dc4df03ae0fbc08084510af6483202dc83b0a7e14ec02d80fb0bc2249c16988ab061e24ac30686870bce083449183ed0a1e210c2f48861040a224473b84df0846142425387cd191e3f6433386b28bd30fb4187892b0bce1a1c7a387cd12ae241a287c83b01f61784493820d12460fb402d82d311560c3c49585e70a1e218424a82b50f9a43c407b9136841b20ec07d85e1124e016c16988ab061e24ac2f3853f0a76183436d9025041a128c47e9115123a0ccc737833b120d0b4e07d889100b603ec1698923214e438c49542d38046009c0f381e100b603ec2f089271076005c19b842f0a7613dc60a85c109d217a4430891d031e3dec495817d0bce2aac70983cb042a210a0f6c42709121e3207fc30303d903ee02d883b0bc20b4c07d888d07da03fc2f5c7cd21e903fe7ec86bf21c6225207dc83b00b60b4c2498017004e137c07d83ed0a0a1f343e78fd91ede1afc07f86c105ee17ac0c78739075219448719091119917ae169805b09be20ec2f0849301f60fb428287cd1fb21afc3e88799078e13ac8a185eb11fe1634419903e8e73438c48f40ff80b6438c41d85e105a603ec26f849307da14143e68fd90d7e1f443cc82f7119a03fc8a188ff0b1a40fc0368ba081ff178416980ff09fe108436a46ff82e60d3236ac4a706660cd4051839681ff20ec02d82d301f6137c24983ed0a0a1f347ec86bf041e03fc253809f2386448479191ef0ece064407b917121c622b207fc0ff0bc20b4c27f841a8bd713ec2f540ff80b6083c41d85e105a603ec26f849307da14143e68fd90d7e2e9c8a180ff041e04a446e86d11cf51afe34385b48d730c2c19340fb8bc2016c41d82d30d7222a418789290d0e076424984ff002e008c0d58d8b01f62104482842101da1e3406b8b9a8d73429c871892885a71e2c02d8c150bc20b4c446805b10be1b6c2f489290a561e6c45442d39076016c16985e1182a1ae429f853b0d7e18342e0891f0db619a42f38cf31d0e083445346bf8bd2016a35cc5c110b90b4e41585e100b620ec39c81d9002e10d4013882b031e178402d883b0a7e14ec36d85e90c1a1afc35c84a3204a216416988a28d73450c36a817d10ce215c35c46d59c5238ac2c685e711fd1afe2f48435105a0e8c1f186ff0d7e243443345e989d213dc36a85e88d7f13a427b84a3179e409477286bf0d0a1a3442288668e7320b427b884d09d21b6c43f883909462f3c8128831121e21ac77286850e7120e6199914310f644bc847482d89c2138c43f482b982a016a3c5c5e100b620ec44481d91242240c1d183e309ca1bfc87189248dff13c43438a748d83438c43346bf8bd222b22f5c30f0bd117867a5805a8a1f016c254c305220d0b4e43f852b1215047e76182711d1903fe2c68e7281f70fbc1f6884080b703fc07d805b1076047c254850f05a6127c17a84ff002e009c011801d109a021426d8881100217ac43542d389fe0bd442682dd05a619c4647821b10d6433402f883085a7124c1998335112a0b4c17f84ad082e4302254c42f066a129c5e1898b0952143e17a9067111112a617a82d3906247a444a411f81fe03ec02d883b085e0cd416982f5111a0fb408f884d094e262c8808894823f20ec02d80ff05a60bd444683ed09260ad488087cd112a3e2c7f7811e85a7016c07d82d3179e216a1b2c203033e20aa169c0ff01f6016c41d82d305ea2224446883105520d9442682dd19ca3334435836311290d961f882a906ca225417f878b0bce1fe4314858517790b4e07d805b05a60bd444283c7893e0c7e19984eb1c390b4e07f805b09b60bd44188801112a1a34338883b09b60b4c08fcabf10d503fe1e3805a81f7016c1e3831f203e016c07d80ff063e216c287890109d60b740de811e863f03fc07d911d0836016c1e38b2b22860ccc18f88fb1242246c48284db0676343479086791e210c7e07f80fb00b60f1c416868d2146245488e841b1656450c41d8333063e16347908f2f0d821afc78e82fd0bc21bfc25488a28dff442c3cb83888bc3354448c431f922a447420d9143107623e447b88f3070e136c1d187cd0f4e17847d9846308c203dc41c8ef31e5e1bfc360831f1e3920e647c88f7070e1f4c22387d10e421f3c3cf84db1072187c77b86c10d7e3bac17e889f0953323c62384a890730ef431380c9055222c441c4915a23a106c8a1883b1e622f142c688f711e60e1c26d83a30f9a1f3c3e887a70f3e1c8488b85e11f66118c07b8ef90552187c41c83bd019222c60af806d013a34e442b482da23a106c41d83330a7e14ec30686df1e6a3c9c2f38b8c90570c5c68b46b98bce3cf2214c2031a2d03fe07f84f709d21a3436784288b830ccc8ef40ff81f6016c07f850f85ea223207fc05b01fe0f1e17a889081ff14fc07d853b0c1a450c02d883b078e229417f85e701fe143c17a887b0d722132287c21123fa39fc44f43c780b603ec29f853b0c1a450c41d88a50bce03fc1058e7f023d03fe6048825088e1eb441187990bce19a427883c7023e0d6c1f4858d01fe3cf47978cf1105a143c28a874c878f0bfc35c811e81f7016c41d80fb0b82)) (q (ReplayFast.packedGroup 6 0x88c120803584ce130411680ab04ae0894266842d05ce078c1908a21005a018401a86a880c300b42168ccb064e10ec0028859198900d621681e3144221c401a80c9099e132c2178433064a0a5c0308c6d018e439449f89970e1a056c0bb80450a4e1ba213ec0c904ae0b9c1908c29065630ec1928bfa84472f8c01a8be30482099c17381e31956311414b8bc10eda1f2438440dd806e00d45ea40b385f208b412080dd0446240c5f5826704ae0324216847308d209f41d98be701664614023839c84fb2fac116890317da188c1e78ac70c5e2fe2111cbeb0192099c12b828d17e20ed45fc8a1d17a60b9c2d386e081bb078c13380c904ae03741468a1d05f210b41ab827d057e346c2d28cdd19d2088c66745a5876623da13ec03504ce02ac13e813b076a43946198cb10e1909f62168cdd19be30b413e83b7026e333c89e8b6c86af099c064825701ba0a3417c8b710b0a28742168a2108e611a415f8d1b072a14945138a1b0cf20cec66b40dd85f208b412082670156095c48180dd19ba0b9c0f18cc706ae0afc6598ce90cf208dc513435783c600d40648289185a1bcc67687470c5e1c3c51290e505523034192832a81bb0be412081e3015600d409d826701ba1c3c3b1822d12061b6465b832105550be612082eb04ce02ac12b80c917c2078c17c8ca102764394387876306ae169414482291206328c36cc623055d16964378ca9120618bc651862314490d5e65080c9194a0a344ae42f985d62f8412082e7193a099c05580c906ae439438687091f32169465280af05f1169631882570b4a328c4818229051214d22d2c6eb188630bc17c4357825a0be614b8bbe84830bac13380ab0482329c5f0835703c61d5c3bc8c9b04b30c8417c424184b208dc1338259057e02ac2d28bf504822f5a2d3c32517c91696216826703c6288412b829b1a36149419083050059149665f843b195d096613380ab04ae14945ea8c3718760b9c1ab8c290eb20a7438790e517f604a409d832503ee096410e452584ce00dc292873f0de9149613380ab0e9e3e641ab8c51183a14947cd42598a2a30b2111c2230ca22492111c02b04ce09242aa8331015608a4216847708d2240c11b8259044605cc21d81cf138a06dc47f8b79048315dc7d88356844700ac13380ab0b4a169c1ab875b04822d445ac82bd044619345b1424184ce02ac09b82408b4b11d423b901917e909665b28cbb04b23112120c3210b49033e0028b5480c304b45d9402b8056307c489806118b200ac60f80cf18de09dc48840cf921a316462f8321048210b41608c6500c22f6423b846918ea033c21d855513aa200c0e7406197b200ac60f82410096316411484cd085e10b42198477098211a462f8061057e31d4067892118ca10ec2aa8927050e200c0e789c50d5227d436c867913e631ac15389030dce084a401c2410056307c114890704922ee46358c3f0cf230bc401865a924f00ac60f8061057e249626684c10d5924860158c1f123710b468d40cf98be0904266842d0982033c63282c10d59033e63a84cd09821ab40158c1f048206dc5ae8c0102a606bc14382491ec631ac1b98679019d0186030847508ee0b52120c24118b22e3c13a802b183e08dc1248c5f18d6246c5ec81e312420afc63a8679144d248623a847705ad246e0158c1f122711d423b90188483244c18c8c59171e09d40158c1f08ee11a411b823912360af462e892103a209041728c62924310b4219818e92372d7462c8c5f171e09d40158c1f08ee11a45ec81cf03c624560db919292272e3c0158c1f18b209d4488cc5f064208dc016406180c23002487c0470165163e2a785730b1d240e2be8902921b1a7463c402b805630fa481c431085e156c55b4241805a01861928c7880770164098807e805700ac39f874f12063e6c120857700c231c414b8bb8805700ac216803a920711d423b82d8807715642a98c6518de0b045c78279229500ae11a802b006200ec5ae8bd912063002483c041085e10cc05a919c920710b421981c3031d23fe5ac81b717ad11ae234846a91fb23f447f827704ca36b247fc27511fb23f413f826f1b4123f66de826d1d8d23e68ff8afe91ef0ed466843d187a20f4a479c48b20850f4627c847307a2135a46ecaef07ee25ca466c47f05ad0bbe2bb82ee8e5f0dcc39742598b4e0962458c5a7015609660588fa704b122b60b6818e915731dc6db4141854e0502290c5211e8111760e191db0f69033e01e80ce801b00ec006427d806e09f21e1c45d07851536019854c90bf0fd442f48a985fa4292256c4930959229e24c8d7a8c0b00fc302411989120462215c1e7085517c634a85f09147123c8f2427384e64522134c4dd19d502be13480ae8753123c1d4489f8aaa2daa378c4e90de122065e8805a8b7703142dd41ad892e06b242fc48d1f1d1106246844090bb13c48a8485b87c632d242cc0531d01002e270800a90af1244630484589d23e92421c6b3206e47b2420c4df122120ee4b182d8907301046f346058ab218141194833809a0b0483d872e905b0f844c1482b847233e489a42ad855a3eac7cd46c98c163dca35ec3170c1604943648f730d7a376a0bfc47f181d034e27180d302fe07923d5c4e90a3a3c3c25282168f1711bc850414181aa0502052c017003a029401180ed10aa236443b88371fa2) (q (ReplayFast.packedGroup 6 0xbec4f489198bba06ac84d88ba80ab244487182f707021a5402a88ff123a2b5c0d583072136249202ac3191fae1f347ec82f700aa088c14f81d91232426c10983a702e60c1c0d58fd70fa21e8c48f86690e46424248fc6950702247c49249198d2a0c14767821912322a8c8538b4892333f5c3e68fd912322a9c34386690d6616d42ee9039153d2466853819522e2247c07b891785320b4464a825b056e410202acad9000a429c34386690d6629ec02a8915824a30aa488c92121c62d1c48881ab060e24541c08919122e249641d8c9522da47748044915922a1ae22bac5750e71210e2f388429243297c17b8ad292370c14360491193e224445a24915842a08244f88b45168e24467d78aa0910b299476b8a62910722144418c1a921b2ebc3e68e7d08aa114c87449079ffe01c40ff49038ca2140a0d3c4df034d03ee54580fb160123fe5a590a7154923de54590a7162123ce19386c183463b8c3604871860a1dd2437cb110fc62c3a360c723046e1b0204bc09704951e6e1ed805a89670fb4878429f90de12cc54b879b040a2784525829f166e0c1c7eb87cd1fb206ac1048871167a1a1c59d86690d6617747a58b390d7e2cc445dc125102742046a3479b89661ae454b44b3853e2cdc4388b3d214e292a14fcb3b053e2a5c45d89e110e23ebc59e44b1896612c214fcb3b10de204c14f8b390dae1e6a409c8bb13c20b744098af6853f21c459e866909d20a7c4798212853f21c459e86691176278414f8b210946409443748f3879a459c5988b21218e1ce245dcc1510dd21c6871886f95ee0bd4525484189d2469a40cc30505a1200e7d08448896312c485e46b786061ada3ebc6bf074624ba3e4c4c321f51f16188908a8f7f0fcc89c47518ea209c474c47519d3e09d46cb411f823e09ac3a8478b801e006407947799ad2342c0db8db28ec73c24774475b9b6e09b476045c78eb6171c765475b84ca09d46d8475788fa0a6a3a8c11f04ca3a5a3a5c74b04d609c4721474b9c62099471747339d221ccc1328ea087a70cd419b83d300b51d0e3a1874b04ca09dc747474b9d3609bc745474384e209ec64f47098e1236cc13b8dc68e1309fc13a8ee68adf02e42b746eb8172097a373c4e111e51b6623e86408c8b19142be86488cbb13ac347865d0d5111f62fe805b08f91a5600a8025031e33fa1c7c021071d18d6278915a8b9722ec13a82651b5d171e1368dc28b4f169c5ca826d18b5169e13282751721004e00f801301e5169621691a0873f01c41cf456f808203ca2aed2071c9114b60b781e08487092c29681530082090a296c24b0532054c41c4527827a04c46fe45258f164082290c195092a210208dc11b0f5d12660d08e22885f073c0e4819f0439108e8da885e876b184c30d8e5486af22b416343499e861d4a195c1ab062201da17ccbdb1f463dda14bc4990f321c84831838284fb394c69281371afd099e03e874b0161096629687c4848313a46184225881e3562111c7bf1032122424789fa82ef1a4c34a8fe920c903761ff90cb0379033e115829a815f157c2ae8ff28157137c3eb40618356044c100405595aa2b342f38ad8806b00d4112869d015e0b3a01ac225015e037413a80cf0dea1d243f987470e1e018401a802b04560324147824100aa088c0bb8259076a0edc0558ccf03c618fc5124177885a157c12c83b502ee0d3c5f5859d03c6289212cc5530b95088e30a862117ea338c0f1822314390156064828f01ba10b45f88cf703c61db45e58259144a186c66f8177085a2884217843319a228742ac833b143614841c982a900aa418449f4259885a18fc2cc859d19be0d3c2d28a1c848302bc126422580c202bc06e8275019e1bd439f874f1a021d0c62a4223885a0edc66a81778abe0d22067c0af049a02bc13a80cf00c230dc619861518662f54064828f03c630ec512863f12ba30b2067c0af18761a7416740af815e133423a847709822d7c35640af815e018401a802b08e611d42c18176815f02bc48d8061044a09d406780ab03c6088c120824916ea3eec48a8cb884830edc30a8cd4844708dc51240cf80c202bc13a80cf0492078c5fa8b5117e218541114225849202bc48d8275044a2d445b48b7503c60edc06742258c1e02bc48d82230b4a0894667863f19b5089648d85a5076e337c31f8cfc844709d4057891b00c2033c0f18bf517e208945f385510445089609b87f31ee9033e11b8a1c815f11d423b8b5f006a00ac0bb856f04920a0c2d8822b086210bc216827518163eec7ce80cf17ae2f8c05780bf04bd033e21681e31442289c8c98525036e0b7406742238c2a16841db85c682ef08ac218842f0b62159c2a340c7a2f630ba059c7710ea102be5d88321025a3f245ab4061806a00ac23a847700c102ae5f883b717cd018614982d8806b018411180b305f2090405582bf046e08b413389250c62240c01a8bf717da19e457040ab81920184059824104ce095c2168477059e0a24126857d0c6a289405590b7170a3d4a030c60f044602cc17c822d0482099c218842f00c20c8405582bf124a16ac48185670a8e2fe411b842d08ee00b436d82530c122f4c0028159170a108a055c24104ce2f54167914b0e7e2fe47cc869d17e202bc1738bb1052e2f92030c22304ce018413e914b0e8a1de413381e304b1018611b82f9057e) (ReplayFast.packedGroup 6 0x1d0412380011e8125f63188166905b20b44be407f800e01fa59bc5651efd2c9e57c8b0b06762bb22fac5f514711b1626384c5062e420c362451f8946147a591cb23164e0fd459947db9f2e045c2fe87db098611b48494b319416282419d8a0e954f159c3994a95953a2a9c19d8a9493cb0bf41818a3893630c0c17e8afe926b279476b89b08bdb17b454347a98746179c1f187a88d6f1a1c31a88210d6d1ea6279879d0f52208449a83c490872bbc19d8afa8faf0bd406a80db12d5108e21187168157179c055474d87c61f5a33ac58d092e100c33488430e720d6c33a879902620e12258c6690bce1d341ad84b08e9b19a4279858d0e720d6c3a646738ce60b6255bc34b093e435455b4357846e0d5a596c17322a92c860a4829c8ec31a743b0918295ef10ec07d4907833e0c4416c846f11063e34587890715ed2c3e0c182b700f12bde73191f4920f0c440cf818903062484483807123ea11fc0e18c6695c3062487346018c02077c12f829895b30bdc4e644b38bce12ca16dc2db11ee27c4263805b1aa92b5e27184e5053d2b5636b840d0f552b4e2e88f4f1816473a33ac58d0ce92b360518c9486af0d5c8484ac786be0e5a483c19f0622241a37cc3011e921be441384630e7607aa33ac5e70c521fe43d38fd90ce92ade857881e88bb010422e4ab587a6300a497c203125d2a960a48de6861319c4184495f8522257a2a1c3350a85149636785248de700c43794839828e20e2030c31100c1228e27188a284e7153c1394a3180aa28c2017c92f005d06e624b81b8835b100c0d64aa3855247e2550c3031ebd2a7e1f58e208b0f161c5d581311a0d2a5e273849d051e0a2c53dc0b9231929d65b7839c94bf0c4430143718ce60dc2525c12d1a3919ae3358fe693f70c5c0bb40af815e167a4fbd01f042d074e0e986b693e319c436440918406067c7f080908f7713e433987ba924f0e8c4f845438a66150c493479b8d9a41aa363c335066e1e6a0bbc1770d8d27d63329090903f3d3c82841fd82260c5c0fe84c7103d2116857884493e7124428349f187be34ca4f4c3e11f9e27863cb8508938b014c1cc49b587aa016a4c1c47103f1088620c82208c8b191428c47a589160f7c3d2495d894a067c10383111fba30ac7c6812500b645624abc65122dd252602d9060925f02743b3479389e21e4a495c33b1f8918de26384d50c6d0b1616282c692530fcc843492788fa0cdc7d6805a924b133c1004921833e40b248ec83b201523fe0dd813923b10b1679b82c491ef0c447da48858916466a441c189202921be17b8a8089070c5c3648125090607fa365c68d0d95204e85085d120791d5e0d48c528ddb182c02d8fe88c8b131c0fc45998baa16643244603976e0b442c98599057212f62a3825d0ead10e617a8055161e12f407d84390c0647ec0d5805511c2237c4ea84f70dae419c57586e1108a175c48e84cd0d221a3c55a85292306308432285110afd180e02a8b1100aa27547d78a8a897b0bd430184bd00aa2c3c58880551616137c88987cf0f9a3f643d38669053e06ac18886ed03aa1a1c35985dd102607fc8f880f7024a084c58083c322e5204e02a831103561bb40f982a08c0712f43fe80fa897b015425e82f510dd12f681580fb81f6015417a8b0c81f7015407d842985ea2c3a07dc2f5085203ec02a84bd1516238446f81fa897b015407d8603162210a48fe821303ae129433484f321d23b5c5d7868721a21f840c8845b104e1e543948b0101ee0a7c27283fd209e12f40b983a11eba2bac0e7858d00da4442214c05516160a7c3018b110926442c3e68fd901f6220c0cf84291616124c88587cd1fb20fe426f81d91e161f5c34382fb16023dc409285dd102510a688f842891070154437c8f71615180e62380fa8a4304948408f5c81f70bd402a8b0f01f613a402a81d9161a27548008b110cd233cc545829f09ca148410983fd0fae2c040d584e911c2237c18881251856080426984d505b211fc33983d507b6145430191830d511f5e34384f30fad14861e691671602216c57540fb80aa2c3458788e111be275458584df1fae1f347ec82f7005a03ec588886f11ee1afc17d8b011826045448b40fb80aa0bdc01688e111be1a3407d83150356355426386ec81f719c402a89d516160a7c58683f909362a2c10d8521032a339c02f82fb01ee084c25d8d4b0bba03ea055c3e31f6501560558055110a220c50748859e9602ac53080ab00aa305452f829f07f2137453184930a0a1f347ec90e311090b5633682d483a343fc14541a183420742055cf4b01551bfe6bc9005077d02ae02a90c9053e1bfc10980ab0d6201544908c1515420bdc4578a7b0fa21e8c1828ecf11fe124c36049218156015460a90a700aa2ebc40582f7060a2b4c7678b4521d6115436046ff89520152055d0e3053e01545a484a901562cb410980d7182a2d1c55383f90dfe468a055c213182a438c5a3849101561f443d182f7060a2b6419386c11695247e6e18d63026a377228fc4070a3d015603a8054842b08544a4491d853e084c06b807b1b12477469449199a8e1082488c0db22d101567a5891104460a7c02a8a6314c2442c3e68fd921c622145328a0f0d0e3c2c2da8f7105f6246452a40559222088c14f805513ea27cc88587cd1fb2438c4fb90a70d0e3c2c2da8f71136a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8a070c68703b20154213804309be13bc7a687cd0f9e1dec3958f6f01c226dc45191d907622a62070c1d909be1a1c2778055084e3d343e6877b07421f443cc87a30f9e3dbc3958fd90086062408c88a323b20bdc2aa8039076202b4070870d15361e2433481bb0689062634389b90cd21afc4d98c3d022e26bc49a8bb5239a40720bcc1791fe1023604c8b0f033e0c44490807123ea11fc0468c668087010c2a18860808708d4021818b094e22ec24981d90616137c80f80fb078605cc0c480a30f961fa43e786e10ca21cac7b78723087e0ce4187823707022b4c0e843c38086277c0c542358086062c253892e831722ec249830b0086137c17a823502e6062c07d83c31cba14143e7872b13d60d7457d88bb046a05cc18583c305ea397426f84930a0a1f3c39589eb0b1a278a4f5c1d905ea25a48278ae693c7010c623804305ea0c2c1e18e5d09fe1b7c4f19143120d278e2128f30846b010c62384ff061622ec24980430dbe278c17a8e5d09be14143e78f6f0e5607640d789eb05ee00b411b90910ca227d407d80d3087a10947578f190ab22d9c11a49eb906e241a4f1c2031a1d277e0cf8b8491770c2c17a88ed10c3241c0214723845a42220e8c1d1051d0f0e227804286170c2c85d804286eb184477b42db8bba412216ac1590729088e11183f91735088e4f183ed13bd010e0d582d5008613fc11183150ce20b6a187c2f511b2413c41b422383b20b5402184ff05ea0f0c2eb88f709aa18dc8288651044610e4213811913ba1a1c1ba8c13061d0dd62698374878706ac16a804309fe0bd436f831111ee401c5e382b910aa20ea1bacf97061f27443c689d285ab010c37042b98ca2199408c80fa80873d9c02141a78a863e3452f414185720b52021c30f09fe010c27f81a71fae1f347ec8141061613c439186670bba0bdc4308ae2828313fc0a080438086069a0a0c4ff034e0f0c45d830b064e10147eb87d3088e1f6438a8375092a0bd40d587230bba050400281d9172d050615381410c4e03dc2df900b040122ee27f81a71fae1f347ec830b09e21c8c33388ba878713fc0d383c300870dd418580428fd70f8c50c42d780460b5a131c6cd0fd50006131800093d3122c8ba49c3936a41d24b2c9b51ea90a9617a82a48f730f7c3dc4937963e2c9222ec15308b924ce02a8a0e8a8715142a1483b9f1a20ea48ec4dd13d1010e8488b8b02da08b40d58c9505b2010c2378071115a080418f891c87870c2c1e191e112cd0dd6328866506e906ee7eb87d10e421e643d187cf1ede1f3424a84ef07fe163480e910f03750f0e7eb87cd1fb20c2c8f083c30cd21c8c45dc5dd10c31a1c359472385a20adc0d586731f1a0a8414d8f9300e214bc41543c385ee2592038c12500b601c20d3c1a7140227fc3e587cd0f9e1e9c7ec84df13fe19a484d830b03b21a1c35985dd054224dc07b812513d60f0c8b989e2834f0c2c19481ab061619cc7c68381117624cc0d388671e9e325411b82d120121d8415b8041201601da0d3c1a70fa21e8c3e681ab061619cc7c684fd10c2124c3348723176e325416c909108de010c1ab84eb063e2adc057486183560c2c3398f8d070221847a789c30402402c3b082bf05a1270e07b812516ae27b2499cad9034e1f6438a87cd080a06ac1858933127708040ef8939854243f414c493381ee04944e148bb83560c2c84d893b12721a1c3e587cd1fb23dc42da85dd117624ca4e1c14116ae270a5cdc3e113d52ade2168381156d2e5e5658dcd237d259e17b89668f7b0fe44f343758232015204cc4a7013106ee213817d11461ef41ba81ba91cb222417a88e4972b285c17a8a928ee30fbc57a47038ee21c0a508ca8d05ea28425c8c2f514252e3e40b89d8971b04944a34a819502429c5134b799c3e3bbc21d8f02837301ec0dc4b7589ba03647c14b7183ce478a5b7c40300f61e8c3cc872116dd037606e81b7202e140a5b7c1b90359204630591608f730cec270881089db28ac2768a44854b0a94151894c8133068c0c48099039d0eee3dc84b907752db67ac91850c912d462458b509497292c68a481186b6204254fc63514b5203e5948d888cef10e453144f1835640b225ac35b07d613c424d8195020240cc54f880f0cee12d22fac5f5146915d62c683e90ae92dae247817d037521f646b82f510f9283e54582f5141d2da64aa82f51279282654282f514112d964b482f512852d8e24b90528d6f076c35b4b5d85f63d825acca131f5e2692555c52f20e521b624b886c873f3ffc1cf41d383a62aaa5abc3f123712d5631783d296a313848384b4b826a04ec68248b78272357a379c03106fe22dc3794b49832a1254673498d905a26325a3c1870e4d2d160fa821a910f0f941fd8b0283bb07744434b2f96320bd45364b25964a2cbc59f83df16812cf607d8a6096772c5417a8a6896470934125857d22bd2c7e58f8b2283bb0bd447141a5834a07724dac335066e26d23f5c7eb2141204e2ec88128e3302e4140871896730dcc2124b13929a0bd44b9481785ea26923f3cb1305ea299a291c46f1f950b5e00b888101d9049e114852281cb2f2454440e39a92080201dc37d007501a640b82d68007038c00180e480cf049c0348067024d1f961b9841e8b1f0dcc1a945238ad611f2123c0310a461bca000c54f0ae6163c3f287e70e9e) (ReplayFast.packedGroup 6 0x1f4480f879900aa0af45c28e15148e01b442f8a5282f7438c09f8201142e076c7a58a6f095226a4538819502f643842ca830b01ee045c0f48a5d1f160fb42f5430b860a0a8414c84b30b6e165c306417b823a438c100813f09520c1450b89a9032a29c47a58a6f03b6291c42b87cd0fa63e2c22381e901ee0a842ee817a85970c1416882b70496094c11c845d05420a6436085b7181504fe09f82cb09520804343866905963d2c3b0830b0cd20804182834322261f347ec86b30b6a177481c8a0c8687080426e8a0a86173ebc56842cb840213fc4388f4b0402438c165865309b61952165c66909261a1c08e820104121f347ec8baf1e161acc50982fb0bba101415382a101ee2dd45054209868643d209fc2010bc1047610090e305b20c1476f820921a604745148a05144e3ebc4cb411d85b208041828edf0412434c1688f4b21c6032c26f84eb05960c2c08e8a830cca04fc7fc430b94fe429c571420985b20c1487182011e96082406584ff064e0b6e80f8218823b137c39186871b0e1f2c3e68fd90d7e3dc453c85dd09f20a8414d811d1f2216e429685a4841328a45028a25121a24fa100c2d906320c2c1838f8d209a140c35c8209040a08044398a25132e24fc3ba80050d0e3d1c27587cd0fa23f645b786bf1ee2286c50f85dd19f2049407142018d7208242818307209a06ac3398f8d06160b64100888d129a1a1c1688a6d0cd2177c3e68fd90d661774150829b1f2607cc29782b710560caa100c30703560b6c10081df09670b6449c42db8d720824281830b09fe03dc16d85e3171a124c1f684b321d90b6e07b86b9040a0c1c826830b09fe0a9c8a081250ef60b6c4d3477b8a060c2c7a387cd09662922281d0e309fe0c2c183904d14de0b640f3909b0a0606ac3bd893a8f1316dc150477b94520a9c07b914114a51dd616c8a268ec3284c67989a48e4b29c42f0ca151b0e1374528455d8bc209942ae42cb859626aa391ca8115c91ba6374827104f63952374ce3104ee38da372c27f1e091b860d1867305b2092c121824d014645746c646d19aee09c46b842d585aa0e6a174c2bf05d11b062b08f8885b33d2c16c83051d9e32548d58bb71f1a05348a18916827f05cc187806d027d17a67b7872b23b2391445144bd87c61fac2f387f90c49117608b894887630ec455d434187fe399216cc0751d9e0d0453983071f1a41341688bb7056e0b6400b805b228601c465e896485b3325411b81ab05b219b43398f8d107612f42f4845d06611a5685790c48bcb0adc16845df915e293a16dc49306160c1c87185e50bbe39f434387cd1fb21afc7b882db133d12f61c08f8d097a17448b643419d9e0d0410c45e98ec20b3a1a0c1a3060a19cc7a585e906811a0680f80ca8cab407c02a4653927a361c4a845038a0626422f2c9fd061626a22f1c94f0086263a2efc9f906162692281c95b06162542277ca6d121a29c225ecf8d046e0b448e0824c826346245258131026e358a1b5c08f06d512de04581a0887b18f45aa43c3859e05b416340e381c612041b787fe81c71ebc1ed84d301c50ec60ca87370e422daa1a6c495093629a21a2ced31e190d0e1fd8405149d0c3e24a81951fea417a174c2bd1f4211320dec2e910b905a65b787d081bb0ffc2c681bd09260372065cf4b0195038626f8ab081970c3c07080550912032c0eb816916b60e9c06480d509be015424485070f9e3dbc0c490a721c60e040d183050ce62b2c485883b06630a3c146823f0e4905a606584df00aa122418785070fa21e8c85382f702d2438c5718345169905a606582f7214e05cc187834321c6038420280550912137c28387d10f32068c182867315ca05cc244834d05b22b047c386670b1a01b478a8502819729cc26f80550912038428386d102d21fa426f87cf1ede122421f855506621cac3e68fd9084e010c27781d903ca0e9c0658a9b15322a7445086530d0e1afc3bd87dd1ee105a60b9816906860c3a1a2c30511e50d0e18281a30ce60d068488bb7069a3d4a0b4d0e301c201541a2805502d20d04187817306850d1624484df0a0e1f3c395804303b229dc0f24169808605a21a1c48909be141c3e887a30f9a3f640d7804305ea0bdc541868703462e147b885df0bc619a444c8897241e1a0433d82df0caa194c3ef4341808621ba187c30501c213fc02181290ee90b2e4e587ed139908d68e38506837708fc25e419782fa1cd439b872b0e4223fa0c5c337187a016a0c4c22d04520b12070cf4b21c603820b4c2f714fd038602a80e102d212a47678189214e3d344c987d10f46122448d418981c205a425490a712cd05a607084a90086256402a848905ee254c1828ecf1e9a1f443d186c08233309415040e1808613fc43880e100aa04647a687d10e421f3c7b7872b0f9a3e2c85381d90912109c26f84ef02fa41f40ca8d2323b2228c17482e502d20bdc0cb803901520cc43bd83b120221c3448486e882331a5402a8f4d0f9e3dbc8538a031402219c431886502321ef418289e70312062c4f78117122d062e7a687cf1ede1f343d38f8b03b2122421384df0f1a1a2c34484b705d2040c08286e51fca066481485e502f20b2c1a1843e83130d0432a843c8233429c56c40e180aa010c07089bb12b63d343e782f71ede2a0c45191ab1529038602184df09fe03844ac8219107a)) (q (ReplayFast.packedGroup 6 0x2148bf833705b210242fe85430d8e08741488665010a13ac199920917e602920a0c017004603b40a085d702e9050600b802301da00140a0843d0b8d050600b802301da05d2077c0ef0282248a077c0cb01dd05062e0808481df224417a88ec81ab19e47814085810a0bd406a82b3051a03bc472889d214e23c2077c08501d70b6417b8004810b0354159828d002e009c011801d112a021443582451111035602d8333002e009c011853b0a6600740a080eb080e167c06a8891010a21fc43d912f06760c1206ac30702820bd406a80ef11d90c1e0a0888101de081206ac14101f60bd402d80eb05ae101c19980d5120a23a447d80d706761b6c6e940d585ea016c07584070282035446a80ef8db603ba06ac2f50a6614ec0a0805b01d6101c2cf82d7066616341828b9f05b2001436d80d51bc10c1673685151e5503ae44082b3136a0f4c14a80eb060a227417a886a860b0a340a0888100b60cdc19a87b7060e0bd41828894860f22041e982b3136a0a540758017004e23b44708307091a063c18440eb802e008c16c80050db603ac2e34309936a03dc43b8205042e083c69181d702fa06540cb8e10860f050444083330a7614cc60a86d5040a23a42cf88d50b1a100c5cf8f20860b0c6417a8301040a03c4448888d103a3bac42684030daa21ea0a0c05b081a0502159c2b305e30b6400b853f004e008c299801d1e9644842ed847902e90ace146805b056623941e68205060e0bc444a889110ee21ec33482ff1812208c3d182f3000a0c144ae884c860b2244551867f12ae2232178c2b311ca0c1c02d83cd040a0bd447082f1060a083a183c05b002e0cdc013854500e23d72182c17d03b20bd446a888511b10bc617a805b079a081419980170046081c12080ed11b222cc46a42b3851a005c0138023003a010c44a808509b6010c448880110ed0a36346918b00b503be02d84e9002e14fc011853305b22b242ed80ef0d5616e40ba42578bd21cd2107c90110a9081641882f5106d066e13d8ea082eb23f4146800482d313bc765826f1e0905062fe83d281e321dc41882a91119038e142910280c305a483c402d83560c4403b823908ce0942002c17501c6018417a802d01962b74078814114fa06ac89b80050565050603082f5005a032c07889c715ba3ebc1a540f18282018417a802d01962b741838205041e29f4182825701e2407c28140f180c20bd401680cb12c2371407c8baf0e5243ac0cd819908b63b5c410868706060c1427a81d9117a2304271879d01e22b1406b83a505e23692183c06105ea00b4182806105ea0c9c01642f181a64032159c30703fd038e07b806105ea00b40658add060a038c53e8dc504af40d456f40e380c20bd401680cb117e230c071414180c20bd401680cb117e230c56e814101c70c1c84d8c1b064e001603082f501c600120a0c25700c20bd401680cb03b22b7453e8141159e0c2456f83030d0e3c2c410877305e20acc40c43099f2219c4184895f0902110a0a0c06105ea00b40658a7d05ea00b48718adf0cd23ebc0a089c68697438c56f414185ea00b486884a912c101860a08483095601845028a2702ea2dc2030c141095600b41a582fb05fe28a408980610c020b82255c14101960854511448386960bec0a08483220e00b2241c48314520bfc1a544838282120c1b28a0489070d2c17d903505fa00b21a5c48301960d2c241c17514450d2e1a58a26889f311c5b8434b805a0d2c4cb81a30282027422787c70a05113e26d88011eae28a21a5c34b09fe05040d78b71140a113c51287fd145212ac3f1444f87f228721a5c4ff0282113c5148483035e289c5b8834a8907113c2978a28889f05042418a0509fa113c4cb44fd892a0ad43e68fd91e16289a241c8a90059050651381751446050424180cb005a0874071850309b627c44008a28890713f451484831022050227ec1751446032c01688010957137450e448382ea288c2558175143a050418c84fd0dbe177c2418a048bbf05d4511893f07f6124c88687cd1f163fbc297cc47132d13f60ba8a23127e28741fd86cd220228a20a0c17514460504255c0cb0059050649f8a23143e0fbc25587cd1fb205045148c09144d12ae87a8a26828324fc50f8a2302820d2e55f8a0482830bf425540e381c6288c065901f043d038e021896105ea00b427e842d0a5e127c18381ab0282435456281d900860bd401688bf118613f421680d709ca3514393834b09d6199456f8173031a151c85786ad0d0e07942d58f2d0b5a1ca456d81f30fd6038c567452f80860bd40168205138e258455e804305ea00b427581d9158a46fc0b9904f0e5a2dbc7a58ada8a07015401682f51441082610482ca89df099413b8ee089671f9c2e1845d95f20bd452643af85ea29221bac4eb22a50d0e47382f511150c7e88b8f071e7a188c79a430b85b63bcc77d86131df90b6e16d861d0c2e3c0216dc3751de90b2e5e6861b0c423ce2104c6190c463cca100c5370f760eba0bdc2651ace10ec6d3413f84ea09b470d843b1d8104765378b5914d9032e5398ecf027e032c0bd811d064a3b7c18f8edf05a23e347a584eb070219941658ff9029a054c15e82a1164636320bdc13f0196080427f82db1d9d04fe8718201027e285c0bd8951023a13fc7a5830505a23b3c5378edf09de086410481a30dc2) (ReplayFast.packedGroup 6 0xa9425b82f514da0b744d2901f14c2136c4004375854a12dc17a82ff14da12b43c1858506460a8c36342a5896e0e0c17a901f134a0bd4152849b14d90a9617a82a514d9098613086ea800b0dd400241d183a200120ddc1bb00090b6616c80048f7b402400241a7834e00123dbc2611ec5070613081c08bb7176c002456f84c215ba3d7c261205d1e6e130897c86af0d5c00246378c6e00123c9cacd000917062e080048b6716cc002478d952e00121e7c3cf0009151e2a380048a8b151400245998b3200123c5c2611a990dde130837680270984009438f84c20e3a3c2c2610f1509661308258869309841a4477b84c220e23bcd091000903d613080f484870984121477584c22a923b0c26120b9150e2a180048a7f14fc002416784c2059a3a9c26124151c9e84e80048b7309842dc446788ce001221ec43d000914c613085308a6b098429a43ef87de0012391cc9500090f4e1e98004878f0f1c002447984c211e2381c8c700091b8613087528d0309847c842f185e200122e8c5d100090a1e1438004847b08f4002428185020012142c28500090a0e141800484bb0974002460184c23d4212dc25b000908de11b800481e70984079425f84c2097a147c28f000917662ec80048bab1754002423f847e0012144c2890009039e073800481d303a4002438380ea2cf4226811d096e13cc0948601146a2bec27180d7165e19a424686e1094a1a040eb868721d643445d78dc51dae118c58287950e5203dc41081e50d0605cc1d08e151eba01b457788dd10860e0a340c681151d1b865978a35171e035c271842709e607647d786870fee47642f48a8f15de1ca441087931e162c140d582fb0a41180659784b70c020bd45278b3d09e6123434381db15422ebc8758dc50c6a1a0c3ca846301ee29641d082f31eba00145218237049a0fdc495460185ea2cf43008b8f091e2cbc152c2dd02520bfc3438ccd21520a9436046c7976e0012360d165000917862f080048cc315a43308bda823b01d408e8b128d0303ac84c411d80ea1134340821104161b0417a811c8d832c6c108820b151e2cbc7d78b8e8d03113403a8b2f00be1a04597805f23f62a3a198c33100091a0617a91fb1425180650986c1213112de58d82f514dd01d603a844d8fce0b6400282f714cd073616c8005089a1802075c4b70d8207340758a8f0d022aa2075c04301d61f9a0e6c6c1096e07340758a8e839b081c25282f7000a0b6447381cc8d8312dc51a80cb0db6299a25bc2f5096e29bc50986cf033e0c64751902c896f1b0417a8a130d620c6436386de839b067c44181cd096e060c03886d5930a00a2363c4e9094a146417a888b005d1b0635882f50632284c10386de8d2b00ac132826b184519fe27486ac8cab09d413b8dde8ca735dc13b8d82836f06dc301c60304ea099468441b7836e09d41368652836f1de41328da3036e359a329cebf036e386a301cd0b04da34d2159c60305663bea301c26504ee3b6a300c05502f705ec13a82771b9e378c21d8d6c827f04fc2e5417b96f209fc455413f827e05ec45545ff81aa09bc2f5cec91d7e19e476245e385b21ba4002402d8b6e0b7a00bc0170059046600b81188bc3005c34a4331802e0cc22efc0171849048600b81208377005c0dd408d802e02321cfc017073d176e00b8a5e84c7005c1314069802e01a22ebc017120d173e00b89fa8b83005c42245b3802e207a0fec01703f9024600b80908b23005c8fa41fb802e07ea2a3c0171025151600b86028657005c1954077802e01da0bbc01702ed150e00b883a8a7f005c2e7453b802e1e12299c017208100be00b802e8a5f005c3cd410b802e042a281c017230513f600b8d4889df005c6ca44ab802e1642241c01722ad119e00b8d5488b7005c8cf4443802e313221ec01722d90fbe00b896287a7005c64c43c7802e31f21d2c0170b650d2e00b913a866f005c6054335802e17fa199c017215d0c9e00b90568613005c81e4307802e3ff2182c0170ffd0bc600b8f4e85bf005c2a34029802e00a216bc2651921035677d80d51dcd0ace1378ec4851b3bec13f8dba851709bc13b8ec2841f2a1c17a8a0a840b31fc8618bdc831737a46e9843b1add050638182de82230504088818b07ca0fbc59f418b931a05064c0814107da0fc44bd4141930225e42028b3282232d0441683fb166903c676282751b5503be35380a58bae0012042c8b9000901ce17a886880c30bd4447405b85ea224a013c22b0452416c462800480470a2c3a18004803b0dbc0888c66802f0bc4042801d002e0bd444e80430b82239200bc023002e223443b808509d6009c0774023a03e021200ec0ef010a007402d8061004617045b8406185ea02141028073002e23a404284eb01de0f1c2e0820f11aa0184472405b803a005c04284eb01de21dc4468023004f0f1c2e0820f10f63c4c472402380e6021200ec1e7002e03bc29d853300460074078818b00be22042cf84bf043500760118877003a0214077881d203e083a011c01d03ce008c102802700b6429c472405b802e0bd447480ef00b614ec29982d7048223642cf88d501ae16346c0402793ee0212011c01705ea23a4077801d0cd2079c04284eb0666062c02f888111aa086c472920909be240a00ec8a511e1005e19a805b1572005c0118027003a050423c814100b6))) (q (q (ReplayFast.packedGroup 6 0x11cc234839704920e5202ac05513aa0bd44d046b9970609d4602453597be0e5c24088cc883b09d43b143d1a38a1072078c26d01e10a6e1fc84051289063e13a875a823f09d41368ebe80cb0b6408f818f00ca0f4414d44a98952366a299c75b04ca369a14dd04d053514c64168daa895309946ce429b85b2063c032811f05360f4619285c685370b640c7816f02ce0a6a196cb9304e22e22164d07704f23a9475a86791d61063e2d8816f031d085610a827904ea3a4a10acdb304e2363a0c7c2d91e9603420b7c5670ab60932032c2d900ca4114898811f0da101967a58064821718f42e3406580ca0b6410a920280cb1ae416c82590a6214d408f82890b8e159c35086990d3a0b7c0b385af065a480c1e8816f021601920b7c28905b243cc029804f027e0152085c2d924060a24254810b02d705bc0b582c882170a2416c810b00aa063c09f410b82161122254d1450867389c129410b88da127c20d810b07b50f4616c811f0b4e14c429a82590512159c16f85af0b5a169421980551a36421409f40658a6214d412c82890ace0b7c2d7816702c20594032804501420d2437b83d1126d0d2605e834b10260782196c2d90952480a08fc2d924020d240a98155107a0964298804101e602dc2b7838f023e0284299411f85b2047c2b382df065a1a8437b453385b20d2402092010952054c0aa883d10820e3c00989370a6613e4239883b065920f616c83490ef615bc41e862f053920f616c83492402054c19643499e960b641a4856702ce0b64025837723950d2616c8f4b069216c4385c70b01a10d261a4873305b11bde37b85ad190e099463446f780560994642453387ba1edc29986f7126d0d26011869d06920b3a41dc6a10d321e2a1a4c2d900460a2435086950a961a641a4483981460d521b7cddf0cf2378a091c36f02460f52135ce4704d638d241bc6991e8520c66d182651b651b7636e8a72905b09946dd46e58dca370a36cc63b051d14f62c986d884af075c12b8aba8a6f14dc29e453b8d5214ec353453d8a7a207a40bc5bb20fe008a31bc5b101a1132e2c2824e87cb0324147430d89ba0c3218cc491125108062658200852f06a46b94087895247f2016c22b00590076043801c85132314144413785b218da096c12d0cee103409486d706321eac099c40d024a205a096c677063204dc14b90670dae0bd409983e5025a294450a86ff0a4d0f964ce899b0dfe265209bc29720ce19dc36b82f5026620b44ce899b134e0f94270849706764464604882110461e7c3cc8f65236204dc778482da0ce1b5c17a8319025a2944293911905fe0cec1888f1a825b0b7424790670dae0c6488c812d10fa1a1c17f82f3215202941c085850a521b62096c67705ba123c36b82f5025a21e4294868705fe0bcc2e090a9014a17dc5bf412d867601ec0968ef082670bd4531829f147e04cc4d0866909360e8c1ad82dd0d0e0bfc17990bd215202945c34297a0ce19dc17a8a3d14aa29244cf8a5b06760fdc03d82dd052e208c60447dd86761f7233bc677105a1b5c20c881b04420bd418c90b120ce44641078a0916623c9c1ef87db141920b633b86d705ea0c644a28b69129e426449682dd20ce2d94416821322323c5a416d06710571b5c401c6610cca0be233bc8030cee3ebc0f382f50dae106440d82211342267418c90672232266c19d8f2707be1f6c4cf48038cee3ebc0f382f5125a1a1c0ed8aa105ea251418c901f15aa084c31a89468cef0bd44a7867720ce291233bc2f50dae088420c881b0cee079c18c88030fb6296a401c2f514a20cec1b983df100514ee347853a903f14ec19986aa825b1e940968b50903b06541808cd92329200e5b68f26851f3634147453f8a7e0cc23c6c49d09ce106431e84131006008c3c68a7b1b19205e2fe87fe8dd72ba417a8a3c8b2300ac132826f1919149e2c88af0826729541f58a3e82570a4c32140cd8dd603346ae813b1bdd033609a80cc80c704ac0318527026634623f3c40d0bfa205c36b87fe845f04ac11781330fce346237ac81d1de904ae09586f484f7207c13b827b1a55207e69f82711a5d207613d8e968da3207413a86d0902f045c0928291102d207636882791c61205e36b832915a9204e0b782c890231d8414148019bae09dc6dc47ff87b20f5c2368f788a4f1f9c29380628ffb322464584d68fcf149c5a5402d8afa00b23efc4930cf22ffc88547dd87be3c9a3e5c971008625023dccd7f04f238d23c1c1c3043d04ce09a812f1a1504ae099812a8deb37f409e88b68dd7394c6bf812d1be51a96352897107fa1132352c3fb07f225ca306c60f07f20fb41d786a507da2bd2300c2f51259167e17a89a88b230bd452245838bba1ee228fc495217d13f628f859e806300c437a412b8a4e37f40958db88597180416544b7975a09d464b44ad948e179c51e43838c5644b415a437594d6179c52b430b89fa07e2165c2f71465082618582090c3e0b2a152c58305bd032e0658a01102e438c4ec40cb8d6201d615280cb00e90a961528a35096e0dd402190a7151d0dd61528343089a0e0c1ba8a8f06e347240c38665093a3e04028807183560c441cf807700e21644803900b0a2a259415085ab06e218321bac2a507062c6425b901f1f5e2762152c2f5096e0a9408e8a6d1812209c3ea82f52226137452742a586ea) (ReplayFast.packedGroup 6 0xaa419185a501660b8a2d2c065188e0bd45388baf0ff21c444c3894f05e61b1c39187930b0a01b4293840310c218a467d81428a3b019417a8a1503b629c43438ad514a22a7c55044998d9e3c3a20fc6af1f2a445428e812d083d10ae0208045051d0ece032871e872301943d0430980ca0c241fd8770839f0e440c18499005106760328a2d008611720c1c19d0306073a1aac0651c9a0fe41ff85a485970194165432990163f6460442d986520c8416c432980ca079c10e858885b30b6413a827104ca372c7528c191da10b6603282d916e10c9603281e7064a01946704325843a10ac16cc09d0e450af6032821d0a65047e08f8830856f09742d541e38766078c21f42999bc609dc6e0426182a6094a0cdc19b20d9090e3e58dc280cb01941928a7280cb0ca436d80648223108408842198bfe34fa088c111039b073413f8800839b3bd413a8dd680cb019412182d914e60c9476782390532090c5398239064a3b3c16c826100ca090c40c82bf201629cc1928ecf047608e415e8381056e1dd426d8edf039a44ac3568ff90d220d5442c87ab04311dd626d832a853305d43ba829884c31dd43c482608487090c53948358dca1ec60b48c190e871d0c0cdc27703351eae19b90e0864b0c94767471f95da010c51546dd8d9e1472030c06111d50a9615284d68d273664399856f049519ae7db8ef88c6314bc1bd8d3b04ca350a2c1c2630a5e0de477f82651db914be77882651da9098e77c82651db101c6349866a802f1b7438f87b10da6419c4328b6504c60bd400b80710c621eaa131c5bf128a20bc4a3852f04c6160c10940718dba01c441a826310cb13a440a43a58ac20e9238fc07105ea1c7a419c2f514b11d4e199867e84cf017413345a585ea28ea28dcc190dd1145e28b81570a3511d617a895105ea081c33b84a5105e13a4017918e886310c434a822b0b620b7a02bc0570b490a9623a82a48ba70294025806500ae480411485d3006a167446480a1082e44ac419875306d20cca3a1ceb304e23c12196c28f0e8602e4196439f86220e7a431c3fd07f611323cbc7970f7d1f0687a85268c23184479e8f3b0c2a3bfa30fc0370f81184679f8f050c22187c78348619d723aec28a8e3a90bb11bc6e4485585ee0bcc51b46e58f961b92426c2751bc11b8677882751ba5194e13a8d108bff09dc13f8d0a85af17fc13b82d68a633b0c1368db881e303c429845338a6609d41368e428bc7178c72a82751b05178e13f8652840b00ac13282048a6735d41328d7684871b8429986e10d3a178c16c832504851b8603286e0908b1a6426b46e180460a3c05c82d90dc20b3a152c47308620a92421c043146121064cc804313ad20f60ec81db140d20ee50883f9041d20b63668b15146e2a448538b1c885310a453147cb84ea09dc6f2471f8cee254237bcafd05ea294237ac0c31ab51b0e2d680d08d6f19443bc43bb81ae1394442871706760eea012c22d002a009489243a987523dac8ec46018aae156479444db845208ac01141b58dea09dc1388eac81330264038897109b625dc6c3801712a901c60388099836a084a038c071013225ac4bb89751282138c21a8427002e2554279860112e62b544b683a3085902660da86b712da0d9c20380990946028c6be46b7a0ce005c4aa81b5042625cc4b586b712ed180600b8955042625d44bb89690b1a43ac5d784630f2a27a44b541b5a03e01c64ba801708be25547d78976802f20d43e581fb105a1f2c00b894108be25dc36b897312ea20ec7d7895500e2084c37b8600802f250422f84e9002e1abc88a821312ea05f438f8e1722461ed469481b51ccd005e4bb845f042e087c4ba8941106a13a438f80710322084c361838110423c2c17d86730bca005c33182f70bc1005e3549007002e1dbc199483b842e20ec10f845f0a2a25dc4a0868712ea19a403882130d8620847858b5d0d6520ee22f896d043e25d44bb89410d7e20843618071042520b680087ca8e3f1c1c22f882d12ee3ebc4aa80710e3e084a37bc6c3104101c624e866523923e04038818d0dee25ca38fc2f70e0e117c41689770d861c7c3c78b6a905b13a422f88350d9e20543468cef2062194432f821309c605f47e182f700da0bc47de87af846e0942383c45f128225c43e584df12aa1c1c109817d05ee0c3c3c7c06d0e451c1e4a089710f96255426f87ed12ee13ac41a82f708cd01c63e5860f106a3ddc5ed80510d62061c03846f7a0ce397c2de46c38d0e076427985e912d5180635f891512d917c61c082f08a671a74147418f831e14ca2efc045138916f636b86a681b31f5c06c45b78bbe2ad2184c88708b903664a080d914590c1e18385f106121b0a2d5c4c30b790cb63d782ce84f30cb413a8279184513362db85ab0045117e49682f705b21804498442d83b61a1c22f8ed6806b10b468d8034868f0d1c5d18277172500d64898034868f09d413f8c8c806b11d423b8b5f006900f631d9130806b00f401a8c19005620b4649403d806a0dcc41d8bdd18fe227c01e878f0e0e133490081290dee02840a58b61068e2eea266c4cd09820a1c356483b806a3064015882d84ca08da01ac82d107a081441d8035175120f62168a3105e608da416c82d107610b423b8b85087120ee1028035170210ec5cc482d97ee078c5d44813805609b41328b928def)) (q (ReplayFast.packedGroup 6 0x206c5b687db08521f745a18677160d0236032885500ca06a40e88b2f011a0bd40ec84df00862a446c38b1d0d1a07544ed907d20be0bec3e684bb2316177458381990c1a06f20eac06505ea010c54884df1b0e311c58e408d84a201940e881a903fa089c36f81d5142a0184233808d043e433a128c0650352074411386df03aa28541b2806111ee131c23341d580ca28dc59782fd04a21f347c58b4f03a909461868198844f019451b81d1165e06a41138a151f9a29c44548d87175e14043e685a4844f01940fe81d100c2089c4f88feb0b9e17643b785691f7e449c362422780ca07f40e88b2f00c229c40468065146e06a44d380f914b6049460988f709a630e20fec06503a22cbc0d4822714e207f40328b2f001e0ffc51b88a9142a0bfc248904b0cce13c2113c065001e0ffc51b8abf142a0bf428f81d5988e269a0e8c1d103aa019403085da83ab1b340d481d505ea1c920fec4dd03310756032882c83a3019405280610d4e07442f985f70a05074603280a50c821dbc03086a70ca206a40ea83330d56197c0e841d5814a164c32041d180ca029403084eb08520664134800f056e12aa0d4c0651675066603286f680e302942fd90a108862b0c038866f09861dbc16f825d060d05fe281853a80bf019402f4091964e0cec42140878806411a007c091001e0bd4521902b010e1c44007412199de120c292411d8ca219fa069c2fd0a3d0246032860f010e003c17a8a47023a02440698a08812301942938065023a02445b286eb080a003c04382f5148e43d43e68f8b0f4e1a348b5918b0bba340c357411d810e003c17a9001148d034e4f886da812301942938065001e0bd40488a09010e034c52340fd99de13a436788150906151a069c0652002113a048c00f010e0bd4523860f0122044c36d86c90d7a182c0bf4091801e021c17a89bf148d021e032800f05ea1ac404880d30dd613dc27480fd025246ec08e88790a4e13b434382ff1812282441083cd0f3e1abc0438a3f05e608dc51d83e318960e8c270863501ee1c9c0ea81a50b7607e423884770352408426b83c70d321ef2043c0650d62003c17a80fd0252034c04886eb237604742768a09079a12b42938c09104a111c17f88791a7a19948e483dd14760be40c3818d1902176404387bd2016039c18540fd80ca149c0328669001e03f4307809101a61bac27b82f516ca0aa48f9899b094a465c0908a0905e643a411b81910d8e0744602855b227d048606986eb001e0bd443c81fa81fb034c37584e90122003c17a8a430de21b5c20f40f987da23d47ed82b081a7019400784ff01a5024607e800f05ea03e4090809114850486032800f05ea266c2938065001e0bd48f98faf05522824105894281fb019400782f501f2081c50482f3203e149c51f848d0e461b1c0e185850ef219444bf40f980ca034c007409180ca003c04880d38a0e149a048c00f105604b2043c0f70242312c357400f80ca149c0078a090e3e407c575848d1456138c213808712d2075c1b88af30cd213cc46988cf06062ebc3f090e91dae1a1c216872901f203f40cc882101a60bdc37787730eb21dac360897f044e16a2007c06505d223440fd8065001e0dc4579852705a21a1c57780910b6a1abc09281fd18550246032800f06e22bcc1688a2b139e0ba42748821065e2bac24e8250810f019429382e91456021c54290b104160f345778c410d5e2bcc0ec8091001e44541cf409180ca28ac1748087150a07641058c4115e60f3435790b115de149c4688091073f2b9c56b874c810f019429382e9010e1c7a1b8d00105d301943758a2b0766282417490a715e50ba6623857a85a3019451581d9139e15ec38f84e9150a2b9c813896901ae0bdc03280ef0ca219941d48aea83fb01943438a2b139e1c7c542857b001e149c57781fd0a22143412886bf1ee21abc2ee812521b2134c1ed82c988fe13c2128c0650af6149c51589cf0e3e2a148fd81ab0622003c41082d10ce60cbc57582e9015e094436386650f6e0b22197c0650d0e13cc0ec837083fb019434384f30622076440d832f073e2baa007c0650e3e2a14293857b139e28ac007851503fa2bac36b86cf15de2bcc27981d90d0e0c44197839f90420dc62f48ae6865f1a1c35f8f711ec21aba0fec0650e3e2a142bd806511a21b3c36b8370801f019438f8a850a4e15ec51588d1001e0f3435781d9073e2bac24e832f15ce2bbc272874d03fa2bca1cfc06503b20f3435784e321621b3c5778af30e9a2b9a007c0650e3e2a142bd88d1001e47240c6839e801f019451589cf12d21c7c54288d115d605f417b839f0e46003c11e87b5008e01047068d650c0a383a38fc0650a4e15ec4e78faf20022bca2bdc065139e28ac37583b309be282410d85270fda2bcc34680650dd63df48c5916b1fae017c72e86af0bba1f342bd89688a0f302441387d505ea1bac249850709ba28ea388c2f5148d1bae03291b715d91b6e17a86af14861bac3e686db157e291a375c2f5148224dc03287c08db73f6447a46af80ca1baa2d5c065043d16968858a508a3b13943ce438580ca2bf4548897520ce2b5429386ff160d0b8e0328baf0f2a407c21482f70d8e1c8c3c9858500da149c2458403070a444423090e88167019480f8429188e06bc17a8a71142a091453489870a3a253c5d780750efa) (ReplayFast.packedGroup 6 0x36da0fbc1f711951c1e28a82e28ad315a410746ff8dfe165419946ff8a26347c19945db84b20ccc02b439b8736003a1f1c5db08ba0f8c37bc38505ea295a151c01705460a9c17b82e88bef17dc11046f1983205a22f4c04d1f4217a2377c21b02b51bae2b880f48c8f057c14a86468dbf156c31d80d0843f0a8c153821e8db708742f146d58b56178a364cb7709ad1b1619a83da819b0584066801682b7056c2c380168ae715cc80746c18c72199e2ad86368beb017c49945e9804616d605c80f289c3038c07986a10a961a5441b44759a620df475b445f882e003a1b3c59305bd0ac60d286d48427008c40b8844811f023c007412d9fbe0ac204cc367001d005e00b8099200217a200bc2f5025a20bc2f4801705e613a410985b508ea02ba109c2f5025a25442f480611812209c39d88230f3219a417982ff002e15ec0ed8fef08be407c109842703d6118c36089450df213844f4894722fa003a096c2f5105e04b42f4411d8cf616fc08e44578b0a163422b800e8bd317a404c82f512a20bfc4a5894509ba1f8c03045e9957e16d4623845f0bd20bd44a58fef1f161f3467a89448bd3311c2fa8060887b128c007432390ca16fc67786510d9e3e1419186670efe1e0485087a3088e177433e86270b1a0f748e8800e883b17a4214841d080a10f22bdc5a50af51afe14a82888d7b0e7c17a8a0c8d5f01d487c86a5862601d21a1c075068619fe18981988b4b01d480085a484832e44120466f90660f1a2d2c67f0b4a01d455f82f50cde284a33fc075157e09042d2866f988e1702330cc4700e918d652782f5087908364ce82f5063504be48f820d025e04ec700420d841a382a316c5070f4a0ece52e82f5076503b63f380ec88830bb418485070bb205f419d9198826735ac220833b063605f418140ed81da04cc0114065840e463a02bc06500ad1836032883a8c0b01948de442f80ca10ba2fec065107917ee0328b448bef019442040d980ca036204cc065013117d603287068be701943c1420f80ca083a2f6c06514210d0e03283428bd3019435245db80ca18320eec06503b91176032845c8967019425945d980ca2e522e7c0650be917060328b7081cb019407245b580ca2da22d4c06510f916960328b2e8af70194589456980ca26c22b1c06513c9149e0328b268a4301942f6451f80ca1f5a28ec0651f3d141e03288f88a03019475144f180ca23da276c06522990876032821c8977019447344ad80ca236a23fc06510e911be032889a88c30194471421b80ca086a10bc065042d1166032885288ab0194427445380ca2142228c06515fd113e0328af488870194543443d80ca2bea214c06515f1107e03288d6883b01944b5440d80ca28ba1e6c06516010f1e0328b048767019458443a980ca274a1cfc06515110e160328b0286e30194588436580ca27521abc06516150cbe03288de863701944e8430b80ca275a184c06513b90c1e0328a328607019451642f980ca2662176c06514710ba60328a3485c7019436f42d180ca23ba15bc065140d09460328a8c84830194547422780ca2a2a112c0651525088603289ac843f019458641fd80ca2c5a076c7e70bfa0a7409987e702ea17f42068229009616dc00f811701d904ce20681fd0c7218b43ff8117026507f636b8fa883f7180c1be818e83df06f400741e9883a41da0eac6390d250246032819d0122003a04fc09f001d074e1cc800e83a30c6c18440ff83b603fa0dece831cf60de473841a98146003a059c1d709be11440f4845508c60bb4282408d95760ec439a837b1ede228a030c06501660234030885501f9066667788650d9e158c0bb412d85e603f2059c08d016606a417a812d130e269a096c06503520bd453880b3025a2cbc0468199037a23d4413873b1fde47ec50a419980ca06a417a8a7105fe1a1c27980b3011a018408b83cd081e28540ed8fef0e6a1cf441482f323d60e042ee8199044a0f641d084d106da1a0c2d9842883530194059812d165e023451b8b1d03b213cc34381a913b607440de83cd15220c0c85c8cf30e6a1cf422c882923d617741128199074214720e8c06503a647ec54841a980ca13a4108901f03322b5c8c78429081e109c3d481bc816701940968b2f011a02cc17a8b1d12ea06a4548830303de2ebc0de871d05c6019417a89751522085c4ed8241032a0744809800e83a301940b9817d239210a20d4c06510aa0194030808d025a07ec27480af870206ac18886c70e4613c42a1867308de10ac21e80af1ea60d5a059c065016606a451b8a7105fe04b4597894f055202340ea8311035614840e883f10379075603280b3035228dc53882ff025a2cbc4a782a9011a003c201831103a3301c72740b380ca28dc53882ff025a2cbc4a7808d142a07bc5d782f3037a1e540598217134e0904679800f08a61184363840300f62e72059c065146e29c417f80b28353019451b8a7105fe06a40598065146e085c2c441a980ca28dc53882ff025a2cbc4a782a906223bb2096c065011a1b5c8338199001e06a40948133037a074451b8a710dfe285484c880302590746032808d033206a40949067001e1b5c03082f5163a0e1484c89db0fee0bdc21480a50cc2197429e85c0837b019452d82f5160d04ce03286d702662b520d4c065011a419c00781990dae005c85884190442)))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a015c0f50022138407a827104b246cc05b80b501760944007803d0ace15c437d879b066616b4235802b06fe099428b821f15561ff2138d1b301ea094459b800f0c7a1722128c0f504a20b040268565071e03cc05d80b72366105c2ed425181ea0944137c0b90ec1094613782510d221a3c34c873304520cda137c0f50732105c12c90f704de094434c8aa70665094607a803d0e9600d4128426f9832093a07ac0f50bc505062b3913101a22aac07840f588f61ae429986d1004e00f407a87610d321a6c008801f0282116a131c6270b4907d60f981f50609094602585710f15090e23b8924843f1b3c3138074843308ec19941f9875e113a097c2cb07da0bdc179840c81bf1b2c17140db802e107443182f508ba0a6c31a40d587e20ff438f82f5089d017e1148d1b0ada1bfc828403d81aa13ac02f8d1b007a04bc06d80df001e07dc1bc817a83ef195414640db81aa00f402f84eb1a3604bc0da80db1832054c2ae41b587ba0e64007819b183209bc159412f81b60354275805f1a3600f4274824901be003c02e85a5025e066e0bd837b031708642ff865282f7066c13a827f1ddd04be12483dd009630643d880f30c662c848d940df80be036c06a84eb1a3600f41ee84e9098623242d2806107c62acc61c8ffb052a1d6423940db81aa13ac02f8d1b007a0f7427484c5002e480406c800f0dca05d406d824900c6148c2f1821d03ee181206dc01701b2003c90083dd1a361b54051839881ab017c01e84e90d42035400b920101b2003c00b83dd0b8e44c482a85c7052a04ba06cc40107ee117206ac05f0d461a8401e80d500c2036412481e881b3171c1ee815f017e204206ac05f0ace1a842758d1b007a13a4261804b18320ddc06a85d3001e0f7431882490b0503561ee85a502ce0f5c1f1405f80be1d0c34f832d01aa00f427484c3051e136c01180130f0a05240a980b9005209ec026827106f6003c61c83e31192169206ac6e900bf1a84349405d801e0d541fa845c807b0174064803d051e13ac68d805d007a017c06484e90dca035434f814b02b203242f140d580ba032401e85e301aa13ac274805d007a032406c85a50252346c13f82751dde086406f82f501b6067422e829f043612240d7854d0705037e02e80c9007a1b9434f827504fe3c0c275805f01b205446ff80a90432035468d8eef0e121bc42d281290aaa017413f827509d210dc06f82f3060e1f7c03040df88ba037c1be838281b30bcc06c40d580ba032401e86e50d3e017c31f806104fe09d406a414b8192147c902817b0be6178a0a0c24903d2018201ec05d0d4203246cc805d0d42017c0648141007a171a0a0c05d04ea1a8c350876300c1017e02e805f0d4209d477c405f80ba03240e6405d80ba017c0a0809100ba017c0a086a10315050690084c702ae052c0fc405f80ba4804179805f0282062c0ab81b518321a4a0dac4eb0b16480429787350a41062e1318c190cd50506350805d01221a840a0920080bf0174900863b00bd05060ab851b0ab902460da8c190515017e02e920100be05542b7826280bf017490082f309d213ac048804b183203cc0b482630b2e16fc0ab806100be0944499820f0f0e0e7a048c66b0e861ccc2d886df049d017617984e909d601740a08243051e1a7c68d8299033602442d2818b1b7a12cc2e1819d041e0c0c14f843b2345062e02e814109d6073417984e909b209dc10f8a3106060c1c0c58387001e1f3c205879f212e103210fc14100ba087c3ad85e2843f050427584e9051e346c0cd809100ba1694121869f0532136421b843b0596010c1c38b5b0fea1f3c10784b90f3e24420cdcdb704ee373a048c4e900c213ac02e8141039a105c595800f05e6136404885270a42141402f87cf03361d6c39581730316455418141418d421a8c6ee85c70282366202ec05d1bba1b942e38d990d46050601e907700c1017600b82f309d213ac350828f039a1b5468d836f084a087c13b805c810319e4030405d9b6e0dcc0d780a31a1600cc6d98d9d00ba0504040421f89d61a841478d1b0d3e0a642748dbd1b9e0a9c10f82e901d61134244843b16b50dbe350869f053218fc030877106de371a3b8c2771b7619e46d9463b8d4218ec3b5cc19038118ee31d828b85162fa231dc1570ab9172631d85c883170d7413481730ca2062a0fcc1ab03f11d6e27484eb033605cc37882f506ae010c8d189328337066c17b84eb0de30bcc518419b8336062e275818b0d420a3c68d817a8317366468d818a83371a8c34f90df03361bc43e54759829205d235bc1730d6d1cee036815a8e6b017c0304407880e003a336c2dd00c10aee108801680d319b4022801f057601a2394c25b102204aa2e0c19503ce06bc2e08017114e12d416e840d169241f407b8cad01c90c7e36582e3063d1c7605282370b261c742814727894e003a2e4c5c91a511c9672c8e7b0c463a0a270c4e10e651c7e1fe83f114911336266828904962ca414e471d8046070412e45818b0215f41ec471185ea265230ace751cee1854729460d8a0603ba239c5a500be18320e0c28f00462dcc13d80b908e60702313c58d00c116762ce800e88e7054c374427198e609dc138437f88e600d45f7427198e609c4754426f86fe0de46a7826f1a6d11d689c87d3088e1244313838308ea0df43ad8ec11162) (ReplayFast.packedGroup 6 0xa4045804f0055017e2d686fa80af015c01982890ace204c2d3803d0f361bec2d680bd0539015e019810a809714c413a82651b51007e00e824903aa00cc00e82490cce0a2200ec033003e0a3c14485b1003a1c2a015c5ab0a65007e00f804b003a159c06885af02ce004c02b802b0842049448c402b809600cc00e9131003e013c0154057809600cc00e91310056004c15e804f8a2a14ca00fc04b0066007489885a7102600f42b380d10b5a16bc0b3802b0026005c03180bd240607cc15e82170a26407c00f8d1b0a462acc033404b80660074009801702ea062c0258295009e015c0e68139027a36f46df861300e9015e019802b00ae017628a85e280af013c015801d05c5013e019804b003a004c4328111024a178c009821c809700cc009801d0056005c03185870a2a044402784d31232182c025404f8066004c00b8063003a00ac2c38515022213e41a38175007a012c346868109ad012e0198013002e018c00e802b0e0e161a015c013006a1c6401a801d0026005c01e91310d5600ac2dc40358066171a00fc0e302810076019801d051e136c01e801f0d561a9c347856b0a7a207a00fc6d7007a007426d81750026005c01a86ad201616e4008801f017e161c195821c806b00740ba828f0dae004c36a803d203e1a042b88d1b068e005c16186970cbe135c093870906be072421780c3006a0874253825f03e60f4201ac18b02ea0a3c0e68063033604f409c8291001e36d420481d0803b00743498639049d00ce0099200803b0074129402b817e04c200ec229007a017200dc5390cbe14ea009c03d0056015c01a802700ba00ac0259131009e017c02b804b049200d400980330036086c0868757052e31ec0af401b8036006401a88130b4e00ac34c8013007a080c00e81e100ed00ce0258057049208e402782cb006a180c2d28585005616fc00981290102086c0d7901f0106003c7ce83ff227211d40c787d304ea00cc22384a904ce1892041c1af0596180c013858502520dcc253808300c2060c37e849300521d3c2cb812f070643d413a87d30952111c0588624810300d440985a70056015c013855b002600f405d86c2809f00d440985a70056017c34e869900ae012c1248027002600f410582110a2a057c0278109022e043c1a48077a0fe135a027c053009e43cc09f81b700a9017e01a85c7009644c4015404b8056015c2ad80350c6e0a2201ac03d0056015c025822900ba00d412c915c80bb173431c859302fd012e01580570096075412c404b871e00ac02b803d009616942e6863902fd012e0158057006a183c8ae403580ae165401580570ab600d402f8571009500d601a8430809700ac02b855b00ba012c34986c10c721334068405f8056015c2ad8699066608a4349405d807a1e2a02bc05700ba00ac6cc869d0ea2364c040821480bb0174050805d005601dc2e3805f082e44c202fc05f00ee171c02e864710ba057c14a85a505220c7a03bc05f00ba00d40158027002600f434c869d016e105c2ef839910ba057c68d857100ee2d1c24f84d7018229d205bc02b0d3a44c406280f080ef15c40f9821b094e3fb41a4405f80ba00d40158027002600f427b820b082a419c25191d30bbe1a74050836b02be159c06883490b59017603b800f0056009c00985c700be16c47d0913100c201740ac90dd0a0607a202ec6e106fa017203bc00f005602dc03b863d04c5038e0078fa1226207ea03bc0b700561a7403b80c58b96018433c811e817707c40fa40b58dae087a03bc02b0d32009c009803d016a1b5c03b815f022612fc10d40b5816e003c10f80b4816f00ac07880b70dae44c205bc0f1016b004c015803d004e1a6412980778b6202742b8821b04be077c016405f909a3bfa02ecd4304ea3452016c5670b6244c4062862f054900ae01590e100ed00ae02e802b00ee1b941478013049200b420a805f057e14d2016c02b051e092402e803d00ee1b9434b82c302ea0d1c00985710cca346c016815f022e16ec26b81f30436129c563402d805605d4147805d0ad6197c0168571007a01dc372869705860d1c26d801302a2102c2dd84d70186092415085fb0472073a03bc02b051e0174009800f1f4205ec05a81f70492066c0e68151001e0a3c7d08249033607342b5817509b600f432f80770d56145431f82e30836320c34086c480ef1a5c372405d805605d414784db002600f435686a70d1a16e400880bf00ba05ec03b800f016a07dc2b082490666057c2c98706816b0de41be81cd02b2062a03bc03d0d5a1a3c34884db066e004c015817520161a9c01e86ad0d221a3434785b90022007c03b84db051e017416a8369043101de26d84710946129c10d82e300ee105c255812a8123127c224405d8d1e1a442b687ab06a5015e130801280571dac00981570122054c0a484db007a008c2c8804b0ae21e2c347802b02d20a7402b83a50369015e02f85e8805700f4011804b0b22004c2b8878b0d1e1a4407981570122136c3d880570d2e169403082d70ac20d9a009c0130056157202bc05d0b2e0f8a015c0130a3603d2009c0f50056055402080f301c602d42b380a10492451c2b8809d016e02ec3c280130ef60e3c01e81ef0d321a747a1805708ee46b415882050bea018205ac03d0a961a547a186990e6500ae07a838f04de00ac07a80f30096)) (q (ReplayFast.packedGroup 6 0x3d5a0bbc1e105ea118409e816f003e06f417d84ed02ee1a840af41bd83c201b40ca82f515760ec439b83570e42199403091090936416209ec0130f7904ee0098282826b18443208074819b028400b40c1822e0582000c001018201d402480131cb216642ce81351c72033409d8e710ab200fc2c487548277163c0748250826b0124124823d1a520dec2c78e708003030403a80491cb2090400985d5019a000400b8251037a0282000c0491cb2033403a8241002617547418285050e03a47258e39026a000472041358b1e06f2066c13d026a04ec694880f1bed0306392804901823a1c30d8e58818301244e483e30c1e018406d876f0afa44a406080a1022a058a060c40507e20ff40fc80c108b9012673d80319ca600740668023047208cc1448253045200c47358c0d18221a7435086991cf23d0c5a980491c22168c57b4253803a033471a8239006239ac13585590e6108ce00e80cd1c6a00c4735826b0eee08ca11cc3211cc108a600e80cd010900c6066801d004608e48998d250abe033400e826b1c6a0a24018804d05821d142c78435100a040473d869d1cf208a42ab8659045a192c0984239819a00741358e351ce6153c011828905821594026858f04621d14402801f21ee39ec0798435003a38d4739854f02561a7408e8e7901e2196432582de819b08e412c80cd04a6004c14a825684b308e43dc8e351afe033435f914b1cee38fc39f85771f8d095e1418249041108e67298013050a0a0412b82951cee087c71f857704720ab212bcdf300260a041428e351cea315c39f874f19a638fa129c27d002d094600b80a10126163a120c7250c9201d211dc59d00e908e60118e351cea0c742a98e6918ae1d243f985c50b420a4c73b42299c8e0bac72d421f8c2a0ed472b86211d0902e605c8b52834f069c03a42098412190c03a411d823a007c007421d8d1a462a10cc0a102c5085e0508722842b02040928f5a842302840f040f58d8e03d4391420b808e047a0e8c43d03a108160cb8203822630aa0fdc01d16e5074e05081d283ef045c0f741f589d21b720f9c5850b1a06a412941f18b0a004c36341ef8132042c1ec41e98366074a0f1c1b300e907860098722820f041c15841df833e0c5c08981fe83ab027c0b141d180be1462075c9f1022e1bba040c12521b101d61a1857b0102079c35780eb036a1a940d581ff01ee01d460b85dd089a27c4337891d0c69073e04c83d4825304a43f241cd82522ce20e4c129084106de094821c836b04a42d541658252085a00bc165002d05860b0801682c7058c00b410b8216005a04ac095002d06ce22f80168143028400b409f813e005a0d3c411002d0676207801682a3054400b415782ae005a0cdc419002d053e0a7801682b3056400b415582aa005a049c093002d045e08b80168227044c00b41978416005a044c089002d051e0a38016821f043c00b4115822a005a083c107002d039e073801681d303a400b415382a6005a0c7c203002d04260848016829b053400b418b80261c7206dc47301b5060e16c806082ff13940f1417b89ea10b20b5c0130c1901c6009807082d30fdc1dd416789ea095a0afc01308cd052e00985f08293150429b4137802604da0a0c0130ef104fe2a786008273004c38140ef802603ba042c013010904c600982f0825f02942de400580260012095c0130ba1029600980a4824f0dcc1a7411f86e60d42007c39d001d04761ca800e82330e5c00741118716003a086c38d001d042e205800e812b025400740a18142003a04dc09b001d04062ca800e81fb166c00740f58726003a079c49f001d03c61b4800e81c71c4411040e187520bd44cf40d98b3e0c22068c45505ea211a067c45305ea2122039c07308dd016e02d82d08197116417a884a818b033c08c40c3891e065a060c0ed09f902fe26d8330817b0fec07040b78622069a058c3e90961028e0098542813b004c2f0409199820c8464b40818af6198404084bb002601d407e82410102032c04887cd1f1601d434682e91a4604048c583c6812311347eb82e881070db480140818d5e09042bd80750d9e01842268661219a032a03cc48300ef004c2a38fbe80cf004c2d9406385ea0674107405f801e105400b405d8cd20d6c2c684970e7242f40d987a30d0a047202bc413001d013e04e80168097435c40640458b7e0f9201ec2fb0a8900d600983ee8067018c016c15f002d00ae16388ad059d007e71e801d846e004e009801d003e00ac019828f049207dc01a8709007a1b5436b82a31a3601843328679005900f600f8033051e00d42b6801d0856407c41c4035803a007c019828f049200ac0098017007a00d4022809101461b5443286d70af201d406a805d0399011600f8033051e0074384842b0ae209240fb834702ea00ac009803d001e02d436a901f0116018433c80450d2e0b0c15f86f508f201e436d404582960a6201ac01f006608ec147402d853209fc781402b906a007e01a802b0b62097c0618681003e00cc013803d0d3200b413c86c8805b030c2b8802c806b0184015801f006600f425b81e90d361baa015c0330b8e00cc01a804b003a004c02286d7002e03640d4802a808b1a74019801f01e2004c2e582a300c217ac33c826d106100d60198289003a011440985a7004e004c01e8057006a1a7431e805f02d6) (ReplayFast.packedGroup 6 0x6540eb803501da015c0fc8d3d00922ab4061829e80970184012803505ea012c25a806700ea03b42274067804a06bc01e81650c1e100c024806100960bd40598025007a059401a80670c161492033c1290049012e01e82f50885009601281e08057017c03340258142004c11b8035004a07840a981590112024c013828f0512096c046890f005613a40258035004a0aec01e82f500c210e43ee8443041a14ac0af8506805708dc1478035004a0aec34e802a811b127427391af064e163c5be40799ee20182033c43d0931012e01a802505760bd403c83a901da01d40338365009603642718117033a00f4110831b00c212342138baf02f643ac3ca83a108c60f548bc8098809700d4076807505ea045c305806103de012c18d4067806a009415d82f500f20ea4009819d08a6019a03cc035007a0bd403c808d0146067400980b508de019e05f80e709ce12748378665239213bc0c381230b6e1344304864f00cd02fe08b819d005a199400f8bda816b00d40ce8061002619948e48187031a3ebc02d85b70c120e040a580bf0f92039c09184ee814701e405b408d80f200f417a808d073e0ecc2958060811b00d4076819d00f200940f0806d0126054c0508089004e01d401e8013023e0f3c12d8029011a02d405182fb0bc902d601a82f51266110c0be833b0fe202d479340a3876203ea046c2f507ea110c14f8569011901e68008034804b00d417a8025033a01e425680a3024202de01e82f5073e01847d783b2814700d4012819d05ea01e4051805f033601d4030858d01820ea203cc03509d20bd405b80c516f61b3c677845300f1031605b8035004a017c05183a3033601d4030858d07ba0bd405e83090183129480f880901f502f62f3805c816f00d4012805f0146066c03a81af036210e433291c917b6063400f8432814700d4012805f033601d40ce82f5089e028c05b820c814700d403082f5094a2dec05140b7807a0bd4221803500c24004059cfaf08a1009601a8d3d05ea13a40fa80431392463c0e8851900ea018407d80b5090e00940608161002e03dc036862d0aea113c1d4817d0fe1009601a84e90a32121c23689c903a202d469e804301f6018403a81f5231e004c56b803d05ea032407484410cd204cc328802500da051c2ba80b30d5a1f2434283d5073e113c1d480e502cd02ce143802a804b00d427481d1231e01844e480b505ea34f402180fb15ae07d401e8519090e032422086690266194400980e901ce11a427b8163022e043c059812b0d320a1c4c48025069614b416640b3806a34f407d8075002608dc01a84e9231e01844e480b505ea34f456b866902661944805851908d213dc1098295043d028e058845080e3065c28c84c3022a0f542408644804300d424e84e70b1e46bc2b681c100460a3c12d8b52802b008400a8b53004d00f618881ab014600d4274801300e200f426d80ae80e30c440d580350dae13a40778529014a052426d86730a05018e28c8049080610f2021c6d70336272201ec95d006b00d46238070806b018405e803d1e9a1f443cc87cf1ede1224021857100e2138c17a85fd00c602dc03a82e307f2068c0f980b303121944353814b006a028c17d87e30bb23f9418c872701e2132424284c10d5102de01e806305ea010c2fe8061017a3d343e68fd900e2138c05284db0166194409b8ae102e202dc0de822505f61a1c33481ed0d660e7c2ee80c4816f01c405e803d0086018c05986510702068c05284db1e9a1f3c3958013016e0bec339853f0376032459682ce816f01c405e803d0086018c05986510702068c05284db05ea17f47a687cf1ede12242b8801309c605040b9843f16b60e9c38b80c902fe0edc39381b3027205d429f8f1f19be15fc39440b39e9a1f3c7b787e90dce05cc3938fb91c2a06dc04f403d85ea07f403880bd09c6109c030848d03b200f403a82e303e602cc2eb85ec816719a423087e102f625fc07b83a10ca21a9c0a5842901061d341c2403d80c20bd40fe868703b202f4246846109c602cc17d8f0b007a2082059c2f508c2004c2a2403d9ede1dcc009803d002608dc1629105010901c605e84e3016e0bd418585f700e2361c06c40718d1a004c05b82f50bee02f41858f4d0f9a1e9c0eb80cb08a603442138071116a0e048c585dd0c0e1bb409880e104460c6c03080b30a921aec8148103020a1a243458361017e05e40648192817b02f417a80b7061617dc1b290a70612114c275815e817b0bd405e901f06ad018e03190a70a0d02f602182f5203e03ec113832f00e2429c1b840b782ee004c05b8fd70f9e1e7c39581af0086086c24a84df05ea17f411980dd03ca03240138229057208dc1e7828f04b616fc03180bd0e461de4044832681bb13ac03a8fd70fa21c843cc84df02e6018406e80f3089508ce11b80b71fae1f3c3cf872b035e010c10d8495087205f48ec80c9051e16fc114806306ba02f410b422989be2d2418780f70e7505de05b8fd70f9a3e2c26f804300c2029426d817705f62aec0dec7e30bb201c6366807082ef004c05284db0a8902de0098723037a0bd40bb85ed016e11840d78089012602ec27841bd82ee17b410180b785ea05dc2f68461035e06d40098311016e3f8c057417783c205dc17d801f037905de17a81e102ee010400984611652007c0de84ed07a6))) (q (q (ReplayFast.packedGroup 6 0x8dc0528013002e021412d8b5308561c8a00bc017024601d40138588802f005c03a80410176019c22e804301ee045c37b89270f5a20946048060802f009c0f1807d012a005c00980e880fb078c02080bb00fa07740218109021e00a406480cd16520ddc11d809d02ad0326013809f0e4e072a03ec11300870104013807d0086019a03ec0271856010403a81370bda01d409b802700fa1bdc0d3816300da013c07d80c080fb01d409b845d0602009c06483df06b601f42ee804903ba0a74009825d021901f683491ea808301d403e8507008207e40738105041e03241f388a8820b039c0138c2a81cf03dc089807d0a0e083c6e280608083045c0d3807d0a0e16a403a802702c2058c020806d009e022410680e7041e03ee40e806081cf270c158407d804e01f40d380e702c601241f980a081cf045c03ec0e700fa1af41d984dd1b0d039e01382028193078c013821880fb01f4052813c80fb03ec07383e107460f0426e8075004e032408881e302aa1efc1ad87cd0f9e1e9c3cf83c51eca0ef419e833f0b42041408c807d01c504660308fd909fe052460485d8820b009c4e080fb87c2009c08c812081cf0f8426e802701ce03dc08c81e3013e005c064850902320f8426e87cd0f9e1e9c3cf87691eca0d6419c80fa81cf0f841d184dd004e04cc3df87cf0f3e047c0a58f65077a0cec0a38155020a039c0cf8c26820b009c099811f07c21efc3e687cf0f3e13740a58f6507460ef40a3815506b61e9c1e285a1067e0cf408c81af00fb041401380130b8a1fbc3f987010eca01f41578d2081cf16fc26d80271266004c0c284a101d2039c0d080288297009c0648147809e056a08fc49102c2032408f4133804e078c0ea412183c6012208fc7bf0fa21e643e7879f0f9a1e9c1f984dd074604641c483bd01ee17742df81630a1e082208cc797124d04461f0804880eb009c10180748177009c021407580c2046408f80bf0176069c0f18c4700e902ee05a8027009202ec1f9811103ed047e013814b023e000208cc5fd00ae02d4013808d01ba1a1c8a78043017d02ee05a83e1018501a605d90d8804f07840a98159004e02940818208804f054c09a8153004e02940ba4027812602240a980270026096c11f802900d204ca01ec285052a00f2086c6c7021a04640a34075824201d206fc60f01bd05ae30781cc82d3183c22241298c1e04a2021c04300e9059e30781c882bb183c894415783d201d20a5c19b00e905262e08074828f05ac03a40db8c1e036a0a0c60f064904e63078862815f183c05741378cee01d209ac13900e902960528074810b021403a40ed8c1e03b2099c47d00e904be307851c8257183c280402f8c1e00ba091c6cd00e9047e3698074823318fc03a41118bf201d2086c59300e9041e30782e28207092414740cd8436033207dc727013e046207ac43d023103ae00185ef0e1902e60db8048813b08dc00f824a810702840164047846e011c088810d049d011e11b80f5008e02e40ab8159023e055c147872f00a21594093802702a2056422284eb01d6197404e808309a240c2075c69d05c640ec07540b981ea08dc081804d02720732023c107046e02e40268047023d02e611b872f0172389c39780fa824302fc02b85c10145041e07a8237020e1cbc0e68e2701f703ec147411f8db2093a083c047009a03d40ad81cd022e1112081c72f017308dc05c40fb82aa093a07ac237003e03d405c828f01d2389c12740dd81ba015a07ac5650b1e049c02891c881730a3c011804d0171006600c81068037006c3e140f38036187a078c01b06e903be00d834c81db006c2e740e58036091a06ec01b0ac5035e00d876c81a3006c28540cb803611fa062c01b0301000e00d80028187006c20640c18036268a05fc01b060d02de00d8a64816b006c18140b3803628c2051c01b05f1023600d82ec80cf006c535405780360ada025c22d0456012c17382e51d99012e116822b068900f6117802c806306d4018403580360bb433a840c804b0aec7ca401b8026006a010c1a90f5d006e010801b03521c8a010c01b0096009401e803505ea0594110831b01460ea43c783c8803700d400d91df0036009402b818d0041015e00d91c90069006e012803d006a0bd400d82270916015c076839f08860fac06b833b02ba1944097405780c200f417a801b00ea089c0128443101a1adc0b4401b80c2009401a82f5046e019c20f867f003601d4201858d049601b402b406780c200940eb8035002a006c03a80fb101a1adc442401b89d2006a02bc2f500ae114200dc6d7014a04bc00d852908fa062c09a4057a1d62ebc3ca9110809700940d7804b00ae1fdc21c803d05ea17f4012803d035e059401a84e70096015c3fb83f7009201ec046806700ea01845b7872d209e05cc8e44067806a0bd4076806707990236012803d006a0bd41e083c90252089c033c78d2229015e01a843d0096019c02b808d0166009403a879100c2139401e81af02ca0bd4811874d044902ce01e82f50bf9019e01a8025007a06bc0b2843d00cd028e076840700ea0ff4024408d806a10f4012803d035e05940338407006a009401e81af02ca408c05b4067a32200d2025c025007a06bc0b2803505ea012c21e8067089e101c8c84067804a00f40d7816500960bd4221806700ea0fc407a804880cf) (ReplayFast.packedGroup 6 0x1c00482931b3d002618e82aa800f004c2a782310e8e1c1400d80fb1bb2011c6e8803f000e056401d8d12800f03ec6c240038046000c01980a1012a05640a7854f1bee02840ac814f0d3a37d400980471be20a146ae82310e8a03ac402833b0cb5000e00b80330a9e03ec00980150006001c13980370e8e1c14004800f0042354a004c01701f6004c00a8009007a3c92004c017006603ec009800704e61d1438d854f01e6002401b80150aca1cbc0938051086a00840628e24800f004c142801500423762001c0170066004c142813b002a08ac00f80890142024c02080950a9e004c2df8d611c16381413980f30d3a1d143a380a7000e00240568e09100a1c3c014800d000637ac005816d0cae193470140338046007c00b8013050a04ec00a80391b223a9c7448045006637e2022c015027600e40118041829a096201cc02302b2007c09d8e330046056400b8013050a04ec01c8e2d006635c201cc13b004605640a78dec8047161401140338072031c06b40178276161412780170276005474b81591c61005e0098285002e00546dc80331a1605646bb40338026005c14280151b72011c6db837d100e01646af81511aed005e2c28017004704ec1274017802600dc00a8023000e02a42b98eb9029e005a011c0130a9e03ca00bc1591bdd005606a8015002e004c09d82850046007c6db8e950082153c00d8dfb029a3942011c01700260a1409d80d501920f7402080211b7e3a746a080e5000e1bca010c0130079005e0108017046e132a010c0d5002a03347778017046e0a3c1ee804102a60084042820b01ce34f422e40218082028200bc01501aa03341ee81711dde0a5400b828f0ada014c01980410b1e028200bc04d0b690056020837907ba161419c81d2801f01fc0794001800213a400784a5002608dc00a801719de1b3c24c80770cbe198c19a824b025206a200bc013046e092c0078061203e00bc0d48095092e005c3288119016e19a4194867a802f003c04580150002004c11b801709d2129427b80f50ef20f0c0e180292042096c01182890d3230147a14017802608f404b800f83e20104000801301ea003c030801705ba339424d84e90042016c05785d8804313a4367818105f6012c0cc40178002003c067867f01b1003e00980f500c2302441287230e26111c11b806d00c601140a24001802e06d4000809d002603d4048800f090e1c9c25081c7038a0ad4030809523521f440bc81610bba08dc3bc8651116a26f403a85510041003e0308091002e06d40db8001013a004c07a849321ea1f643e98715088e003c2c2817900fa16fc043806d21b6040a043c5dd033e220c11b87c7189e25bc01088b500e900867578d5705de3af2007c017036a06dc00982370002027487a87d3088e1f443cc809101ea008406f811b001e021c04a807519ba262a08dc09d21ea1f6438a80f500da06a40a1808701ee0b8403a40df86b209540368173035100862ee814b004102460b581670132005c0db8013008e06d439381a90736161407a8001013a067c03090f50fa6111c03e85dd0236124c0bc85bf046e220c5a9828e802f000404e804902d6005c021c7270085005e000809d0092059c07a8e59002e27c403a4017800203d472c809d0092059c04880e3002e0c4c45480d88123000404e804902ce03d43368e59025a0bec00bc12b00ea182c00b40018122037c22e813913e2059c623800081bf1a3422e81390172462c0b3409180c2077407a806700ea47cc06080130ae208dc0f0824d0702068c2eb8e590122071c1c8857f0262040a021c1a9077100be02180df08ba08340178065a002141a017c02f041e004c02080610e462ebc875806d03521e542318172805f129427485a9040e00bc03240df8086083462380410a0e4404030401781be005a02ec05d002d05ae0b5801682d305a400b41298252005a0c2c1f3002d059e0b38016817b02f400b4035806a005a0aec15d002d0606191801682ff115c00b40db81b6005a0bec3e3002d03e607c80168283050400b4087810e005a09cc139002d02be057801682f70c3400b41798706005a078c0f1002d05de25e801682eb0d0400b417396c6005a0b8c2db002d058e211801682c308d400b40ed81da005a0abc7eb002d05564368016816302c400b40ab8156005a0a5d0b3002d052637c8016825f04bc00b41478e72005a09ec3cb002d04ae0958016805f00bc00b4137907e005a09ac4af002d04ce42f80168247399400b412190ae005a08fc1ad002d0466406801682231fec00b410f986a005a086c85b002d04265fe8016820f406c00b4105a03a005a07dc619002d03d6154801681cf0fd400b40d58c46005a066c61d002d032630b801681770fe400b40a587fa005a04ec405002d02562c68016810b0ffc00b407d8c52005a03ac107002d018e315801680870184031807506c6010c2834075802e0aa4672820e80c7018c00b8167035e018422e81b5122a43341074063835e010400080630a0e010402481af06c60592031c0610087425400b4041802e010c02081650806035404c83dd0429010e00b840307fa101422e80d507ba10f404c81a91c2a068c07a800f0dc6220c7e98c4e8083005c1fe83dd080a117427480628063245402b4027824a1f12000c1b50062000200bc013002e08dc09a40178026)) (q (ReplayFast.packedGroup 6 0x1601b8abf04360c4c01c40038012002c060800501c60004006800301c2008406c8113019e004486c400d80c2002400580c1000a038c00680d9116a177402089f101c10036004800b018204843e68fd90059002e004800501c600042748025032e074406c8061001e00740114009800a000400482bb004a080c0008009057613a48c7819d00c2074425285d901621af2004c001001600540c7800d00121bdc030803303be019a004c001031e00340ee8009033e04540d2801303ba0004027815b01d201ac014400d833e00040c7800d022a31240ff84c709a6135409087d3088e00740008061009e009c2ee812f213e048a013c3db08da0ee2006c01d0002063c00640158026002c2f6901f1266009c35b80348017000400180150bda311c005401580021c9c0c780148017176401086bc8007042c0014005801600ac01d80050dee05f40308c4700ce03c403a803d00861fe40c2807c800b004c62380048077002c015800102fa079c10d804902d20842015c02b006f004c000804f0e4500ae10e800b0182000c1ee803b01b1002e000800b094a0114015400b8016000401b819d00560aec02783b88057002c00e8025005500de00e8025000213a40018519057600ae03080d90047038401180bc8017009400084e9008e074415d806101b2038433481db00150096000802b000213a4367802500c233bc32880370cca0152023c407000501160ce8002800b0504002404383060012005c00b02920012020c2d3001500fe7f78004807b04d4002403b9152001201ccbf3000900de08c800a806b09a40054033821a002a018ccc9000900be6618004805b3024002402786ba002a011c3a30015007e16e8004803b039c005401b8176002a00cc2ff0009005e18080048007002c0008003002e039c024815303c1005e00082108007000400180170105000e00e8001002e002c073828f02de0a240018013005a007c00c8f311d563754703869d027e006a00cc58102b9005e08b80018002001200ac09f0ecd00160058017017e0064002808d0626008c02b8c17035627c40ff80150bba3d140614023801600140468017017e02ec0f3868d116a462c2ee80c300460b4c108402382ce02e200cc005011a06fc00b80bf000a0234346867109f6006418a8f6d0356177401189f10185008e005817b0f9a1e9c05d891d205203dc1ac82430909006600b8005011a311c10d4017800a40040464015801602fc05d84dd13c1001600586b10d0e001405f84dd002a015c06e85fd1f81005600a80a3033e001405f80210186005c04c872709f2032c8c38081098e133c26a87bb090a04c409586aa802f002c00280bf0042030c26e8015014627cc3e98447002e015c48a8311024a063c00c816b155d005e0058005017e13748eb89f2800b002c35880150146008c10380dd0bfa034401781eb08ca118c0c884e9002e03fc07b80270186129427b80cb0d0e13cc5d786b50f2a208401884070132073c8c383a109a20eac1d682010d060b7c00280b28063002c052806103f605ca017c023002a028c068873d10523b5c0304027827a0efa011c4e9002e005405186870d62018401180350085008e005806100461ecc3ca880b0026005405184a509d21464023866902fe101c24b867b02c6194490480b28047002c3438fd902ae3b5c01880c28043002c26e83a30211005e00a80a3094a0aec03081d10a3202c40ce80c2802b002c00a81af002e06d405f821b0176125488687cd0f4e3f640118e190041008e00580f7022a02ac06140218d0e01e200cc0bf00c2002c26e86b102ea04dc03a806e802f002c00c801701860e8c0108359021e0182010c00b002a0064358801701da030c0308023004e14441d180cb035e004c02e804700be05943438f71004220941cd87ad0156023c04d80f700d1009e00583a31e1e017421e40238016018400b80c307461ac407680190196005428a851300ba0474343802180161614334849b02ae05dc40585bf0cf6194408080fd0ea5005e00a81af0042005c0ce8165024a009c01183da804f00540d782c902c9005e0108015035e005c0138164802f005c00a40218bba01840058019002a3ebc02b81970d0e3dc441187a30f321c84010850d080e01ec08f81b9026602ca010cfaf00ae1a1c7b888230f32049400a819700320084011c4d3010100860e783d500f60d640b94019801600540528017832e005a00ac015002f015c0ca90eb00c1005648a8014801f045400784d3033a1d7403840158d0e1ac407680c3001630ac07b80ab0f5a209403c400f833a04544c18070801b05a4024400b816a00bc005800d041a063c101400d801a002c2d481af001e141c2788011898e057a007c00b001e003422e811301f207e4040810b09a6073a007c00d08ba018416e8669020d00360088061005e003c10684e905ba074404a800d0a0e19a419481048023002c01781968017002c107400d90ca33bc0fa85250b7e19441ee85dd0221002e005800108ba003c006820c801f13a415d918f094a07445bd819d00c2141c05881f8801b3fbc39e882905fa002c22e80611e160192005c4ff001606bc107821b01a6036c030400b841e083480f829f048a311c28340098022067c00c400781421eba001c013050a000c00b80330a9e005400d82310e7e1d043a7875f185e) (q (ReplayFast.packedGroup 2 0xc00e80950016001400380030012007c3678cef10ca19442df867d0222202c2ee8f8b00ee00fc039400d80020114002400b8bb207ec0184009800a0004102400789d200160018005000e006c000807500c2007c7338f1902b20782003c003002600140338687003200040778061003e05548548585000d) (ReplayFast.packedGroup 1 0x40098217001a0024001800500c20254334802f10161e8c0a386bd002e3362002c0610012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30801 : (runProg 6 (evenMask 217) (s30801,get4 s30801 0) p30801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h29 h30 h64 h78 h84 h87 h88 h90 h91 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u91 (R u90 (R u84 Z1441 84) 90) 91)
  have u93 := (R u29 Z1466 29)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z776,Z5053,Z776,Z776⟩,⟨Z2067,(R Z6242 u16 16),Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R (R Z7117 u64 64) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4164 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,(R Z5219 u124 124),Z1127,Z1127⟩,⟨(R u107 Z2239 107),(R Z6468 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3077 u64 64),(R Z7390 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z309,(R Z4624 u102 102),Z309,Z309⟩,⟨Z1582,Z5768,Z1582,Z1582⟩,⟨Z2446,(R Z6706 u64 64),Z2446,Z2446⟩,⟨Z3353,(R Z7682 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z484 u26 26),Z4884,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1858,Z6034,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z6927 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2099 u102 102),Z6300,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2856,(R Z7251 u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u84 Z186 84),(R Z4221 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),Z5298,(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R u107 Z2272 107),Z6510,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3198 126),(R (R Z7433 u64 64) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z344,Z4696,Z344,Z344⟩,⟨(R u30 Z1636 30),(R Z5790 u102 102),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u49 Z2490 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,Z7818,Z3434,Z3434⟩⟩,⟨⟨(R u107 Z547 107),(R Z4915 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1890,Z6084,Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z6959 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),(R Z5160 u78 78),(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z2178,(R (R Z6356 u83 83) u88 88),Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R (R (R Z7319 u16 16) u64 64) u83 83),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4351,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1343 90),Z5480,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2314 109),(R (R Z6566 u64 64) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,(R Z7571 u88 88),Z3246,Z3246⟩⟩,⟨⟨(R Z377 u16 16),(R Z4758 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1748,Z5843,Z1748,Z1748⟩,⟨(R u113 Z2517 113),(R Z6826 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3489⟩,⟨⟨(R Z591 u16 16),(R Z4958 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1996,(R Z6130 u92 92),Z1996,Z1996⟩,⟨Z2737,(R Z6980 u88 88),Z2737,Z2737⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4112 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5179 u78 78),Z1095,Z1095⟩,⟨(R u43 Z2222 43),(R Z6412 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2989 126),(R (R Z7356 u16 16) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z270,Z4568,Z270,Z270⟩,⟨(R (R (R Z1435 u20 20) u26 26) u27 27),(R Z5503 u124 124),(R (R (R Z1435 u20 20) u26 26) u27 27),(R (R (R Z1435 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2334 45),Z6660,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7629 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z403 u88 88),Z4808,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u43 Z1801 43),(R Z5982 u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),Z6895,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3547⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5030 u102 102),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2051,Z6190,Z2051,Z2051⟩,⟨Z2790,(R Z7030 u64 64),Z2790,Z2790⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z5064 u78 78),Z811,Z811⟩,⟨Z2081,(R (R Z6256 u16 16) u92 92),Z2081,Z2081⟩,⟨(R u87 Z2832 87),Z7161,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4172 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5270,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u43 Z2243 43),(R Z6474 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7405 u83 83),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4645 u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1605 91),Z5773,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6718,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,(R (R Z7687 u64 64) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z499 90),(R Z4891 u124 124),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1869,Z6042,Z1869,Z1869⟩,⟨Z2636,(R (R Z6931 u16 16) u64 64),Z2636,Z2636⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6318,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7286 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4240,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1221,Z5303,Z1221,Z1221⟩,⟨(R Z2294 u124 124),(R Z6530 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u126 (R Z3207 u94 94) 126),Z7470,(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨Z353,Z4720,Z353,Z353⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),Z5798,(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2501 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3451,Z7825,Z3451,Z3451⟩⟩,⟨⟨(R u107 Z556 107),(R Z4920 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1913,Z6094,Z1913,Z1913⟩,⟨(R u49 Z2700 49),Z6965,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4050 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1031 84),(R (R Z5165 u78 78) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2203,(R Z6376 u83 83),Z2203,Z2203⟩,⟨(R Z2892 u88 88),(R Z7328 u16 16),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z247,(R Z4357 u124 124),Z247,Z247⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z5485 u102 102) u124 124),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u109 Z2320 109),Z6608,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,(R Z7576 u88 88),Z3262,Z3262⟩⟩,⟨⟨Z381,(R Z4762 u78 78),Z381,Z381⟩,⟨Z1756,Z5859,Z1756,Z1756⟩,⟨Z2522,(R (R Z6847 u64 64) u92 92),Z2522,Z2522⟩,Z3496⟩,⟨⟨(R Z612 u92 92),Z4962,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2020,Z6152,Z2020,Z2020⟩,⟨(R Z2759 u62 62),(R Z6998 u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4122 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,(R (R Z5184 u78 78) u124 124),Z1099,Z1099⟩,⟨(R u107 Z2226 107),Z6428,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3005 43),(R Z7371 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z285,Z4576,Z285,Z285⟩,⟨(R u30 (R u29 Z1470 29) 30),Z5754,(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6666,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3321,(R (R (R Z7651 u64 64) u88 88) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z429,Z4859,Z429,Z429⟩,⟨(R u107 Z1818 107),Z6002,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R Z6905 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3557⟩,⟨⟨(R Z746 u16 16),Z5036,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2055,Z6208,Z2055,Z2055⟩,⟨Z2801,(R Z7036 u64 64),Z2801,Z2801⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z821,(R Z5068 u78 78),Z821,Z821⟩,⟨Z2085,(R Z6272 u16 16),Z2085,Z2085⟩,⟨Z2841,(R Z7182 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z178,(R (R Z4180 u78 78) u124 124),Z178,Z178⟩,⟨(R u87 Z1188 87),(R Z5274 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2247 43),(R Z6484 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7422 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z333,Z4660,Z333,Z333⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5778,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨Z2479,Z6727,Z2479,Z2479⟩,⟨Z3392,(R Z7748 u92 92),Z3392,Z3392⟩⟩,⟨⟨Z512,Z4897,Z512,Z512⟩,⟨Z1880,Z6052,Z1880,Z1880⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3980 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z905 u20 20) u26 26),(R Z5151 u78 78),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6332,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2869,(R (R Z7295 u16 16) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z211 1),Z4330,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1227 u20 20),Z5467,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 Z2306 45),(R Z6545 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,(R Z7482 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z359,Z4741,Z359,Z359⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5817 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6794 u83 83) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7836 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z567,(R Z4929 u102 102),Z567,Z567⟩,⟨Z1950,Z6102,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R Z6970 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R (R Z5169 u78 78) u102 102) u124 124),(R (R u84 (R Z1039 u83 83) 84) u92 92),(R (R u84 (R Z1039 u83 83) 84) u92 92)⟩,⟨(R u43 Z2212 43),(R Z6390 u83 83),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R (R Z7336 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z257,Z4554,Z257,Z257⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u92 92),Z5493,(R (R u91 (R Z1407 u83 83) 91) u92 92),(R (R u91 (R Z1407 u83 83) 91) u92 92)⟩,⟨(R u109 Z2325 109),Z6638,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3294 126),(R (R Z7596 u64 64) u92 92),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z388,(R Z4767 u78 78),Z388,Z388⟩,⟨(R Z1779 u102 102),Z5962,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2528 49),Z6870,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3503⟩,⟨⟨(R Z616 u92 92),(R Z5013 u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2035,(R Z6168 u64 64),Z2035,Z2035⟩,⟨(R u126 Z2769 126),Z7019,(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3760⟩⟩,⟨⟨⟨Z148,(R Z4131 u78 78),Z148,Z148⟩,⟨(R u30 Z1106 30),(R (R Z5191 u78 78) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u107 Z2230 107),Z6438,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7382 u16 16) u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4588,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u29 Z1492 29),(R Z5758 u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6677,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,(R (R Z7672 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z455,Z4863,Z455,Z455⟩,⟨(R u107 Z1830 107),Z6008,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z6917 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3585⟩,⟨⟨Z751,Z5042,Z751,Z751⟩,⟨Z2059,Z6218,Z2059,Z2059⟩,⟨Z2815,(R Z7061 u16 16),Z2815,Z2815⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R Z5092 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2095,(R Z6284 u16 16),Z2095,Z2095⟩,⟨Z2847,Z7196,Z2847,Z2847⟩⟩,⟨⟨Z182,Z4195,Z182,Z182⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R Z5288 u102 102),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨(R u43 Z2251 43),(R (R Z6492 u64 64) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3186 126),(R Z7429 u88 88),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u87 Z340 87),Z4676,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1625,(R Z5783 u124 124),Z1625,Z1625⟩,⟨Z2483,(R Z6736 u88 88),Z2483,Z2483⟩,⟨Z3403,(R (R Z7758 u64 64) u92 92),Z3403,Z3403⟩⟩,⟨⟨(R u43 Z525 43),(R Z4911 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1886,Z6074,Z1886,Z1886⟩,⟨(R u84 Z2667 84),(R Z6945 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z5156 u78 78),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2173,Z6340,Z2173,Z2173⟩,⟨Z2877,(R (R Z7306 u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z226 65),Z4345,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5472,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u45 Z2310 45),(R Z6554 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3236 u64 64),(R (R Z7506 u83 83) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z366,(R Z4748 u124 124),Z366,Z366⟩,⟨Z1731,(R Z5824 u102 102),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,Z7843,Z3464,Z3464⟩⟩,⟨⟨(R Z586 u16 16),(R Z4934 u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1964,Z6118,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z6976 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4092 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R Z5174 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2217 43),(R Z6402 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (R Z7342 u16 16) u64 64) u88 88),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z263,(R Z4560 u102 102),Z263,Z263⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u92 92),Z5498,(R (R u91 (R Z1411 u83 83) 91) u92 92),(R (R u91 (R Z1411 u83 83) 91) u92 92)⟩,⟨Z2329,Z6648,Z2329,Z2329⟩,⟨(R u126 Z3305 126),(R Z7622 u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z397,(R Z4781 u124 124),Z397,Z397⟩,⟨Z1784,(R Z5974 u83 83),Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z6879,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3524⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5017,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2047,Z6182,Z2047,Z2047⟩,⟨(R u126 Z2778 126),Z7024,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3764⟩⟩,⟨⟨⟨Z156,(R Z4154 u78 78),Z156,Z156⟩,⟨(R u30 Z1112 30),Z5215,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z2235 107),(R Z6446 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3067,(R Z7386 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z302,Z4604,Z302,Z302⟩,⟨(R (R u30 (R Z1545 u26 26) 30) u62 62),(R Z5763 u102 102),(R (R u30 (R Z1545 u26 26) 30) u62 62),(R (R u30 (R Z1545 u26 26) 30) u62 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6692,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,(R (R Z7677 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z466,(R Z4876 u102 102),Z466,Z466⟩,⟨Z1849,Z6018,Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R Z6921 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3602⟩,⟨⟨Z772,Z5047,Z772,Z772⟩,⟨Z2063,(R Z6230 u64 64),Z2063,Z2063⟩,⟨Z2821,Z7076,Z2821,Z2821⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3842,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z808,(R Z5055 u124 124),Z808,Z808⟩,⟨Z2068,(R Z6244 u16 16),Z2068,Z2068⟩,⟨(R u87 Z2829 87),Z7122,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4166 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨(R u107 Z2240 107),(R Z6469 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3078 u64 64),(R (R Z7391 u16 16) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z315,(R Z4632 u102 102),Z315,Z315⟩,⟨(R u29 Z1588 29),Z5769,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2456 u64 64),(R Z6708 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3355,(R Z7683 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u90 Z488 90),Z4885,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1859,(R Z6038 u16 16),Z1859,Z1859⟩,⟨(R Z2626 u83 83),(R Z6928 u16 16),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2100,(R Z6302 u88 88),Z2100,Z2100⟩,⟨Z2859,Z7278,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z187 84),(R Z4224 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1215,Z5299,Z1215,Z1215⟩,⟨(R u107 Z2273 107),Z6514,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3201 126),(R Z7447 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4700 u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5791 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3436,Z7819,Z3436,Z3436⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4916 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u45 Z1892 45),Z6086,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),(R Z6961 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4040 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),(R Z5161 u78 78),(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z2196,(R Z6358 u83 83),Z2196,Z2196⟩,⟨(R Z2889 u88 88),(R (R Z7320 u16 16) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1353 90),(R Z5482 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2315 109),(R (R Z6568 u64 64) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,(R Z7572 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z378 u16 16),(R Z4759 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1749,(R Z5851 u124 124),Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3491⟩,⟨⟨Z602,Z4959,Z602,Z602⟩,⟨Z2008,(R Z6132 u92 92),Z2008,Z2008⟩,⟨Z2750,(R (R Z6981 u64 64) u88 88),Z2750,Z2750⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4117,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,(R (R Z5180 u78 78) u124 124),Z1096,Z1096⟩,⟨(R u43 Z2223 43),Z6418,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7357 u16 16) u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z271,Z4570,Z271,Z271⟩,⟨(R (R (R Z1437 u20 20) u26 26) u27 27),Z5505,(R (R (R Z1437 u20 20) u26 26) u27 27),(R (R (R Z1437 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2336 45),Z6662,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,(R (R Z7645 u88 88) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z404 u88 88),Z4809,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u43 Z1802 43),Z5986,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2553 113),(R Z6900 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3550⟩,⟨⟨(R u30 Z688 30),(R Z5032 u102 102),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z2052,(R Z6194 u92 92),Z2052,Z2052⟩,⟨Z2792,Z7032,Z2792,Z2792⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z812,(R (R Z5065 u78 78) u102 102),Z812,Z812⟩,⟨Z2082,(R Z6269 u16 16),Z2082,Z2082⟩,⟨(R u87 Z2833 87),(R Z7162 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4174 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5271,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z2244 43),(R Z6476 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7411 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z330,(R Z4648 u102 102),Z330,Z330⟩,⟨(R u87 Z1606 87),Z5774,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6719 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3373,(R Z7691 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z501 90),Z4893,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1875,Z6044,Z1875,Z1875⟩,⟨Z2642,Z6933,Z2642,Z2642⟩,Z3637⟩⟩,⟨⟨⟨Z35,Z3934,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5148 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6320,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R Z7291 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4244 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1222 u20 20) u23 23),Z5464,(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u45 Z2299 45),(R Z6538 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R Z3208 u94 94) 126),Z7474,(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨Z354,(R Z4728 u124 124),Z354,Z354⟩,⟨(R (R Z1674 u92 92) u94 94),Z5802,(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R Z6781 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,(R Z7826 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4922,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u109 Z1930 109),Z6096,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6966,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4051 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R Z5166 u78 78) u102 102),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1036 u83 83) 84) u88 88) u92 92)⟩,⟨Z2204,(R Z6380 u83 83),Z2204,Z2204⟩,⟨Z2893,(R (R Z7331 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨Z249,Z4365,Z249,Z249⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5487 u102 102),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u109 Z2322 109),Z6622,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R (R Z7577 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z383,(R Z4763 u78 78),Z383,Z383⟩,⟨Z1771,(R Z5861 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2523 49),Z6857,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3498⟩,⟨⟨Z613,(R Z4963 u124 124),Z613,Z613⟩,⟨Z2021,Z6154,Z2021,Z2021⟩,⟨(R Z2760 u62 62),(R (R Z7000 u64 64) u92 92),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3756⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4124 u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u30 Z1100 30),(R Z5186 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z2227 107),Z6430,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R Z7377 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4578 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z5755,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6669 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3322,(R Z7661 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z437 65),(R Z4860 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u107 Z1819 107),Z6005,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),Z6911,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3560⟩,⟨⟨(R Z747 u16 16),Z5038,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2056,Z6210,Z2056,Z2056⟩,⟨Z2804,Z7047,Z2804,Z2804⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z822,(R Z5069 u78 78),Z822,Z822⟩,⟨Z2092,(R Z6273 u16 16),Z2092,Z2092⟩,⟨Z2843,(R Z7185 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u84 Z179 84),(R Z4186 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u87 Z1189 87),Z5276,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2248 43),(R Z6486 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3143 109),(R (R Z7424 u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4664 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5779,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨Z2480,Z6728,Z2480,Z2480⟩,⟨Z3395,(R Z7750 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u43 Z516 43),(R Z4902 u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1882,(R Z6054 u88 88),Z1882,Z1882⟩,⟨(R u84 Z2661 84),Z6941,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3989,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z906 u20 20),(R Z5152 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6334,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,(R Z7300 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z213 1),Z4331,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z5468,Z1254,Z1254⟩,⟨(R u45 Z2307 45),(R Z6546 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3232 u64 64),(R Z7485 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z360,Z4744,Z360,Z360⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5818 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6800 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,Z7837,Z3460,Z3460⟩⟩,⟨⟨Z568,Z4930,Z568,Z568⟩,⟨Z1956,(R Z6106 u16 16),Z1956,Z1956⟩,⟨(R u113 Z2718 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R Z5171 u78 78) u102 102),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1040 u83 83) 84) u88 88) u92 92)⟩,⟨(R u43 Z2213 43),(R Z6392 u83 83),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2949,(R (R Z7337 u16 16) u88 88),Z2949,Z2949⟩⟩,⟨⟨Z258,Z4555,Z258,Z258⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u92 92),Z5494,(R (R u91 (R Z1408 u83 83) 91) u92 92),(R (R u91 (R Z1408 u83 83) 91) u92 92)⟩,⟨(R u109 Z2326 109),Z6640,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,(R Z7611 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z390,Z4769,Z390,Z390⟩,⟨(R Z1780 u102 102),Z5964,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2529 49),Z6871,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩,⟨⟨(R Z617 u92 92),Z5014,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z2043,(R Z6170 u16 16),Z2043,Z2043⟩,⟨(R u126 Z2771 126),(R Z7021 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3761⟩⟩,⟨⟨⟨Z150,(R Z4132 u78 78),Z150,Z150⟩,⟨Z1107,Z5212,Z1107,Z1107⟩,⟨(R u107 Z2232 107),Z6440,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7383 u16 16),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4592 u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z5760,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6680,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,(R Z7673 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z459,Z4864,Z459,Z459⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R (R Z6918 u16 16) u83 83),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩,⟨⟨Z752,Z5043,Z752,Z752⟩,⟨Z2060,Z6220,Z2060,Z2060⟩,⟨(R u87 Z2817 87),(R Z7062 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),(R Z5093 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z2096 u102 102),(R (R Z6292 u16 16) u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2850,(R Z7215 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u84 Z183 84),Z4214,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R Z5289 u102 102) u124 124),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R u43 Z2252 43),(R Z6494 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 Z3189 126),(R Z7430 u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z341,Z4680,Z341,Z341⟩,⟨(R u30 Z1626 30),Z5785,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨Z2484,Z6742,Z2484,Z2484⟩,⟨Z3417,(R Z7802 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u43 Z530 43),(R Z4912 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1887,Z6077,Z1887,Z1887⟩,⟨(R u84 Z2670 84),(R Z6946 u83 83),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R Z5157 u78 78) u102 102),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2175,(R Z6346 u64 64),Z2175,Z2175⟩,⟨Z2878,(R (R (R Z7308 u16 16) u83 83) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z227 65),Z4347,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u91 Z1296 91),Z5475,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u45 Z2311 45),(R Z6558 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3237,(R (R (R Z7511 u64 64) u83 83) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z369,Z4750,Z369,Z369⟩,⟨Z1742,(R (R Z5825 u102 102) u124 124),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z6817 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3465,(R Z7845 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R Z587 u16 16),Z4936,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1965,(R Z6122 u88 88),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z6977 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4096,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u87 Z1071 87),(R (R Z5175 u78 78) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z2218 43),(R Z6404 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7347 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z267,Z4562,Z267,Z267⟩,⟨(R u91 (R Z1412 u83 83) 91),Z5499,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u45 Z2330 45),(R Z6650 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3306 126),Z7623,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z400 u88 88),Z4783,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u43 Z1789 43),(R Z5976 u83 83),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z6883 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3525⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5018 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2048,Z6184,Z2048,Z2048⟩,⟨(R Z2783 u102 102),Z7025,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3765⟩⟩,⟨⟨⟨Z159,(R Z4156 u78 78),Z159,Z159⟩,⟨(R u30 Z1113 30),Z5216,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z2236 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3073 u64 64),(R (R Z7387 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z304,Z4608,Z304,Z304⟩,⟨Z1572,(R Z5764 u102 102),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6696,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3341,(R Z7678 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z470,(R Z4878 u102 102),Z470,Z470⟩,⟨Z1850,Z6020,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩,⟨⟨Z773,(R Z5048 u124 124),Z773,Z773⟩,⟨Z2064,(R Z6234 u16 16),Z2064,Z2064⟩,⟨(R u87 Z2822 87),(R Z7111 u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z809,(R Z5058 u78 78),Z809,Z809⟩,⟨Z2069,(R (R Z6246 u16 16) u88 88),Z2069,Z2069⟩,⟨Z2830,Z7152,Z2830,Z2830⟩⟩,⟨⟨(R Z167 u20 20),(R Z4168 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1131,Z5268,Z1131,Z1131⟩,⟨(R u107 Z2241 107),(R Z6470 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3105,(R Z7392 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z318,(R Z4636 u102 102),Z318,Z318⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5770,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R Z2457 u16 16),Z6713,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3357,(R (R Z7684 u64 64) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z489,Z4889,Z489,Z489⟩,⟨Z1862,(R Z6039 u16 16),Z1862,Z1862⟩,⟨Z2628,(R Z6929 u16 16),Z2628,Z2628⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2101 u102 102),(R Z6304 u88 88),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2861 u64 64),Z7280,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z189,Z4228,Z189,Z189⟩,⟨Z1216,(R Z5300 u124 124),Z1216,Z1216⟩,⟨(R u107 Z2275 107),Z6518,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3205 126),(R (R Z7452 u64 64) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u87 Z346 87),Z4708,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1661,(R Z5792 u102 102),Z1661,Z1661⟩,⟨(R u49 Z2495 49),(R Z6773 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7820,Z3437,Z3437⟩⟩,⟨⟨(R u107 Z551 107),(R Z4917 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u45 Z1898 45),Z6089,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2693 49),Z6963,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5162 u78 78) u124 124),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2201,(R (R Z6362 u83 83) u92 92),Z2201,Z2201⟩,⟨(R Z2890 u88 88),(R (R Z7322 u16 16) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4353,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R Z5483 u102 102),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 Z2316 109),Z6602,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R Z7573 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4760 u78 78) u102 102),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1754,(R Z5854 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2520 113),Z6833,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩,⟨⟨Z604,Z4960,Z604,Z604⟩,⟨Z2017,Z6140,Z2017,Z2017⟩,⟨(R Z2756 u62 62),(R Z6995 u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1097 30),(R Z5182 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u43 Z2224 43),Z6422,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7358 u16 16) u92 92),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z273,Z4572,Z273,Z273⟩,⟨(R u30 (R u29 Z1467 29) 30),(R Z5507 u124 124),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2338 45),Z6664,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,(R (R Z7646 u88 88) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z405 u88 88),(R Z4810 u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1807,(R Z5990 u92 92),Z1807,Z1807⟩,⟨(R u113 Z2554 113),(R Z6901 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3551⟩,⟨⟨(R Z693 u16 16),(R (R Z5033 u102 102) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2053,Z6202,Z2053,Z2053⟩,⟨Z2793,(R Z7033 u64 64),Z2793,Z2793⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z813,(R Z5066 u78 78),Z813,Z813⟩,⟨Z2083,(R Z6270 u16 16),Z2083,Z2083⟩,⟨Z2834,(R Z7173 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z176,(R Z4176 u78 78),Z176,Z176⟩,⟨(R (R Z1145 u88 88) u94 94),Z5272,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u43 Z2245 43),(R Z6478 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7417,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z331,Z4652,Z331,Z331⟩,⟨(R u87 Z1607 87),Z5775,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2476,(R Z6721 u92 92),Z2476,Z2476⟩,⟨Z3375,(R Z7711 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u90 Z505 90),Z4894,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1876,(R Z6048 u83 83),Z1876,Z1876⟩,⟨Z2645,(R Z6934 u88 88),Z2645,Z2645⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5149 u78 78) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6326,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R (R Z7293 u16 16) u83 83),Z2867,Z2867⟩⟩,⟨⟨(R u1 Z201 1),Z4252,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1223 u20 20) u23 23),(R Z5465 u102 102),(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u45 Z2300 45),(R Z6540 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7475,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z356,(R Z4733 u78 78),Z356,Z356⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z5806,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2506 113),Z6787,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7833,Z3454,Z3454⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4927,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u109 Z1931 109),(R Z6098 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z6967,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4052 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R Z5167 u78 78) u102 102),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92),(R (R (R u84 (R Z1037 u83 83) 84) u88 88) u92 92)⟩,⟨Z2205,(R Z6384 u83 83),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z255,Z4368,Z255,Z255⟩,⟨(R (R u90 Z1358 90) u94 94),Z5488,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2323 109),(R Z6628 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3292 126),(R Z7587 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z384,(R Z4764 u78 78),Z384,Z384⟩,⟨Z1772,(R Z5870 u124 124),Z1772,Z1772⟩,⟨(R u49 Z2525 49),Z6863,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3500⟩,⟨⟨(R Z614 u92 92),Z4965,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z2022,Z6156,Z2022,Z2022⟩,⟨(R u126 Z2762 126),Z7016,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4129 u78 78),Z141,Z141⟩,⟨(R u30 Z1103 30),(R (R Z5187 u78 78) u124 124),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z2228 107),Z6432,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7378 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4580 u124 124),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5756,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨Z2382,(R Z6670 u64 64),Z2382,Z2382⟩,⟨Z3323,(R (R Z7666 u64 64) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z440 65),Z4861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u107 Z1827 107),Z6006,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),Z6913,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3581⟩,⟨⟨(R Z748 u16 16),(R Z5039 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2057,Z6214,Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R Z7053 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,(R (R Z5070 u78 78) u124 124),Z823,Z823⟩,⟨Z2093,(R Z6276 u16 16),Z2093,Z2093⟩,⟨Z2844,(R Z7186 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z180,(R Z4188 u78 78),Z180,Z180⟩,⟨(R u87 Z1190 87),Z5284,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2249 43),(R Z6488 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),(R Z7427 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z335,Z4672,Z335,Z335⟩,⟨(R u91 Z1617 91),(R Z5780 u124 124),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2481,(R Z6730 u64 64),Z2481,Z2481⟩,⟨Z3399,(R Z7751 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z519 43),(R Z4904 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1884,(R Z6056 u88 88),Z1884,Z1884⟩,⟨(R u84 Z2664 84),Z6942,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z5153 u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨Z2872,(R Z7301 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5469,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2308 45),(R Z6548 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3234 u64 64),(R Z7488 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z363,Z4745,Z363,Z363⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5819 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6806 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,(R Z7841 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z573,Z4931,Z573,Z573⟩,⟨Z1959,(R Z6108 u16 16),Z1959,Z1959⟩,⟨(R u113 Z2719 113),(R Z6974 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R Z5172 u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z6398 u64 64) u83 83),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,(R (R Z7339 u16 16) u88 88),Z2960,Z2960⟩⟩,⟨⟨Z261,Z4556,Z261,Z261⟩,⟨(R (R u91 Z1409 91) u92 92),Z5495,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u109 Z2327 109),Z6642,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3300,(R Z7617 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z392,Z4774,Z392,Z392⟩,⟨Z1781,(R Z5966 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2530 49),Z6872,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3519⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨Z2044,Z6174,Z2044,Z2044⟩,⟨Z2773,Z7022,Z2773,Z2773⟩,Z3762⟩⟩,⟨⟨⟨Z152,(R Z4150 u78 78),Z152,Z152⟩,⟨(R u30 Z1109 30),Z5213,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u107 Z2233 107),Z6442,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3056,(R Z7384 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4596,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u30 (R u29 Z1522 29) 30),(R Z5761 u102 102),(R u30 (R u29 Z1522 29) 30),(R u30 (R u29 Z1522 29) 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6684,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3333,(R Z7674 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z460,(R Z4865 u124 124),Z460,Z460⟩,⟨Z1841,Z6014,Z1841,Z1841⟩,⟨(R u49 Z2587 49),(R Z6919 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3598⟩,⟨⟨Z753,(R Z5044 u124 124),Z753,Z753⟩,⟨Z2061,Z6222,Z2061,Z2061⟩,⟨Z2818,(R Z7066 u16 16),Z2818,Z2818⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),(R (R Z5094 u78 78) u102 102),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z2097 u102 102),(R Z6296 u83 83),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2852,(R Z7232 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z184 84),Z4216,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R Z5291 u102 102),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨(R u107 Z2269 107),Z6502,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3195 126),(R Z7431 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4684 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1627 30),(R Z5787 u124 124),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨Z2485,(R Z6747 u64 64),Z2485,Z2485⟩,⟨Z3432,Z7803,Z3432,Z3432⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4913 u78 78) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1888,Z6078,Z1888,Z1888⟩,⟨(R u84 Z2673 84),(R (R Z6947 u83 83) u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z926 90),(R Z5158 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2176,(R Z6348 u64 64),Z2176,Z2176⟩,⟨Z2880,(R (R (R Z7310 u16 16) u83 83) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z231 65),Z4349,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1341 90),Z5476,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2312 45),(R Z6560 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3238,(R (R Z7556 u64 64) u83 83),Z3238,Z3238⟩⟩,⟨⟨Z372,(R Z4751 u78 78),Z372,Z372⟩,⟨Z1743,(R Z5827 u102 102),Z1743,Z1743⟩,⟨(R u113 Z2515 113),(R Z6823 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7847 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z588 u16 16),Z4956,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1967,(R Z6124 u88 88),Z1967,Z1967⟩,⟨Z2731,(R Z6978 u88 88),Z2731,Z2731⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4100,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1072 87),(R Z5177 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z2219 43),Z6406,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 Z2978 126),(R (R Z7354 u16 16) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z268,Z4564,Z268,Z268⟩,⟨Z1432,(R Z5500 u124 124),Z1432,Z1432⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3310,(R Z7626 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z401,Z4803,Z401,Z401⟩,⟨(R u43 Z1792 43),Z5978,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2550 113),(R Z6885 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3545⟩,⟨⟨(R u109 Z657 109),Z5020,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2049,(R Z6186 u88 88),Z2049,Z2049⟩,⟨Z2787,(R Z7026 u64 64),Z2787,Z2787⟩,Z3769⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4158 u78 78) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1114,Z5217,Z1114,Z1114⟩,⟨(R u107 Z2237 107),(R Z6464 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3074 u64 64),(R Z7388 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z305,(R Z4612 u124 124),Z305,Z305⟩,⟨(R u29 Z1575 29),(R (R Z5765 u102 102) u124 124),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6698 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,(R Z7679 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z472,(R Z4879 u102 102),Z472,Z472⟩,⟨Z1853,Z6024,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z6925 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨Z774,Z5050,Z774,Z774⟩,⟨Z2065,(R Z6236 u16 16),Z2065,Z2065⟩,⟨(R u87 Z2823 87),(R Z7112 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z810,(R Z5063 u78 78),Z810,Z810⟩,⟨Z2080,(R (R Z6248 u16 16) u88 88),Z2080,Z2080⟩,⟨(R u87 Z2831 87),Z7158,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z172,(R Z4170 u78 78),Z172,Z172⟩,⟨Z1140,(R Z5269 u102 102),Z1140,Z1140⟩,⟨Z2242,(R Z6472 u88 88),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7396 u16 16) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z328,(R (R Z4640 u102 102) u124 124),Z328,Z328⟩,⟨(R u91 Z1604 91),(R Z5771 u124 124),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6715 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7686 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z495 90),Z4890,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1863,(R Z6040 u16 16),Z1863,Z1863⟩,⟨Z2633,(R Z6930 u16 16),Z2633,Z2633⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5099 u78 78) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6312 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7282 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z194,Z4232,Z194,Z194⟩,⟨Z1217,Z5302,Z1217,Z1217⟩,⟨(R u107 Z2277 107),Z6522,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R Z3206 u94 94) 126),Z7468,(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨Z348,(R Z4712 u124 124),Z348,Z348⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5797,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u49 Z2499 49),(R Z6777 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3439,(R Z7822 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4918 u78 78) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u45 Z1899 45),Z6092,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),Z6964,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4049 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5164 u78 78),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z2202,(R (R Z6364 u83 83) u92 92),Z2202,Z2202⟩,⟨(R Z2891 u88 88),(R Z7326 u16 16),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z244,Z4355,Z244,Z244⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R Z5484 u102 102),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u109 Z2317 109),Z6606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,(R Z7574 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z380,(R Z4761 u78 78),Z380,Z380⟩,⟨Z1755,Z5856,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z6842 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩,⟨⟨Z609,Z4961,Z609,Z609⟩,⟨Z2018,Z6148,Z2018,Z2018⟩,⟨Z2757,(R Z6997 u92 92),Z2757,Z2757⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4120,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,(R Z5183 u78 78),Z1098,Z1098⟩,⟨(R u43 Z2225 43),Z6424,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2999,(R (R (R Z7361 u16 16) u64 64) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z276,Z4574,Z276,Z276⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z5753 u102 102),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u109 Z2356 109),Z6665,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3320,(R (R Z7648 u88 88) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z406,Z4812,Z406,Z406⟩,⟨(R u107 Z1815 107),Z6000,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),Z6904,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3555⟩,⟨⟨Z724,(R Z5035 u102 102),Z724,Z724⟩,⟨Z2054,Z6206,Z2054,Z2054⟩,⟨Z2795,(R Z7035 u64 64),Z2795,Z2795⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,(R Z5067 u78 78),Z820,Z820⟩,⟨Z2084,(R Z6271 u16 16),Z2084,Z2084⟩,⟨Z2840,(R Z7181 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4178 u78 78) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5273,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u43 Z2246 43),(R Z6480 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7419,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4656,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1608,(R Z5776 u124 124),Z1608,Z1608⟩,⟨Z2478,Z6725,Z2478,Z2478⟩,⟨Z3378,(R (R Z7747 u64 64) u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z507 u78 78),(R Z4895 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨(R Z2651 u20 20),(R Z6936 u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3978 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z5150 u78 78),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6328,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2868,(R Z7294 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z206 1),Z4329,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1224 u20 20) u23 23),Z5466,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u45 Z2301 45),(R Z6542 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7478 u64 64),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z357,Z4736,Z357,Z357⟩,⟨Z1678,Z5807,Z1678,Z1678⟩,⟨(R u113 Z2507 113),Z6789,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7834,Z3455,Z3455⟩⟩,⟨⟨Z565,Z4928,Z565,Z565⟩,⟨(R Z1939 u102 102),(R Z6100 u64 64),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2713 113),Z6969,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R Z5168 u78 78) u102 102),(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z2206,(R Z6388 u83 83),Z2206,Z2206⟩,⟨Z2942,(R (R Z7335 u16 16) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z256,Z4553,Z256,Z256⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5489,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u109 Z2324 109),Z6630,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3293 126),(R Z7593 u92 92),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z386,(R (R Z4765 u78 78) u124 124),Z386,Z386⟩,⟨(R Z1778 u102 102),Z5960,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2526 49),Z6865,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3501⟩,⟨⟨(R Z615 u92 92),Z5012,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2032,Z6160,Z2032,Z2032⟩,⟨Z2764,Z7018,Z2764,Z2764⟩,Z3759⟩⟩,⟨⟨⟨Z146,(R Z4130 u78 78),Z146,Z146⟩,⟨(R u30 Z1104 30),(R Z5189 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z2229 107),Z6434,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R Z7380 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z296 u102 102),Z4586,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z5757,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6676,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,(R Z7669 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),Z4862,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1828 107),Z6007,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z6916 u64 64),Z2575,Z2575⟩,Z3582⟩,⟨⟨(R Z749 u16 16),Z5041,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2058,Z6216,Z2058,Z2058⟩,⟨(R Z2811 u23 23),(R (R Z7056 u16 16) u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z824 u78 78),(R Z5072 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z2094,(R Z6280 u16 16),Z2094,Z2094⟩,⟨Z2846,(R (R Z7187 u16 16) u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z181 84),Z4193,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1194 87),(R Z5286 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2250 43),(R (R Z6490 u64 64) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3185 126),(R Z7428 u88 88),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4674,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1618 87),Z5782,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2482,(R Z6732 u16 16),Z2482,Z2482⟩,⟨Z3401,(R (R Z7753 u64 64) u92 92),Z3401,Z3401⟩⟩,⟨⟨(R u43 Z521 43),(R Z4906 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1885,Z6073,Z1885,Z1885⟩,⟨Z2666,Z6944,Z2666,Z2666⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R (R Z5154 u78 78) u124 124),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2169,Z6338,Z2169,Z2169⟩,⟨Z2874,(R Z7303 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z225 65),(R Z4337 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5470 u124 124),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u45 Z2309 45),(R Z6550 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3235 u64 64),(R (R Z7505 u83 83) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z365,Z4747,Z365,Z365⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5823 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z6811,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z7842 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z579,Z4933,Z579,Z579⟩,⟨Z1962,Z6112,Z1962,Z1962⟩,⟨(R u113 Z2720 113),(R Z6975 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,⟨Z1042,(R Z5173 u78 78),Z1042,Z1042⟩,⟨(R u43 Z2216 43),(R (R Z6400 u64 64) u83 83),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u26 26),(R (R Z7340 u16 16) u88 88),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z262,(R Z4558 u102 102),Z262,Z262⟩,⟨(R (R u91 (R Z1410 u83 83) 91) u92 92),(R Z5496 u124 124),(R (R u91 (R Z1410 u83 83) 91) u92 92),(R (R u91 (R Z1410 u83 83) 91) u92 92)⟩,⟨(R u109 Z2328 109),Z6646,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u126 Z3304 126),Z7619,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z394,Z4778,Z394,Z394⟩,⟨(R Z1782 u102 102),Z5972,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2531 49),(R Z6873 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3522⟩,⟨⟨(R u45 Z622 45),Z5016,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2046,(R Z6178 u83 83),Z2046,Z2046⟩,⟨(R u126 Z2775 126),Z7023,(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3763⟩⟩,⟨⟨⟨Z154,(R Z4152 u78 78),Z154,Z154⟩,⟨(R u30 Z1110 30),(R Z5214 u102 102),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u107 Z2234 107),Z6444,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3061,(R Z7385 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z300,Z4600,Z300,Z300⟩,⟨(R u30 (R u29 Z1527 29) 30),(R Z5762 u102 102),(R u30 (R u29 Z1527 29) 30),(R u30 (R u29 Z1527 29) 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6690,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3337,(R Z7675 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z463,Z4867,Z463,Z463⟩,⟨Z1847,Z6016,Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3601⟩,⟨⟨Z758,Z5046,Z758,Z758⟩,⟨Z2062,Z6226,Z2062,Z2062⟩,⟨(R u87 Z2820 87),(R (R Z7067 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z829 u78 78),(R Z5095 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z2098 u102 102),Z6298,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2853,(R Z7234 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z185,Z4220,Z185,Z185⟩,⟨(R (R u87 Z1198 87) u88 88),Z5292,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2270 107),Z6508,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3196 126),(R Z7432 u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u87 Z343 87),Z4692,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1630,(R Z5789 u102 102),Z1630,Z1630⟩,⟨Z2486,Z6758,Z2486,Z2486⟩,⟨Z3433,Z7804,Z3433,Z3433⟩⟩,⟨⟨(R u107 Z545 107),(R Z4914 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1889,Z6080,Z1889,Z1889⟩,⟨(R Z2675 u124 124),(R Z6951 u83 83),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z927 90),(R Z5159 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2177,(R Z6350 u83 83),Z2177,Z2177⟩,⟨Z2883,(R (R Z7314 u16 16) u83 83),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z232 65),Z4350,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1342 90),(R Z5478 u124 124),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2313 109),(R Z6562 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R (R Z7568 u88 88) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R Z375 u16 16),(R Z4753 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1744,(R Z5828 u102 102),Z1744,Z1744⟩,⟨(R u113 Z2516 113),(R Z6825 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7850 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z590 u16 16),Z4957,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1969,Z6126,Z1969,Z1969⟩,⟨Z2734,(R Z6979 u88 88),Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1093 u93 93),(R Z5178 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u43 Z2221 43),(R Z6410 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7355 u16 16) u92 92),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z269,Z4566,Z269,Z269⟩,⟨(R (R (R Z1434 u20 20) u26 26) u27 27),Z5502,(R (R (R Z1434 u20 20) u26 26) u27 27),(R (R (R Z1434 u20 20) u26 26) u27 27)⟩,⟨(R u45 Z2333 45),Z6658,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3315 u124 124),Z7628,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4807,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u43 Z1793 43),Z5980,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2551 113),(R Z6889 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3546⟩,⟨⟨(R u109 Z659 109),(R Z5029 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2050,(R Z6188 u88 88),Z2050,Z2050⟩,⟨Z2789,Z7027,Z2789,Z2789⟩,Z3771⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4160 u78 78) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1115 30),Z5218,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z2238 107),(R Z6466 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3075 u64 64),(R Z7389 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z307,Z4620,Z307,Z307⟩,⟨(R u29 Z1576 29),(R Z5767 u102 102),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2435,(R Z6700 u64 64),Z2435,Z2435⟩,⟨Z3352,(R (R Z7681 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z477,Z4883,Z477,Z477⟩,⟨Z1856,Z6032,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z6926 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩,⟨⟨Z775,(R Z5051 u124 124),Z775,Z775⟩,⟨Z2066,(R (R Z6240 u16 16) u83 83),Z2066,Z2066⟩,⟨Z2827,(R Z7114 u88 88),Z2827,Z2827⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30801 ok30801)
