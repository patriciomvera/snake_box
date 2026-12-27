import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s29717 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600015) (lf 9371873836529263165504) (lf 7449600015) (lf 7449600015)) (node (lf 62127843434513) (lf 6936714436824497684488) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 7674692301558441803812) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7453250302387237781643) (lf 16912769148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 950357387305697292) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827015) (lf 6936768482219049484300) (lf 1827015) (lf 1827015)) (node (lf 139104933028069) (lf 130853293113386) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659219) (lf 17046683676) (lf 10134659219) (lf 10134659219)) (node (lf 139100905971885) (lf 1062965521542905892) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827023) (lf 846764700808478740) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675216444) (lf 7674728343549600366652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 113262583201856) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 1071972722408276028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 11409817642) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833297) (lf 8855392028460266979400) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353737) (lf 6789194527430081380360) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722695729) (lf 8781713118765142343716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927820697673220230) (lf 1080987068958376032) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 466997) (lf 1004396184921784334) (lf 466997) (lf 466997)) (node (lf 1777877) (lf 8707800028486463782924) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 7674701315354766327856) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 1008911876090232860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702576) (lf 130856045035630) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942181) (lf 93468420816916) (lf 942181) (lf 942181)) (node (lf 14093884496544902398014) (lf 129755123646526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825606693) (lf 136353267253326) (lf 3825606693) (lf 3825606693)) (node (lf 7969930299079227113608) (lf 1044957723055947856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 846777895753318456) (lf 136905372803273) (lf 136905372803273)) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 105557411520540) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339638579237) (lf 9298276037806919712880) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 8560145008904202862600) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057660081) (lf 1044932981225750578) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10035389073414974177288) (lf 116557896908816) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819341467) (lf 950360686377500692) (lf 12819341467) (lf 12819341467)) (node (lf 1810635) (lf 801728704132038670) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 134152230699056) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14564139169) (lf 1117009263874179100) (lf 14564139169) (lf 14564139169)) (node (lf 869298094524989600) (lf 1071972721602969648) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1925283) (lf 9002857866071852417044) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 103915728511147) (lf 139654620758136) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802479684) (lf 1099009165123027054) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16040943819) (lf 15839002732) (lf 16040943819) (lf 16040943819)) (lf 3391829))) (node (node (node (lf 9731907717) (lf 13423370312) (lf 9731907717) (lf 9731907717)) (node (lf 64325524299813) (lf 950367282642059272) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 13960003664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 97317584773261) (lf 8855364976076177129488) (lf 97317584773261) (lf 97317584773261)) (node (lf 35738221977629) (lf 116011228725310) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389402717) (lf 103363622961166) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 103366441533496) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164980977407000588) (lf 14228488276) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 1004407182856798264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1098968479770247204) (lf 15638241477) (lf 15638241477)) (lf 3490077)) (node (node (lf 130303739076749) (lf 8265096207105371308084) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 747678911130927112) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399415980) (lf 6789194542823244169252) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 532529) (lf 9371900858127027437632) (lf 532529) (lf 532529)) (node (lf 7584096337) (lf 765703205245239304) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796814) (lf 103365099356196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95117487743115) (lf 17047249022) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322458773) (lf 950367282910494732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 97865930522636) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 97868346441776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 136350985551900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 14161313828) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 6567779561946705330196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245757) (lf 8781587031169715273788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125906229502117) (lf 136352327729216) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 14966816828) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 882802294725836848) (lf 15503777959) (lf 15503777959)) (lf 3326269))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 131953275011216) (lf 9371900865823608832078) (lf 131953275011216) (lf 131953275011216)) (node (lf 1080987069898670280) (lf 8560081958509419560968) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111225344864161882050265136) (lf 134151425392676) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113259295359110) (lf 94567663894544) (lf 113259295359110) (lf 113259295359110)) (node (lf 991289) (lf 950362884998135822) (lf 991289) (lf 991289)) (node (lf 16711885001) (lf 127552744914956) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 8560172052492199690288) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237127) (lf 1144019866924613660) (lf 1237127) (lf 1237127)) (node (lf 106115691421857) (lf 1004399485335765034) (lf 106115691421857) (lf 106115691421857)) (node (lf 106994141370981130044981282) (lf 96766955749396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310388927) (lf 114362363281476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7046897701) (lf 131955623329876) (lf 7046897701) (lf 7046897701)) (node (lf 8560262142083443753096) (lf 14966980688) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117020816129425608) (lf 1044938478381236284) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539273))) (node (node (node (lf 11208302727) (lf 131954482479132) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834773) (lf 1004379691844468744) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 8781695088973470040072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 936849888703545400) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 79724190736521) (lf 138548129792016) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259563) (lf 1062965520469164052) (lf 12819259563) (lf 12819259563)) (node (lf 2056415) (lf 828753600431194126) (lf 2056415) (lf 2056415)) (node (lf 136905641238745) (lf 7674692309255023198258) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 972878685320429716) (lf 1135030259721961500) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1663171) (lf 14966718512) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 127553281785876) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 134156257230956) (lf 3375377) (lf 3375377))) (node (node (lf 95119232770189) (lf 1008905284121002036) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285399777292) (lf 16376389748) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1941613) (lf 792724804888559652) (lf 1941613) (lf 1941613)) (lf 3539285))) (node (node (node (lf 900799099506311300) (lf 14228414548) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 1044957718224109576) (lf 101716973740197) (lf 101716973740197)) (node (lf 974931) (lf 10738565132) (lf 974931) (lf 974931)) (node (lf 66528305913909) (lf 15570616424) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817673) (lf 9298239956233342550032) (lf 114909770817673) (lf 114909770817673)) (node (lf 1423172670715232284) (lf 130856850292846) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 6241820701) (lf 107761669537806) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 8707746009480191049784) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038557708) (lf 16912842876) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13893181639) (lf 1044951124375568440) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 97867676254258) (lf 15906676901) (lf 15906676901)) (lf 3309861)) (node (node (lf 8707655931444491223180) (lf 9150593965840568942644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 91270203637768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574827) (lf 8781442902787499622436) (lf 69826572574827) (lf 69826572574827)) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 9150666030031676768320) (lf 7583834161) (lf 7583834161)) (node (lf 62127843385361) (lf 846767998538055688) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8560172045895129923620) (lf 1974385) (lf 1974385))) (node (node (lf 94567664820362) (lf 1008905283517022260) (lf 94567664820362) (lf 94567664820362)) (node (lf 9002839869819446395028) (lf 1062965519932293132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385289) (lf 8707691942095406694412) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 7010609521500759752752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10182981059645553156100) (lf 1008905279020367900) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 17047224511) (lf 116010423468082) (lf 17047224511) (lf 17047224511)) (node (lf 123709890896033) (lf 8560027921910960783380) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703836) (lf 127555966140476) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1044951125180874820) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121098345) (lf 1071953479075741744) (lf 8121098345) (lf 8121098345)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 10939924496) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 1080987069898621072) (lf 97865662087176) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192107241) (lf 846773498109460528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361898509) (lf 1116971880478375952) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120705081) (lf 1071979316391034894) (lf 8120705081) (lf 8120705081)) (node (lf 1007709) (lf 130851279847436) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 8781587024572645507120) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458903) (lf 1135017065582231580) (lf 12416458903) (lf 12416458903)) (node (lf 106115557171377) (lf 1071979318270083114) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 9002812830075578630164) (lf 1876163) (lf 1876163)) (node (lf 1148553160883421374) (lf 130855037943876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7046832137) (lf 131956428636256) (lf 7046832137) (lf 7046832137)) (node (lf 13893197963) (lf 1071984269629177960) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 12751994942) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 11208417415) (lf 1409187) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 950349690455752712) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 129751499767816) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 1044938478783889468) (lf 7852679219) (lf 7852679219))) (node (node (lf 97316511015049) (lf 7084360451406527102992) (lf 97316511015049) (lf 97316511015049)) (node (lf 16845791403) (lf 14966489108) (lf 16845791403) (lf 16845791403)) (node (lf 1728667) (lf 8560054940210190172174) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 107764085456946) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269787) (lf 1144046255204073500) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 1044951123972915250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 130851816718356) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 103915728511141) (lf 1080980470345105492) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 6493884492663606050824) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 1044926384021766180) (lf 132507057873069) (lf 132507057873069)) (lf 3440987))) (node (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1071979315988381704) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 90169349013516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434528969722038816768052) (lf 96768432144426) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7674566190327676371080) (lf 12885426204) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953559213) (lf 122606687911972) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 8781713106670514438158) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 114361557975096) (lf 2056435) (lf 2056435))) (node (node (lf 123708011454609) (lf 113261777895476) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165191) (lf 1098994319904112696) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 107763280904260) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 4228259883) (lf 9298239976024551850036) (lf 4228259883) (lf 4228259883)) (node (lf 6510223439) (lf 828750301493657608) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 7674647265562168016932) (lf 7584211023) (lf 7584211023)) (lf 3375473)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 7583703057) (lf 9372062987713613070400) (lf 7583703057) (lf 7583703057)) (node (lf 114912858284177) (lf 1071947979906990088) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913489) (lf 8781587017975575740452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301739535) (lf 1008916274136809539) (lf 5301739535) (lf 5301739535)) (node (lf 1396180759832100914) (lf 122606285078542) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 8120901705) (lf 7674728317161321299980) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618382004) (lf 8707709976285125509168) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925125) (lf 1144013269854748700) (lf 12147925125) (lf 12147925125)) (node (lf 35738222010417) (lf 116011631427652) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013431976714764448) (lf 882796796362391572) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 9335178535360133824700) (lf 134153036005436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15436406946) (lf 139651399532616) (lf 15436406946) (lf 15436406946)) (node (lf 128106595131529) (lf 14966882372) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 846774597218435122) (lf 132506789404873) (lf 132506789404873)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 9372026969911710318676) (lf 16308920467) (lf 16308920467)) (node (lf 1728707) (lf 7674692286165279014920) (lf 1728707) (lf 1728707)) (node (lf 132507192074417) (lf 1062946280223637552) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26939175837705) (lf 98965710602256) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711688377) (lf 116009215361044) (lf 16711688377) (lf 16711688377)) (node (lf 1007643) (lf 81373390077966) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 127555160834096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12416360585) (lf 1117005965339246620) (lf 12416360585) (lf 12416360585)) (node (lf 869299194305118384) (lf 950367285326413872) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 130855843250256) (lf 3285391) (lf 3285391))) (node (node (lf 11611234443) (lf 136355548954736) (lf 11611234443) (lf 11611234443)) (node (lf 7315529797) (lf 1071986467847127148) (lf 7315529797) (lf 7315529797)) (node (lf 16846266603) (lf 1071984265401319528) (lf 16846266603) (lf 16846266603)) (lf 3440975))) (node (node (node (lf 4899086345) (lf 13087703092) (lf 4899086345) (lf 4899086345)) (node (lf 31339638464533) (lf 1004399483054063624) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 7674485122781442850828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 12752044094) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114910844559503) (lf 8855301925681393827856) (lf 114910844559503) (lf 114910844559503)) (node (lf 1126004373065121946) (lf 122607358967856) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 9224371956932425629850) (lf 96766553096206) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 130853829984306) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537051025429) (lf 12081004596) (lf 33537051025429) (lf 33537051025429)) (node (lf 125908377182341) (lf 14161428530) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 801730904363253796) (lf 7852564517) (lf 7852564517)) (lf 3375389)) (node (node (lf 130304812916909) (lf 1117024660526923888) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967751) (lf 6051171642093026263048) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 7674611236765148987428) (lf 139104396091565) (lf 139104396091565)) (lf 3408225))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 950340894631034892) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777815) (lf 1044926382411153420) (lf 1777815) (lf 1777815)) (node (lf 136905641320629) (lf 8560172049193664806954) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7674638256168252833928) (lf 15033171996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091053) (lf 1004406082002976804) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 738678309751390228) (lf 794719) (lf 794719)) (node (lf 68727329366077) (lf 129754720993336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 417827) (lf 136351522422836) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 950373883201585212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 130853025087598) (lf 16040927463) (lf 16040927463)) (lf 3227955)) (node (node (lf 7449485327) (lf 9371846814931498893376) (lf 7449485327) (lf 7449485327)) (node (lf 62127843434569) (lf 1062937482117349384) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192090831) (lf 7674674287159932289060) (lf 132507192090831) (lf 132507192090831)) (lf 3482023))))) (node (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 1360147564766560298) (lf 8265096213702441074752) (lf 1360147564766560298) (lf 1360147564766560298)) (node (lf 6510223433) (lf 7010501413119470108680) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452495) (lf 8560136017098110894116) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 950360685840629772) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 7674638245168773726220) (lf 2023647) (lf 2023647)) (node (lf 139104933028053) (lf 134151828045866) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10403094675) (lf 109962706092060) (lf 10403094675) (lf 10403094675)) (node (lf 1135012671898681516) (lf 1071972720797663268) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2089183) (lf 1098966279941685268) (lf 2089183) (lf 2089183)) (node (lf 14020088513050138345532) (lf 8560172059089269456956) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 1098994320172548156) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 801737501433020464) (lf 16040911047) (lf 16040911047)) (lf 3424567))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607889) (lf 8855446071655795523656) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 6936768480020026228744) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 9003074047650059616292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927820697673220230) (lf 1117015865977405536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120639541) (lf 1004399483456716814) (lf 8120639541) (lf 8120639541)) (node (lf 15101272265) (lf 8781587004781436207116) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 8781505959779352690736) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 1080969471201902620) (lf 1237015) (lf 1237015)) (node (lf 1441187619047669808) (lf 134154579918964) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942187) (lf 6567833605142233874452) (lf 942187) (lf 942187)) (node (lf 14093884496544365527102) (lf 130854635290686) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288637449) (lf 138552290541646) (lf 3288637449) (lf 3288637449)) (node (lf 8560226109437932765320) (lf 1062965524495695952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 1044936279357980728) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585))) (node (node (node (lf 1105927) (lf 105557613084700) (lf 1105927) (lf 1105927)) (node (lf 31339638579221) (lf 9372081028500401651824) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 104462731952136) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 11946737714) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10035389090457605750796) (lf 123154966773776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12685041835) (lf 950362885400789012) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 936836692953399310) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 7674674294856513683506) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14564139145) (lf 1135023662652096540) (lf 14564139145) (lf 14564139145)) (node (lf 565315) (lf 1071979318672736304) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 103364025614356) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 134155988795496) (lf 3178765) (lf 3178765))) (node (node (lf 97318390292621) (lf 139654889193596) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094292082700) (lf 15973638254) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943787) (lf 15973220462) (lf 16040943787) (lf 16040943787)) (lf 3424597))) (node (node (node (lf 110510650499205) (lf 13825761358) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299797) (lf 950373879711924232) (lf 64325524299797) (lf 64325524299797)) (node (lf 729159) (lf 91270203670540) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1062977066549215336) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817677) (lf 8855391997673941401616) (lf 114909770817677) (lf 114909770817677)) (node (lf 68723839311925) (lf 122608298491966) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321693) (lf 7674701296663068655630) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 7674701319752812838968) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164998020038606868) (lf 15033794656) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276495052932) (lf 950367285863284792) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 11007164452) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 130304812884109) (lf 8855392017465150701620) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125297862) (lf 6493920521460625080328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 6936768495413189017636) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 401425) (lf 8855446067257749012544) (lf 401425) (lf 401425)) (node (lf 6510223377) (lf 792724803009511432) (lf 6510223377) (lf 6510223377)) (node (lf 1144046262788374734) (lf 8560145024297365651492) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 95117487743109) (lf 98967590559796) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 950373879980359692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023575) (lf 7231952416195958210572) (lf 2023575) (lf 2023575)) (node (lf 136905641074869) (lf 7231952435987167510576) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1220629) (lf 864790088797028380) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 14966620196) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 6789140490831622602772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527069) (lf 114361826410556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 14161526846) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 936845490254381104) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 1080969475564863632) (lf 8855446074954330406990) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1008921229322158224) (lf 8781442887394336833544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13577312605488510795824) (lf 1044928583179239466) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 4362543157) (lf 1004407180038225934) (lf 4362543157) (lf 4362543157)) (node (lf 1777865) (lf 8781713105571002810380) (lf 1777865) (lf 1777865)) (node (lf 17114800375) (lf 107763951239216) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805764245) (lf 954873077803057180) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389105) (lf 1004403883382341674) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 6789203541226405904404) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678942) (lf 127556503011396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7046733833) (lf 136353669906516) (lf 7046733833) (lf 7046733833)) (node (lf 1663051) (lf 1062977069569114216) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465800) (lf 1098981673909780540) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 136352529055772) (lf 10134610055) (lf 10134610055)) (node (lf 64325524299827) (lf 950337595827666952) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 127552476479496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919390896) (lf 1044936279760633912) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520417992845) (lf 139647641436176) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819194011) (lf 1071972719723921428) (lf 12819194011) (lf 12819194011)) (node (lf 1826971) (lf 936839991488282638) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 8560136024794692288562) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 972878684649324680) (lf 1144037459110920220) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1613893) (lf 950360688390766642) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 8781713109969049321492) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 134156391448686) (lf 3408145) (lf 3408145))) (node (node (lf 130303739125925) (lf 1116991675178090548) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802430476) (lf 5239505895649074839560) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8389533805) (lf 828753601907589156) (lf 8389533805) (lf 8389533805)) (lf 3359063))) (node (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 1062965519663857672) (lf 101716973740181) (lf 101716973740181)) (node (lf 974919) (lf 747687707492515852) (lf 974919) (lf 974919)) (node (lf 68727329300565) (lf 15839051884) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114910844559497) (lf 9298275985030361579536) (lf 114910844559497) (lf 114910844559497)) (node (lf 1423205656265465908) (lf 134154579869812) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1024093) (lf 8707800029585975410702) (lf 1024093) (lf 1024093)) (node (lf 17114816755) (lf 107764488110136) (lf 17114816755) (lf 17114816755))) (node (node (lf 12953329809) (lf 17047060606) (lf 12953329809) (lf 12953329809)) (node (lf 15503794375) (lf 1062965522885083192) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 101166211137592) (lf 16443547845) (lf 16443547845)) (lf 3162411)) (node (node (lf 8707709976289488486540) (lf 9298167918430513791028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 765699906710355976) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574823) (lf 96768029491236) (lf 69826572574823) (lf 69826572574823)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 7583703057) (lf 9298239982621621616704) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 936839991085629448) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 107763145932836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 94567463469188) (lf 927847087293972544) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 1071972719187050508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901717) (lf 101164465455116) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 7231970450385677025328) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12147925139) (lf 1080962874132037660) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 116010826121272) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 9002749779680795328532) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703804) (lf 9003074060844199149628) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026919682161262724) (lf 131954818023496) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 1062965523690389572) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 1098975076840013872) (lf 7584161865) (lf 7584161865)) (lf 3473729))) (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (node (lf 11289920812058490978322) (lf 9298167936022699835476) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728595) (lf 7674674271766769500168) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 855780697364217904) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 26939175854089) (lf 1134986279256293392) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526453) (lf 1098994317085540366) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 134149814779916) (lf 761883) (lf 761883)) (node (lf 1144050661371822310) (lf 114361021104176) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 12416376969) (lf 1144024264971190300) (lf 12416376969) (lf 12416376969)) (node (lf 106115557171361) (lf 14161362986) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876131) (lf 97866467393556) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 134153572876356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046897673) (lf 136354475212896) (lf 7046897673) (lf 7046897673)) (node (lf 1053955576127045770) (lf 1099005866588143720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 13154648132) (lf 7315742763) (lf 7315742763)) (lf 3490125))) (node (node (node (lf 13356032135) (lf 1409091) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286629) (lf 1004392885984198664) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330671253) (lf 134149546344456) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 1098981674312433724) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 8855247882485865283600) (lf 114908697059465) (lf 114908697059465)) (node (lf 855787295240175770) (lf 14966636704) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2056395) (lf 8781415869095107444750) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 114361155321906) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269907) (lf 1135043453861691420) (lf 1269907) (lf 1269907)) (node (lf 125908377215173) (lf 1062965522482430002) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (lf 3227925)) (node (node (lf 97318390243469) (lf 1117009267364134996) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 76974940848136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 1071947981786038308) (lf 139104127639725) (lf 139104127639725)) (lf 3473755))) (node (node (node (lf 10403029131) (lf 16107044899) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 1098994316682887176) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 792724803277946892) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 97867943788586) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7674638247921714299016) (lf 13422362652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16980123837) (lf 1004399484933111844) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 129751902421006) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 8707908139066776682552) (lf 2056427) (lf 2056427))) (node (node (lf 123158188531856) (lf 116560312827956) (lf 123158188531856) (lf 123158188531856)) (node (lf 8486430125394151096454) (lf 14161477688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 114360350670928) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 3288686607) (lf 9298276004821570879540) (lf 3288686607) (lf 3288686607)) (node (lf 7583965263) (lf 846764700003172360) (lf 7583965263) (lf 7583965263)) (node (lf 8523735143) (lf 9002812838871671652388) (lf 8523735143) (lf 8523735143)) (lf 3408241)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 62126769446929) (lf 9372081002112122585152) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353743) (lf 1098969577671262216) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 114360215797796) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113809185431691) (lf 1008919572671742019) (lf 113809185431691) (lf 113809185431691)) (node (lf 1396180759832100886) (lf 950349690858405902) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 15101272277) (lf 8560172032700990390284) (lf 15101272277) (lf 15101272277)) (node (lf 9150688575524852891828) (lf 8781496952580097933360) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408773) (lf 900825483422728220) (lf 14295408773) (lf 14295408773)) (node (lf 11806208975238779568176) (lf 127557510152296) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976714698912) (lf 1044926382948024340) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139544861982818492) (lf 7674728344649111994430) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 126455045701766) (lf 116562057658446) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107668971721) (lf 1044949469739245648) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1044932980823097394) (lf 136904835915977) (lf 136904835915977)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 1116999919636250640) (lf 11074183301) (lf 11074183301)) (node (lf 1089970077883973778) (lf 9298240000213807661152) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 8560136001704948105224) (lf 1990867) (lf 1990867)) (node (lf 132507191877809) (lf 1098975077242667056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261812) (lf 950349691261059092) (lf 136352328261812) (lf 136352328261812)) (node (lf 104576584825608356753915930) (lf 738678309348737038) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164280) (lf 8781713125362212110384) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14563844233) (lf 1135020364117164060) (lf 14563844233) (lf 14563844233)) (node (lf 869299194305118368) (lf 950373882396278832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 101165002326036) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 134154378182736) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 138554572243056) (lf 15772000427) (lf 15772000427)) (node (lf 5436383245) (lf 1099008065611399276) (lf 5436383245) (lf 5436383245)) (node (lf 15906726091) (lf 1099005863165591656) (lf 15906726091) (lf 15906726091)) (lf 3457359))) (node (node (node (lf 9731907719) (lf 12886237248) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864357) (lf 950357387037261832) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 8559928838321111941132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1044942876830400580) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 9150449830861283524624) (lf 88520417976457) (lf 88520417976457)) (node (lf 1126003272882405530) (lf 116010826072120) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810525) (lf 101164599672846) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 134152364916786) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 12886310976) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276696404162) (lf 14966734898) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 828752502127525924) (lf 6778560549) (lf 6778560549)) (lf 3391773)) (node (node (lf 130304007577741) (lf 8265006135112823734324) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 6493893499862860808200) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127590573) (lf 8560054952304818077732) (lf 139104127590573) (lf 139104127590573)) (lf 3440993))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 116009215295500) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728711) (lf 1062940780920668172) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 8560226092389193351210) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 16107044892) (lf 3422724115) (lf 3422724115)) (node (lf 106115557138605) (lf 950373881590972452) (lf 106115557138605) (lf 106115557138605)) (node (lf 778319) (lf 91270203736084) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 134152767569976) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1351843) (lf 138550545711156) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 1044951124644003900) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 134151559970932) (lf 16577798375) (lf 16577798375)) (lf 3277107)) (node (node (lf 4228210703) (lf 8265069192104676802624) (lf 4228210703) (lf 4228210703)) (node (lf 44535523123217) (lf 1098966279136378888) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735783) (lf 8707691955289546227748) (lf 140203907735783) (lf 140203907735783)) (lf 3506545))))) (node (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 1360147564766560270) (lf 8855392024062220468288) (lf 1360147564766560270) (lf 1360147564766560270)) (node (lf 7583965257) (lf 8781388844198808289288) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 8707709969688055742500) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946296333) (lf 16913031292) (lf 1946296333) (lf 1946296333)) (node (lf 134702859460773) (lf 1004403881369075724) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 8560081960708442816524) (lf 1826967) (lf 1826967)) (node (lf 139104933028021) (lf 6789203556619568693296) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013707411) (lf 116559775957020) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1071979317867429924) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 10738630676) (lf 1843297) (lf 1843297)) (node (lf 14020088509751603462204) (lf 8707746011679214305340) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348927598900822020) (lf 123158187999296) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485861384) (lf 1099000917242314812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 828759099197292592) (lf 16040911015) (lf 16040911015)) (lf 3178813))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 105564995944592) (lf 9298276015816687157320) (lf 105564995944592) (lf 105564995944592)) (node (lf 132505178546321) (lf 7231916385199915925512) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992464) (lf 129753378816036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113259362508938) (lf 1117024662070427760) (lf 113259362508938) (lf 113259362508938)) (node (lf 532537) (lf 950360685974847502) (lf 532537) (lf 532537)) (node (lf 16711950553) (lf 114358605185036) (lf 16711950553) (lf 16711950553)) (node (lf 991351) (lf 104465416306736) (lf 991351) (lf 991351))) (node (node (lf 188435) (lf 1116998268757737500) (lf 188435) (lf 188435)) (node (lf 1441187618913452080) (lf 1728678) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876611) (lf 6789194534027151147028) (lf 876611) (lf 876611)) (node (lf 14093884494345342271550) (lf 8560226106682844512324) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7046832165) (lf 139651802185806) (lf 7046832165) (lf 7046832165)) (node (lf 8560262138234951729288) (lf 1098994321514725456) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465828) (lf 1098979474886524984) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457353))) (node (node (node (lf 1006706695) (lf 113260637044764) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864371) (lf 116010288668720) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 107761266884616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 846777896155971640) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10035389090457605750792) (lf 131951059927056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041819) (lf 950367283447365652) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 10738581518) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 9002839868166017318962) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828750302433935496) (lf 1144030862041055260) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1614019) (lf 1098994319367241776) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 107762072190996) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 9003083094431732973676) (lf 3244301) (lf 3244301))) (node (node (lf 130304007577771) (lf 900818893063913524) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688330010636) (lf 15973736558) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 15772246187) (lf 16375873652) (lf 15772246187) (lf 15772246187)) (lf 3473749))) (node (node (node (lf 13490004101) (lf 13826023502) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 1004417075240370184) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 792721504743063564) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 1071984265803972712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114910844559501) (lf 9150539902853831098384) (lf 114910844559501) (lf 114910844559501)) (node (lf 68723839311901) (lf 116011631378500) (lf 68723839311901) (lf 68723839311901)) (node (lf 761941) (lf 104463134605326) (lf 761941) (lf 761941)) (node (lf 16980599027) (lf 104465953177656) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020038606860) (lf 16107536496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 950373882933149752) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 93469629743146) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 6936768500368374268044) (lf 9298113875234985246772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8191291231262545068174) (lf 81372987424776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 7674638258362913259556) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 1138823) (lf 1138823)) (node (lf 925745) (lf 9298167925027583557696) (lf 925745) (lf 925745)) (node (lf 7583965201) (lf 801732002264268808) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788341966) (lf 104464611000356) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 774698310208405636) (lf 109964250415176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 1044951121422778380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002143725928598) (lf 7674674273965792755724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461525) (lf 8707691961886615994416) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 900818886352863260) (lf 46732801187861) (lf 46732801187861)) (node (lf 1040447) (lf 122606956363818) (lf 1040447) (lf 1040447)) (node (lf 1585320401457348688) (lf 6936714443421567451156) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527037) (lf 8781695117560772362300) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 810742502000967812) (lf 139650862661696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614601) (lf 14966833214) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032807) (lf 1044931881311469616) (lf 8121032807) (lf 8121032807)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 131954281685136) (lf 9298276019115222040654) (lf 131954281685136) (lf 131954281685136)) (node (lf 1080978823360086160) (lf 9002803816279254106120) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488242360368) (lf 11409866794) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9346855575561) (lf 900799095143366672) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 950367283044712462) (lf 66524816023605) (lf 66524816023605)) (node (lf 2040025) (lf 9003074034455920082956) (lf 2040025) (lf 2040025)) (node (lf 16712130791) (lf 8560226095687728234544) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 1080973869248479260) (lf 12416376981) (lf 12416376981)) (node (lf 106115691389089) (lf 1004407181917274154) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925349) (lf 6936777493816350752788) (lf 1925349) (lf 1925349)) (node (lf 1148555360443547838) (lf 8781713136357328388164) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825606665) (lf 138552693194836) (lf 3825606665) (lf 3825606665)) (node (lf 647243) (lf 1062977070374420584) (lf 647243) (lf 647243)) (node (lf 1117024664621449416) (lf 12617777212) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 138546787147804) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 1004380791356112904) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 8781713103371979554824) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367650955440) (lf 1098979475289178168) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97316511015053) (lf 1116987275252531216) (lf 97316511015053) (lf 97316511015053)) (node (lf 16845889707) (lf 1098994317488193556) (lf 16845889707) (lf 16845889707)) (node (lf 1728715) (lf 1044926382545371150) (lf 1728715) (lf 1728715)) (node (lf 136905641107641) (lf 9002857882564526833714) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878685320429704) (lf 1117024657037197340) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5704851525) (lf 1004406082942500914) (lf 5704851525) (lf 5704851525)) (node (lf 7852597349) (lf 9003074038853966594068) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 130304812884139) (lf 1080973873275338824) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 720652915320127496) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 846768000417103908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424599))) (node (node (node (lf 1812045835) (lf 14228676692) (lf 1812045835) (lf 1812045835)) (node (lf 134702591025331) (lf 1062972116733624328) (lf 134702591025331) (lf 134702591025331)) (node (lf 581655) (lf 7674584201973245181964) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 15973269614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114910844690577) (lf 1409052) (lf 114910844690577) (lf 114910844690577)) (node (lf 1423205656064065564) (lf 1826976) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 761885) (lf 114358739402766) (lf 761885) (lf 761885)) (node (lf 17114816747) (lf 8560226100085774745656) (lf 17114816747) (lf 17114816747))) (node (node (lf 15100813457) (lf 105565196386356) (lf 15100813457) (lf 15100813457)) (node (lf 13490512007) (lf 1062972119954849848) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 103365234393148) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 8707709974640019669132) (lf 9371954894725486215220) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 792721504474628104) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 6789203550022498926628) (lf 69826572574799) (lf 69826572574799)) (lf 3260781)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 4362477585) (lf 9372026958916594040896) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573321) (lf 1044926382142717960) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946257) (lf 8560226089090658467876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 94567664820356) (lf 1008911880586788928) (lf 94567664820356) (lf 94567664820356)) (node (lf 9002857885867424645268) (lf 1098994316951322636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 103363488743436) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513108) (lf 7674692308155511570480) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408787) (lf 1116991671687872540) (lf 14295408787) (lf 14295408787)) (node (lf 35738356260913) (lf 116011094556732) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976714764496) (lf 90169885884436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1139548161054572732) (lf 129754989428796) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412526040113556504708) (lf 136352864600136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 1098994320709419076) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032777) (lf 11812470832) (lf 8121032777) (lf 8121032777)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (node (lf 12148170899) (lf 9150666041026793046100) (lf 12148170899) (lf 12148170899)) (node (lf 696403) (lf 101164197019656) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 936845490657034288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44531361898505) (lf 1143993478645252112) (lf 44531361898505) (lf 44531361898505)) (node (lf 136902151184565) (lf 14161133582) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007691) (lf 720657313769357326) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 8707908134668730171440) (lf 2039929) (lf 2039929))) (node (node (lf 10805747849) (lf 1008919572671741980) (lf 10805747849) (lf 10805747849)) (node (lf 106115288670369) (lf 950357389721616432) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925351) (lf 6936804515414115024916) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907))) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (node (lf 7315480645) (lf 15570985064) (lf 7315480645) (lf 7315480645)) (node (lf 7449960491) (lf 13959954512) (lf 7449960491) (lf 7449960491)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 1597612) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538930286613) (lf 122606687682568) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206549) (lf 720654015100207116) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 12617826364) (lf 16577880243) (lf 16577880243))) (node (node (lf 97317584773263) (lf 9150395787665754980368) (lf 97317584773263) (lf 97317584773263)) (node (lf 1126004373065187498) (lf 122606956314666) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1663131) (lf 7674638246268285353998) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 127555295051826) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269899) (lf 1144050653250650140) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 1098994319501459506) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 91270472269860) (lf 7315693605) (lf 7315693605)) (lf 3277077)) (node (node (lf 130304007577765) (lf 1080987067414872160) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 5460875831733246869512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 1098969579550310436) (lf 139104396091621) (lf 139104396091621)) (lf 3318163))) (node (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 14161084424) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 828753600296976396) (lf 1777863) (lf 1777863)) (node (lf 139104933028083) (lf 101166478721066) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674638256168252850316) (lf 13825064988) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 1004400584444756004) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 130851414065166) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 127555697705016) (lf 2072701) (lf 2072701))) (node (node (lf 303139) (lf 123157382692916) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 14966784056) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 127554490204264) (lf 7986864231) (lf 7986864231)) (lf 3457327)) (node (node (lf 7449485355) (lf 8265042170506912530496) (lf 7449485355) (lf 7449485355)) (node (lf 5436465169) (lf 936836692550746120) (lf 5436465169) (lf 5436465169)) (node (lf 8523735119) (lf 97867541135396) (lf 8523735119) (lf 8523735119)) (lf 3441009)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 106114751766673) (lf 8265069196502723313736) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573265) (lf 11141185544) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 8707908128071660404772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113809185431687) (lf 1080987063388209187) (lf 113809185431687) (lf 113809185431687)) (node (lf 1515577) (lf 1004392886386851854) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 107761535320076) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 9002857881465015205936) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670933) (lf 927847081589604380) (lf 14295670933) (lf 14295670933)) (node (lf 11806208975238779568176) (lf 127558315458664) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1013431976446263456) (lf 1062940781457539092) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089087) (lf 107764890763326) (lf 2089087) (lf 2089087))) (node (node (lf 126455045701766) (lf 123159127523406) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035209) (lf 1044951125986181200) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803301) (lf 1098976176351641650) (lf 136905372803301) (lf 136905372803301)) (lf 3260741))) (node (node (node (lf 13221666949) (lf 1335324) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 9372026976508780085344) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9002857859474782650376) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 11812519984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819341491) (lf 116009618014228) (lf 12819341491) (lf 12819341491)) (node (lf 1827037) (lf 91270203686926) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466033208) (lf 129754184122416) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139157) (lf 1144027563506122780) (lf 14564139157) (lf 14564139157)) (node (lf 869299194305052832) (lf 1044957720908464176) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 7674692292762348781588) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 9003074085033454960744) (lf 3318163) (lf 3318163))) (node (node (lf 1053936882281627786) (lf 139654083887216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7315529741) (lf 15839420524) (lf 7315529741) (lf 7315529741)) (node (lf 15906726059) (lf 15570567272) (lf 15906726059) (lf 15906726059)) (lf 3490127))) (node (node (node (lf 110510650499207) (lf 13087801408) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864341) (lf 950360685572194312) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 78074720927756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528306159701) (lf 13154697284) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 97316510998665) (lf 9298023783451228373008) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004372394033306) (lf 122607895838776) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6510321749) (lf 7231970431693979353102) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 8707709980683172020280) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537050976269) (lf 13423181896) (lf 33537050976269) (lf 33537050976269)) (node (lf 954873085387358340) (lf 950362887816708152) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 846766900637040676) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 103915460010125) (lf 9150485879449511854132) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 6567680476157833232392) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399416036) (lf 93469494558756) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473761))) (node (node (node (lf 11476885643) (lf 16644595832) (lf 11476885643) (lf 11476885643)) (node (lf 101716973625493) (lf 116009617948684) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023635) (lf 11141218316) (lf 2023635) (lf 2023635)) (node (lf 139104664576181) (lf 8781587021274110623786) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422740499) (lf 16643981340) (lf 3422740499) (lf 3422740499)) (node (lf 139101174472885) (lf 1044951123033391140) (lf 139101174472885) (lf 139101174472885)) (node (lf 1040479) (lf 801728704534691860) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675347548) (lf 7674701321951836094524) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 139650057355316) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1062965523153518652) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1360032) (lf 15638257863) (lf 15638257863)) (lf 3309875)) (node (node (lf 7449600043) (lf 8855365002464456196160) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192783) (lf 10738532360) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058063) (lf 9002839860469435924516) (lf 132507192058063) (lf 132507192058063)) (lf 3228021))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 9298113881832055013440) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 90169080578056) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788374758) (lf 9002857874867945439268) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9887580933094851559428) (lf 17046986878) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702859460757) (lf 950362884863918092) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 96766418878476) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 6936777509209513541680) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 131952938975260) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 1099000915631702052) (lf 532543) (lf 532543)) (node (lf 12986944728738600517712) (lf 6493992585651732906004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 8560226102284798001212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 14161510460) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 846773497706807344) (lf 16577781927) (lf 16577781927)) (lf 3277117))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 131954281685164) (lf 8855392031758801862734) (lf 131954281685164) (lf 131954281685164)) (node (lf 132506252353681) (lf 7674638242969750470664) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 130852890460196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113259362508934) (lf 9663905808) (lf 113259362508934) (lf 113259362508934)) (node (lf 8120705081) (lf 1004403881503293454) (lf 8120705081) (lf 8120705081)) (node (lf 1843417) (lf 8707908114877520871436) (lf 1843417) (lf 1843417)) (node (lf 1040503) (lf 7674728336952530599984) (lf 1040503) (lf 1040503))) (node (node (lf 1237139) (lf 1135012667535654940) (lf 1237139) (lf 1237139)) (node (lf 106115691421881) (lf 1826982) (lf 106115691421881) (lf 106115691421881)) (node (lf 942147) (lf 6936768486617095995412) (lf 942147) (lf 942147)) (node (lf 115457101795695841518534718) (lf 8781587035567761784900) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825508361) (lf 123159530176596) (lf 3825508361) (lf 3825508361)) (node (lf 8560262142083443769480) (lf 14161674320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 12349341752) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490121))) (node (node (node (lf 9597689991) (lf 123158389325852) (lf 9597689991) (lf 9597689991)) (node (lf 33538661834789) (lf 950336496316022792) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 114358336749576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 855785095410729016) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10035389090457605734408) (lf 136349106503696) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16845873331) (lf 1044951121959649300) (lf 16845873331) (lf 16845873331)) (node (lf 1827019) (lf 8560027918612425900046) (lf 1827019) (lf 1827019)) (node (lf 136905775554745) (lf 101167015591986) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 972865490509791368) (lf 1080987063388209180) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1630403) (lf 14161412144) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 114359142055956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 130857722298476) (lf 3293453) (lf 3293453))) (node (node (lf 103915460059301) (lf 954862088592457780) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802479628) (lf 16376291444) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9224444023324234301610) (lf 765703207124287524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490133))) (node (node (node (lf 13490069641) (lf 14227767331) (lf 13490069641) (lf 13490069641)) (node (lf 103916265447603) (lf 1044951121154342920) (lf 103916265447603) (lf 103916265447603)) (node (lf 729111) (lf 936836692819181580) (lf 729111) (lf 729111)) (node (lf 66528306045013) (lf 1099005863568244840) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 97317584773257) (lf 8855446040869469945872) (lf 97317584773257) (lf 97317584773257)) (node (lf 68723570810909) (lf 129756533358700) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369941) (lf 9002893891570336563214) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 7674728341350577111096) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 16644407416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5302198343) (lf 1004417078461595704) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 96768164626480) (lf 15906676933) (lf 15906676933)) (lf 3227941)) (node (node (lf 8707709976289488486564) (lf 8855446060660679245876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 738678308946083848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 4362477585) (lf 9371954901322555981888) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192777) (lf 828753600028540936) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 7674728330355460833316) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 79174300680324) (lf 136352529481848) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759956) (lf 1044957718492545036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288981) (lf 8560117989505461846028) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 101166881374256) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 83418980840616371454885892) (lf 954862082686615580) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17114341567) (lf 122607359017008) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 7674584206371291693076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664395965) (lf 9003056046445689634876) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1026919682631049378) (lf 116561655005256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 119311039013061) (lf 950373883738456132) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642313) (lf 1062946279820984368) (lf 66528037642313) (lf 66528037642313)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 9663963152) (lf 10000343173) (lf 10000343173)) (node (lf 1080969475564863632) (lf 8855446078252865290324) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1080987069898670224) (lf 96766150443016) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312604388730732592) (lf 828759099599945776) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 26939175854093) (lf 1080943082922541072) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639541) (lf 1044957718626762766) (lf 8120639541) (lf 8120639541)) (node (lf 761931) (lf 129751768203276) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 8707800048277673082928) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805764233) (lf 1117002666804314140) (lf 10805764233) (lf 10805764233)) (node (lf 106115691323553) (lf 1044957720505810986) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 7674647256766074994708) (lf 1990885) (lf 1990885)) (node (lf 1148555359906676926) (lf 129755526299716) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7046897713) (lf 139652204838996) (lf 7046897713) (lf 7046897713)) (node (lf 15772278987) (lf 1071984268823871592) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 936853186835775550) (lf 1925227) (lf 1925227)) (lf 3440973))) (node (node (node (lf 13355835527) (lf 1409059) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 950340894362599432) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 9003074032256896827400) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085497268139327664) (lf 12349390904) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114908697059469) (lf 1144008873016803344) (lf 114908697059469) (lf 114908697059469)) (node (lf 12013887643) (lf 14161182740) (lf 12013887643) (lf 12013887643)) (node (lf 2056403) (lf 7674611224670521081870) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 103366038880306) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972878685320413320) (lf 1135039055815114780) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 6778691653) (lf 950367285460631602) (lf 6778691653) (lf 6778691653)) (node (lf 7047258149) (lf 129752305074196) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 130303739125901) (lf 1117002670294368328) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 747674513084350472) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 936839992964677668) (lf 139104396091627) (lf 139104396091627)) (lf 3391835))) (node (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (node (lf 103915996995749) (lf 1071972718918615048) (lf 103915996995749) (lf 103915996995749)) (node (lf 974871) (lf 8560027917512914272268) (lf 974871) (lf 974871)) (node (lf 112434676557187077582389300) (lf 16375922804) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6493974569610265067656) (lf 12080021532) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953559221) (lf 116009618145316) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 8707908115977032499214) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 8707800052675719594040) (lf 2089211) (lf 2089211))) (node (node (lf 15101075617) (lf 109963242962996) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 1071979319209607224) (lf 15503843527) (lf 15503843527)) (node (lf 15369543845) (lf 104464746020926) (lf 15369543845) (lf 15369543845)) (lf 3260715)) (node (node (lf 8707709976289488437388) (lf 9150666023434607001652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 801728703729385480) (lf 5436465225) (lf 5436465225)) (node (lf 8523751535) (lf 6936777502612443775012) (lf 8523751535) (lf 8523751535)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 7583834161) (lf 9298276011418640646208) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 1062940780652232712) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946225) (lf 8707800041680603316260) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 1396149973103820822) (lf 950340894765252622) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 8120967257) (lf 7674701295563557027852) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513076) (lf 8560136023695180660784) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117110136283283) (lf 1135006070465789980) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356228145) (lf 122608298541118) (lf 35738356228145) (lf 35738356228145)) (node (lf 8302034753247350751392) (lf 828753600833847316) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1139548160517701820) (lf 130854501072956) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11208507526) (lf 138551887888456) (lf 11208507526) (lf 11208507526)) (node (lf 119310502109321) (lf 14161576004) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803303) (lf 828760198708920370) (lf 136905372803303) (lf 136905372803303)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 1008913528579162128) (lf 11074117765) (lf 11074117765)) (node (lf 16308936883) (lf 9298239993616737894484) (lf 16308936883) (lf 16308936883)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (node (lf 132507192074449) (lf 1044931881714122800) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398543) (lf 11543904272) (lf 44533509398543) (lf 44533509398543)) (node (lf 16711622837) (lf 14966439950) (lf 16711622837) (lf 16711622837)) (node (lf 614427) (lf 9002677718788222386190) (lf 614427) (lf 614427)) (node (lf 66528306077753) (lf 8781695110963702595632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458901) (lf 1080977167783411740) (lf 12416458901) (lf 12416458901)) (node (lf 7121298999747529801888) (lf 950362887279837232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990887) (lf 7674674278363839266836) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 129756331606096) (lf 3252619) (lf 3252619))) (node (node (lf 1342130965958639626) (lf 139653010145376) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5033730061) (lf 15571083368) (lf 5033730061) (lf 5033730061)) (node (lf 16040960235) (lf 1062977066146562152) (lf 16040960235) (lf 16040960235)) (lf 3408207))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 64325524332597) (lf 1004396184519131144) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704470204565) (lf 6493893502061884063756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1071961176059789374) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817679) (lf 7379562399781945344016) (lf 114909770817679) (lf 114909770817679)) (node (lf 1126004373065187482) (lf 116010289201200) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2056347) (lf 8560081961807954444302) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 129754318340146) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 15944730714125) (lf 1144052852273938460) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 1099000916571226162) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 792723705108496420) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 103915728511117) (lf 1117015864433901664) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967755) (lf 720654014831771656) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 11141414948) (lf 132507057823917) (lf 132507057823917)) (lf 3375457))) (node (node (node (lf 13624254603) (lf 16107044931) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 14966390792) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023641) (lf 846767998806491148) (lf 2023641) (lf 2023641)) (node (lf 136905641320661) (lf 103365502009386) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7674638256168252850312) (lf 14227767324) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091061) (lf 950360687451242532) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295956) (lf 134149948997646) (lf 138553499295956) (lf 138553499295956)) (node (lf 68727732084797) (lf 9003074058645175894072) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 352291) (lf 131953475846196) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 950367286131720252) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 129753513459820) (lf 7449927751) (lf 7449927751)) (lf 3162419)) (node (node (lf 4228259855) (lf 9150485886046581620800) (lf 4228259855) (lf 4228259855)) (node (lf 53331750412361) (lf 1044923083607834632) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 6936804524210208047140) (lf 140203907735787) (lf 140203907735787)) (lf 3457393)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 8855365006862502707272) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595473) (lf 6567833598545164107784) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79174434898054) (lf 1080987063388209219) (lf 79174434898054) (lf 79174434898054)) (node (lf 4362543157) (lf 116009617965070) (lf 4362543157) (lf 4362543157)) (node (lf 16711885013) (lf 8560226075896518934540) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040562678857908) (lf 103365904662576) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283269) (lf 954868679756480540) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187619047702584) (lf 129756533407852) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 11141283860) (lf 876645) (lf 876645)) (node (lf 14093884496544902529118) (lf 127556100358206) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 126455045701766) (lf 131955220676686) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443769540) (lf 1044949469739343952) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835899593) (lf 11946688562) (lf 136904835899593) (lf 136904835899593)) (lf 3375433))) (node (node (node (lf 13221798021) (lf 1597468) (lf 13221798021) (lf 13221798021)) (node (lf 33538930286643) (lf 9372081019704308629600) (lf 33538930286643) (lf 33538930286643)) (node (lf 1744981) (lf 103363220307976) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 828760199111573554) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 44533509398537) (lf 113259361976336) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819341483) (lf 950356288330924052) (lf 12819341483) (lf 12819341483)) (node (lf 1810643) (lf 792721504877281294) (lf 1810643) (lf 1810643)) (node (lf 113643491687329514818043960) (lf 130853695766576) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12416458889) (lf 1080980466318344220) (lf 12416458889) (lf 12416458889)) (node (lf 869299194036617376) (lf 1062965522348212272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925315) (lf 8560136008302017871892) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 129757942218856) (lf 3350935) (lf 3350935))) (node (node (lf 97318390292645) (lf 138555109113976) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315431437) (lf 15839518828) (lf 7315431437) (lf 7315431437)) (node (lf 16846282987) (lf 1071986464424575084) (lf 16846282987) (lf 16846282987)) (lf 3375445))) (node (node (node (lf 13490004103) (lf 13423108168) (lf 13490004103) (lf 13490004103)) (node (lf 33538661720085) (lf 950362884595482632) (lf 33538661720085) (lf 33538661720085)) (node (lf 9002984002601856041108) (lf 747678911399362572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 1044949473900167248) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114908697043081) (lf 8265069165716397735952) (lf 114908697043081) (lf 114908697043081)) (node (lf 1548349) (lf 116011094507580) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 8781496933888400261134) (lf 794717) (lf 794717)) (node (lf 8523833459) (lf 9002857885863061717048) (lf 8523833459) (lf 8523833459))) (node (node (lf 10478020865789331144716) (lf 13825835086) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026930679425286276) (lf 950363987328352312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 1044925284241702948) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 130304812884133) (lf 9150512901047276126260) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 78074452492296) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152620) (lf 6567833613938326896676) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490145))) (node (node (node (lf 13624500363) (lf 16912449571) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025317) (lf 950356287794053132) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728663) (lf 8560054939110678544396) (lf 1728663) (lf 1728663)) (node (lf 134706483601589) (lf 127554758180906) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3422773267) (lf 16912449564) (lf 3422773267) (lf 3422773267)) (node (lf 139101174472877) (lf 1044957720103157796) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 828750302298963988) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 104466221613116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400995) (lf 109964048269376) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 1071960072789844028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 1044928582776586282) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 7449436175) (lf 9150512907644345892928) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 747687707224080392) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735759) (lf 101166076067876) (lf 140203907735759) (lf 140203907735759)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p29717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af436086df0dc215342c6878b8a52418c3f4878b0efd41fe83f9068a167082419147758ff21dd2858c1b505b542be21b9060a13f1af440ad09f102942b6800878ea157424435e501189fa404208fc65b0e29045e08f8117003d42a60428160a14f19ec2a34fdb892e3d4c3348fdaa14b0ab4851c2e1063d419e27c84e10dba419a850c10d09d219a47f7509f902e201284ec7610fc2207283bc50320ed426e26184c505ad426621a86630891425e27f84a70a3142567eb8320a127019c7b7506589fe4192848cf6b1009423e030805b003d42361118340a11719a435e5089886a0d34222508790461e02842d01910051f2e41187cb08e1420e35786b10a8d42063c282eca0ff407c191445d8942117283ec4ff0842128c28a507b848e356a3cbc7990f2d41e641487bb8ff21eea83bc6e30e5941d634884f50e2941ce183831ea0e302440428c68a0df0acc0a2506d8cca1af2835c2fd05660d02834c49709c6142a833c7212036142a832c4270a35418e14c829b01fa08ca830c11d08b9417e24c858f0d81141e24a840f0a0d417621d84d8a0b701dc00f4ae9829e2ba282cc41f07d1410e1799042a09b13f4353904ca0af173c3738710a0ab13d422e5053904620848094fb9886e3ee2828cda11b56096c6ae504f80ce169a826c30d0e41412e26b8714a09309846fa478390121e0a823c6ad0d52151a822c4f320871ba438a500f8612403c8094fd79fae20823fec8010ff941062ff83e2a07f1bb43758546a07b10ec37586588eaf10dc3ab503b886e117281cc43708b140de3f087dea06b0fdc730503389e61c52818c20f06413fae2ce8fea9ee715e42ae8f72992b021464a502f9d9e38246a18241026e3b82816c6790d12151a815c211064540a635585030cea1a0437190289fdf10d47f750298e56409e2fb85fb0a8d40962568148a01713f480550239ea6408618f901f8fbe1f843ca501d8952168436b501b8fae40664118820a02f0b947e950158dba404e27e86a706121c82808c721201f2084411878d063d40362f78722a01713847e98ff9102a119440b87d90a15402635383091ff1401e3538ff8a00b13fc7f8500386d20e9a800c81710293ffe40c87c308910e161c287c18f821e8640b87a08f8720243e14ffd810a05a27fdc435091e11247b68f529ff313f436e8fd30e423fde40a881710493fd637786ab1fe7140c187872c9fe312947ef4fef88921f0c404875d02c53fb62bc872a9fd71aac28185970a8e1bb42fb872a9fd310dc3438fe78b7e151a7f2c65b0e013f8e33a86810a8d3f8640b875a9fbf13cc28c4fdd89161b4a7edc6bd1fb31f7c3f0880c9faf208c3c64fd58a061aac3964fd38dba1c022f2c4ff0bc93f46355868b1f9f127c36945898b12161c2464fcd8b86181a7e5cfb30ca600742a3419d82fa16240ce47ff82fa066415d86ad0ffd3f2603a808c9f8f15742d24fc58abe169204ac2230123024400280949f0f16142e18f869f87122c0a5463f8c7e15742bf85a49f8315ac34b4fbf8b6e07b27dec57f1f31144e23a84770a251e1e3f787869f7715e43034fb989e211727dbc07701253ed6001809e9f670604136865304753ec61b583a69f5f0cac11647eb8c261faa7d6c36d003d0d461a1844306a13eae08281209f5301ac05780869f4f18442ee4fa58c2216927d1c49d09193e862af85a69ee718c42d3419d80a606723ffc58909191b6601e8f728da31b4423b86d88eef05540a9801e8e7b14f4303467390221dda087c673021e1cf43ff47eb8b6215cc2e6871b8a521fac40887e48e271c4c261871a86c70d141b14f9f80a612327cec5790b4d3e6e2bc85a483bb05ec01b81dd03193e66026819a9f2f003c0904f9582f600fc2b781928ee31dc439fc5290e7e1fa27c9c347009e0f842c183729f2317747c7c5b90b7613627c6c17b1f1a0644295852d1f0d3e360018005033614d40de477b8b7a06f239cc7390ef51d0e3b587429f170d1401f856f06bd3e261a2803f0ade0d823abc49f08bd1cf639e87568ed720443b54f87833600340de47478faa1d1a3cdc74510021e6a3f3c17b007e15bc0c8476790021d9a013c555004e061239bc7370fce14a27c2c5c303791796278849b0a2d17862f0852d0bc9029e2b38710814b029400680a69e97194c139869a9a7f3d2c7a14d119a7e34441318e029a7f09841328d3e9f07164c4e74f4b9e92184c7a54f8180fe13627bfc6a30d823df61918f7b900e20243c8451389fe144c39584d307c516b62d689950b22264a3d2c7f90f493de627f84a30846145a2d6c5930b2a26e22d5c5ad0a5616aa1cac4ff094a14621c3c395070e12327bbc5c30c113dd616d83a98de61bc42a3419f86d60db40cf43a3875211d41d14f73868a115c2b583628b7f17042df84d89ee312ac0a54f6f895605327b6c7d91ed7205c3e04f698f8620243ae4f6789c605842848f658eb6205c3ec47bd875a0f0a3a0c7410f793d8e0b788f09ec3128c27f84151eba130428a4f5f89fe10541b483e89ebb0da427f841507c91836377872e8c1713c427989ac85ab1ba438c414f8c1a14d43054145829e11e40a242d385aa135c1694f5b8abe168a7acc21b081a02140614f578ba6176c2a34f55857605227a9c4f9091e13742854f5189be102c1e1407780e601dc26c4f4f820a08ea7a6c035011d) (ReplayFast.packedGroup 6 0x202610b90e2900f1a9c85a480189ba3fea3fcc2a7217d1fbe0c08fca8fcb098c6fb458d882e16323f0c50120b11f4e27790168fa313e4834417582fe3e1a013c175004d143e27c850e846705e411941b782ee06da0c2c17503090f4627d83d0889310d42244445886a1112225c4350895143627c850c8e4313f4390472389fa1c8a38fc4fd0e3d1c9e27e872687ab13ec1ea43cf89f60f3a1e9c4fb07a51d3e3f0874e8ec31f843b047a78fc21e9a000c80100011d4e40087528f631fe43d8474d8ff21d32238c80908e11f3e40488068e6b205c39a47ad902e1eb23b9c8230ee51d563f787548a5320443f2852889771f4c25d47cd8fa212ea39ac7cf097511c63e6847080031cd4000450789f2141a284c4f90a1144fe136913d8ca6041e083823a8e4b13f439250b789ea42da7f6c5031fd93f7e2818fde9f3305f47cc4f4b8ada3d2a0cfc17d033d44ee2c28f768c1b140c306419582f606520c9c17b03250d6e1a2835a86c30d141b0465988761962084c43d0211063e0bd818e832305ec0c8418d82f6063228dc4ff0a35146627f85188a2f13fc28b451589fe14520cdc17d033506660be8198832f05f40cb4461886e118222dc43708b5117e21b845e87670d241d9435d868a0d721afc34506bd0f9628083e48a3b13fc28e4373868e0dca0dec17f03790f9e28083e687c714041f143e98a020fa21f5c50107d51cce28187328e57140c395472f8a061cba11dc18104753d3e0c08f4e8e5b140c39647318a061cc289cc6e31fa940f6357903c9f7b05f47de4f8d837e3e3289bc127028d44d620485cb1e6d44ce1b48419074d44c61d683c0a25f12a4896c5a10d9d44ae84286bca253157c34a91278a6e169285bc4370d1a42da7f6c6b11fd94496346867b204d448e2e79082a24315ec2d4511f8a020da42464df784ba09946fb511d85423b8288dc44316893ffe3368ffea23313fc25484210a394436336910ca22f20743d9c7e10f653ffe21a84ef05ce3ffa3d0c7c710390e061b387bd07021e843d651158ac6169a7ffc701021a3ffa889c6ab056e1b4c36b86791fd51f063e0837ea223424435f510f8b223fc2886c4ef05ce3fba285c4f90a15442e15491098d4a1af2883c6a30dba13bc1738665213e1c023efc7df0fc220347f85105861a419a314c6cf0e22162c2e48628a2073dec18e51018d0a1b4a87fcfd70639432e37386e50a8d1e8e40487a28f33432c36847638f321d8a87ec307064543ee279907ca1f31b044018821904613f44108720a1ef13fc7ef50f5854a41ca3bcc8010ef143ce7ec86c0a01b13f480650f18d0a0adc36850ef8416359a830c4a120c143b604183c68f3f1ed43cf4447886a111a875c08502c943a61d683c688b311641a985dea1cf3f843c750e58b6e420a871c5911d71031e04280c6939b16442ca89cc8e931ed43a450a989da42a2870c62f21bf201c40487f4a1bb05b47bc5055893e415286dc2a52055436636b857d09193fbe0868fee8fab1f5436750d78d561b4a86ac34d06fd1f5631882bd0e251cee00087d50e75434e1528322a0c31a4483050d185a605547c2c17f1f09433e2ae854688bb10dc27a845ca19b019c21280f6a19718c438950c9886a042c2245041843236527f8c6a505521b022c6c36920810fee255806701f203dc0388093007200d41d08489028d08be2c684ff09e6256c1fd8ff1094a42ec28a895905560b840b688b7042a4324865822f1a5204dc74750cb87da41f44ae805909da021406381691fc21d2a864c10b021a432a7fec4ed1ff90fee2c684f307f51f1e3f087c68f5316ac6de43fb92ce256c27f84a70a3214540b688b7042a0fec1178091010a321a1fdc3ed20fa106c4ae895f00b20fec04287a9018e1d463cc87508f6b208c3da50bb8dd20bdc34287148fff13f435187fe8ef705fc3bd50b5861a0a6a3ffc5ef0c5a1c943add0190fe11636374858d12c60bdc4ac90b512b60aac16f84ad0ffe3f544b584e309f20c2c85d878f0f2a205c3f0875b0fbe4322865d05512c11ffe2c682bd12c60bdc4ac87ff216943262858f5308ca25848089055021643123ffc95b041212b44ac82ab10aa214418885032192089c6ca8e8f168e38f409887fea1931aac81490c78d9e40f47f550b592b60aac27c82df216a259a862c4b90962058a82ac43720a9430e21a8493021a19a42748448a18302141fa80c287f7165424c805906ce0fec1c150bf86120c7a85ec3070635429627c9069203e429285ad0690fbe1f843ca90728fef1fe43fb4fdd88f23f7283fc6ad0b2e1b3a2c6c58d12b6258c27c885510a2140c37482a520fe3f544b3849720d21a943ef87e1101a1b0435e85910cb62594397872d0e2617dc2ea9082a0ff13e4182820920fe42d44b3507f89f241fa85bc35308b116364b5858d12b642dc4b350bb84120c2c19150b792c613f41528309216b138c85a8965042e0c8c3ca87e10fbe102428650b5895a215442890b5216e256485cc2b70d0a1fa638987e90da542de25682e11dc22e1c09b8d43021a258482ac68320a942d66d38dad056e0b844ac50b38f1a0c8a830c43709ea4182429c46708ca0a6a427ce370366302a3f4c5d50b9e411a2c6c96b12b60c2c2c64781856242ca2c6c6a3056213f4427885312c6125c83487d70fbe208c3f0878110421e544068721214a)) (q (ReplayFast.packedGroup 6 0x43ce24b859121e6142a762c2a11ad537b600a81209a5734ac6f68df304ba34226f6c25b04b234c2695cec51a5609946f650a189264282888c66922214ade2b4818ea56b00d409044b38012002c84141698b0a3e620afc15f096605a2959c57b0d654ac601e801ea55f125c28552ad89ea17543468710a5571cbc39886b1207d4aa626f84090a114a9e038808ea54b01d404752a38c9e0f7432352a18d4a25e294fc03b007e116a94ec5390a7e182294dc52d0c114a660cd87338d62161439951258e2e449438a52978fee18aa94ac49d2455055616982d702aa06f2949c4e10a114a460c0817f05a54a3e25a83cea51b194c945c5650d2d4a267ab8716a50f130c26282d8a50b16240cd4ce387ea338a941c0350072116a8b8c5f506ce0eb48b88726a24b1b8c89191248caf0b6432b82d2832b00dc0ca4ff38dde3fca23cc47909120e92940c3f112e149fe3348dc4a4fb14f434d525da4fa497412682491ab949f667e8d9904be356293dc66d100145ce26e9172a4f3109407c52778d7a2054382515b898a426c16c823b002a06f2408c48f09d2102c042850910221f6425b87ad1ed60f1c8ad8448a4eb00b40475273875a0f4a8c6c493231949c62ec8716a4df13cc8ff526d82a608ea8ffd0770dc61abc38a91ff0e2d42d620283ad06ce42d2935c08523bd146e20e851a945317c451452698946108c1d352678946108c28e52658cc63712888c49322221122931c58f1b7949862ec8712a4bf0d346d9516f89ca0d348b7525d9a02091c67c52318d4a48c292dcf3b1da6093c70d52598ece1d1292bc6650cc6278292ac5d903dd494e29b869aa4a317bc791524f8b1e1ffa926c5d903cd492e01e8362a49312c428552478e4a48d680d850887371394224438b87360e2c24652158afa15ec246504989ba11225abc55f24292d365a68b5720923b3a5abc24b049e38225a6ce29246a3c6257ccaf916ad2086410850895f32be41258b4c832b15a40f0819496af36ac5ab8d9ca48b19a427290aaa4871e847e952418cca44ae36e912b0e4148fe35e923d9fb2142291dc6551e9d48e600281bca46f1ba438b877b05b52e161a691de96af091c6b04b4d84c2356257ccaf91b312c1e20d851a95f3093c6ae4af595ea2e1457c824f16992bd65838b5704c22bd2583c24b048e2c1a3bdc1cf0ef548d61238edaa46706ec2a352318926198c27390aaa45f128c28c522d86f636ca62acc5517ae02e465f522b86d2105c1d3522988261432913c68f0e2548962ca8c4aa447179c323482190421f5a7b6cf6d2185484e2059212a4430ce431a8712a43f198c35e521d895216841cf515b8cb6456a90dc0992181486603c801ea42f1a1436852158aba1c4a909c0851021484636e8ffea41f00cc1b1520d9fb23d4a905c4dd0a1148262ff83e2a20b1a9c88252078b1618b2902c579207d413636e904ca40715e42af8546a40340fc39551ff8aca1a6a8fec56523f716dc2a351f983463a3a8fbceab088634a28fac6030c02151a8f9d03b20721c4408d8fee8f8304343e051f186e612328b7c44522de0f2a8efc4e50f7a45bc22243838f9e1e8c23886c10706048c14e91de811b01dc04651ef89e642ea8f6c5370d2d47ae2b5835aa3d320348f3d0370a1547960948068a3c7042c0a551e1890e0e9a8efc057029947761b483e2a2130a8c88451659fc240048b251db896a0f1a8ecc7cf0f46451a8d1c5cb23460f028ebd0370a19448e2ea9122a3ab11dc2458146a3a700e41ae51d1891605228e7c0390ad60d828e6c3672285472e085916d89ba123c201834d22d945ce8b98448a39316547f851c78dd20bdc38c51c58d561b5a8e1c6e323831aac39551bf869a111a64cc085193146f63539166a37715bc1b151b9891605328dbc7bb0fb946d61f89142a3670d2c1d251b18b6e177a8d7c66d1e91405e24d9016a35b128c210851ca3570d2c32d9038a35315e43044385869a13941c28446a15742ac22446578cae3d3a8d3c3cf20f21c7a8d2c3c7234712d437e51a18696042c22d519f878e1ec43af519d8dd21c428c9c6dd0d46464a8cdc6ef0e59466637484d8a193196c86451978dba1c7a8cac46f0d79464e2f6871ea32313cc28a518f896e0f0a8c6d0c30cd242aa8c5c4b50e3d4626351871e85a30b4426c518780f23e128c2c6a30e41460e2fa872487bf16fc1ef83b2a3030da41f2517fa0fe432c38a517d8d46419a8bdc36707a145e6019835ca2ef129428a517589ba198c7a98f6d088945ce7b587d90a1545c683c83cea2df1ec43e2516d888e3dac3ec85088f8313941a687c1088d45ae3a087faa2d31a8c8b3c6dd0e4145968628700a2c7172c31551618ad60d7a848d09108891a7e279851a8d331a7c2978698a2bf129428e515d8b0a066a8adc5c90e254566371872ea2af17bc3925155894614528a9c56106bd451e8a386b8a2a313c424d8514a29f172c312514d875a0f428a5c03f0ade06528a4cfd90a1d451e235837ea28b1b8c3955125a24a1caa8a1c3ad079d450624386d4a227121c36b50e3807a0d7a85fc5ef061a1c9285ac5ed079d41a62b0835aa0b300043a2501789e214627fdc0331fdf159c1af4fe9805e00cc22d4fcb8216117a7c3c3f30b963d9e1e083cf0f6a1eaa6fbc6771fd1116621b8458904712b4889481789d23fba408c4f91ecd) (ReplayFast.packedGroup 6 0x2e82524c50109fe292453683bd085e2992526caa7153a06a40d38aaf25ae2932555ca99065e2aaa587c501012e029410e92e1161d4b9e264848325cb08dc32c52e1a5c22bc455152e195e24b8455792e38afe0662970c1b116622932578c04d032d29565878a5503462bc255bcab701aa2bb296fc30d0a060c1c4c652dd8092066a598c049032d2c365868b30a5b72dd40d681af14ee2edc96b8b26a5b329dc024819b0afe2eda96bc04925ab15fc0cd4b1d961e2bc40d28b1ca5a7132425e9270956307f40fd8ab0a5a30ad488052cf865a2bb2966c37508514b269648aeca4b3496404352c989fe05ca94cc4cb0992140c94c52a78336004c2a3529986220b5a94bc04922b92cc659881f3156149be05580a4a4431404281814e961b14040fa81f9161a2a8402680710151482e055808ea3ff140c188516f8092007a8adc6111f69382e2e18e0aa1cb123c9054ec38d4e123c8334e0b8b0a183a620c5010a0618440a74c03895a1b5a237c25504b2381a14cc2990352069c62042999c1606cc6014297853211bc14b4c21834a06ac6104df987263e2a69bc653047534be6978d371bf209347615075805a03249534ddf84b2090c6ef4d2fa0ea34bc12c8df0a0eb09041218d0e943f0fc42018a1e9f6b16dc2ee40d387c60fac06984309f0734146b182591b4d351e6a38e1b04b23bc2731c49f09ea1a0c81c4e478bfa0dbc1f143998732158401983609b7f12448b74db98aba15943674d1d892a0fdc2844c8f892a4a4a3f5c4950a1d152e2a587ea98eb08843244c6b8932163c8ec48e587fa17b4452c8a30e3e11942358509236e0f3a451c82910561eec81b83cf08c61422450c4a100c2046c0a3488f892a103c410488d806615841cc835e909716f42b481cb0bbd20ee6df8d910c4236e241cc1c9006e024a41bc1cb256d05561868e46812b1b8c83b86b105e6239404a80190a7e055438b8713106e20e419c821f25a520e6298853f0fde426a41bd0770d5e44e417981550e26239404a85310dc61c5c27a869b09e6004c35886a103364b0415984db0016006419c8837043a023c4468839109631f441d48398032002c04792cb1071223645088a3109316441548e4a906f14fc00c92d282ab239404a834520ee11dc24391390dc61cbc35892cd02aa20dc298853f0bbe0bcc0098019069213cc3048847067a0ce40b5813f1a39055641b870b11ca02541a2801d0026055417990770d5e121c23b86e30e5e44e42ec86310c66488494c839f0566223411d8e410b2a223a423c1c5250d20de472809520ee1b8c1a2853f003a14c417986af08ee1cbc89c883723fe08ec22d92c90c6a177c0e282d2906f41dc23b92c511ca02541a486e30b92002c29f801900260bcc39785e70d62121c89c82b306760ce40b582070c6a023c0cd92cd0c12027c1f283ed106e229441cc84910720aa40428c74906f0064005808f10fa31ac4238837010a16441548c8e9a3b027c1d2843107c934666e88e4b034e3052635c49718d6143a63bc7f70fb931ae94b87dc981713d41b148e582fe0bcc0c082d291c7159c2b5871291a7164449644b3896606940d88bfe896737240d58c0a812b1b8c17992d50a5a44e439790770d5e1ac404a833911a6238c2598c6b0e2a1c4c7ab82b311c931ae37182f30a5a0ce419e90770d62121c23b872f22721594347856b0e2e49bc95f84c1027e0e94114860908620f9447281e703de01d462fcfb5011d239617990770d5e1b8c8ad48e396ae409c96044b38d621abc47187130b6e3d5c25948e38ada09fc34d48d5800e023a469c2f30dc613d483a90e4845317fc215864e812b4b4417990770d621abc23b86e325aa2d5c0538095259e08a47ab821d0e261a3c2b5856d11a631e473183bf1cb5234e17986e30e2e131483b86af22720b5c7a788d311c6164446a88fd010a23940868d1e91c70bcc47d88d5010a238c0868d1d077e346246acc6b18be097c63b48d391aa234c4f78913010a0aa463a833518c523562c8891511aa31f60428c7c845308a496892d520ee0bcc29686af1f06439484d823b002a4b4e0de92869f071b8c39790770d6214b4967816b05e618245ab91390d1e1c4c2b392d91aea27364e68f8313b1303672081ab181908a696a8229259f1b8c83b82f30a5a1abc3978635043e4b5a04ad2cf043e0252967c6e320ee4b54179852d0d62121c39792db0e2e130496781c305e61b8c96952db8a5a176c2b280910e2a033407284c107ca182296cc48708ee10641cf52d78e2e1c4c347915aa59f41dc35884870dc61cbc0488223259e182296ac2f320ee1b8c39790830b6e170c969d2870e2d4b4683b86b103314b3e06680e507c94b363188fc682ab08c417986e302aa434684d871682ab1b8c39785b705e608c48688154896715a42598190a58f15a40c850d1a1a20bcc37192cd0e2e4b1c0e282b306714b3617982312135434611882f32136434291ec7510fc51afe24b923d0d7d4b2e15490f2a1a308c4179907708ee1b8c89c91ff0e2e4b1c0bf90e5068a116c96481c521a14b26179833d026e0ce2963c23105e60b4a962c16f21ed4b0e2b6818ea5832d5c2d252bf82d60cf2872c2f320ee11dc371872f227247fc38b80a721c9434617986e30e5e434416b40a789ea1a340539038a57b093c6a952bb8482358a95cd23d0d81))) (q (q (ReplayFast.packedGroup 6 0x4dde76f825f1bf928de98e8669146d4d262959348a60314e42a186b326014a9e29c83470a7e0d2495353758a56492a855c49321554dce0e285e0a6e3011c04f527980ce49e2568cb0b15a209345ad536fa0321c928ddc03f23751f36319872a88e311c43e6536d91c60d6a9b5cfed25814da613e93678076064a9b2c39d0b554d8e90a8fc6a6ab163c9aa5361832e06640288588a6bf126c7dc916108ad4d761c98fe906bd4d6e37482db0ef61c5a9acc80326af406485f532186da3e8a1e5c17b02fe07921e2c3c5095e0f2a28cc30f264214629aac2130ffd4d4e9a8856709b21bcc2ee51538722454a135c10504d608ea84cc49321314d462b385bb0bb94d3e2b48192a69b16f42ee534b8abe47b42d253498a6a17729a3c21f06814d1637c8f3ea6874cec94553418ad64cfe01c8362a67b076c2f0533b8a5e14f42ee48a3875a0fc42fa88a30e494ce61f8850ea66f027407b533584460cfa999c1b905b14cc62b68192a4831a8c920532f8dc61c5a848c59509ca0d34848532d865e3b92306c30f0c1933de04c8cf6a657087c19c53298ba2151a114c2290c8d4c9e187833aa24717fc371872b22461c5a992c30f06714c8e04b83eaa64311dc8cd531f8ace492a595c36916550ed68008f6b09d6124c3318445076a4bd298ec6630cca278a1dac3b50df949f6296927c88b3127422c531b8fee1e4a98cd001262f0b8c3328700a15b0c7485686fea2d717c4988916b0c554c5610886a30bde0c2c55b5313881a17c4988916b164d4c462f89272a61f42b4190530d8006001404f530b8946105480150e1a1c21b02984d1db0e054c1e3f887f320321eb439091db8962476a982c6652607172c37f5301868e10e424652ff8112022c00f51378942045489b509189264242214c37108514bf611a8108a5f711cc23f81468213049c08451d188ee474202ac12900a9310e6218f1f0356383296cc36d00a9487603392d924394be61d383a125ef15841b14f5589563d52845c4932115237e206840907e6237a97ac43509ca1cd2469c6110b1e234a35dc6bb08ca1b0a83cc72520f249ca848d0910d854bce4408885003d4bc6094805f028d460620c9180a5df1abc11d52ed8946105428b51bf89ca46fa965c6a5259543ae27690ea870b12441c24c218352308285fc6a7217d287e2048a1e88df09742375175891e45d276ec5031db90bf617e8e0486c315ac1b0483980ea20e2975c03103194ba625290d68b1b140c2c644578936115a962c4a725894b9e2799176a16f127485b52e1846e40f296fc5ed251e1c8a96dc507081e1f743fb862ea21b05bc80b472f8d621abc81f90270e5d3e8e21b8fa287bf0fdc1b383ce80f7136403d83dea13f1a8c84f8fd29ecf0eb47b34f87875a13ac7c34f13a21a12e47ff4edd88720d1c25686ab0919381634287129bf74b6c702825704c237ea702cedd1e26096c70252db9dee388c1298f12a5b314e429885a916de1692967c49b09e240e2732c345068e14e429884a3084616941cf4dd3843a0bec1a04c199cca30640d58dd2a5930d142a185310942116c81c811d0d2d4b1e6958d390482344a953c60707d5135e26b871696df10945b7525983262d0e2598b431ba2068c60a521d868a0d1c25583a4a3ff11e47b7516385fe2ec610e834085970b2c26c4bad8dd21c5a5d0c4a108b5225e1f88403112d2dbe1a2834700ce12ac1d04b6d883e0d241a3920896cf17641808712968712cc71b4b3d868a0d1c90e4b2f893e116a596c685095a0adc86b4b2b81360ec41f24b299f6a17742dc872a964f10348b147058bce162c323445789e2116a1b0c45706c11bfe37f84b10e092c362538fde95472c345948b4303fe2a8a58bd2e314992c3e01c8b058ace0d8a100c2011542256a57fc00315e700140544ae98132268a571c18102fe0b6a3bdc0750ef52b5632c854694a7171c2a34a4d949a294a55bc3231fae1c92558c037258d2abe06a80a4955719441194aa780462962550c31323fe2e3418992de94d329a40c24a9d8ac62a660188190951f14d42ef4a858886250a538c559030a03ec3288a698eca19cc1194a4d949a29a40d18afe949b069452648e5875a1b744724a6d804601ac52cd2590309294e5798a5903562cf2524c983069a25fa100c2f514920804134850314a6132c26482d694cb09c416d4201a5b60802529d2cf062129261008b270332065c2bf804914922bfc526c1b114a529260d281a325b108065248b490a0608041888a5725be2c5a100c20104424b22100cbc523fe08b45c68201156d29262808503149229345a4821f066a2ba252bc585033129365248b490a0208741958335014a2a641008ae294932d245938b0f0a02140c10f814f1492293452b8b6f160a29945d881b3166229c2532c57f0336004c2808503029e05f426484c7031207542d285c7205a4b9c9534a57961e2c9c52485010a06087c0a78a5715422ac45554a57964e292410081ff165a0cbc56a4a4d94921404281821f029e060c5268a6514ae29b40d481ff165d295e2808503043e053c532857f0336012452b81a714db07fc5954a5783fe295a532ca6516dd292610f821d037e07140e18a4894cb06a40d38bb125ae29c2524cb0b0a0213fc5248b6d150a0ef42178b669493140427f81a9034e2924024819b0afe2a3c5d683bd085e) (ReplayFast.packedGroup 6 0x7bc0f28079003e04a4026936394aa4d8c5a1548780ce12ac1d083a5084a033c2d2857f00a941be0b5806720dd48f6a2d923d018552167f28a36a9074d3c0f5818ca903125c2c785071fb21ae2a3fc03128fb158c0c9547b887a10dc09052ada55a3ae430c8eb2a55b187430d8f34a1fb083c87e50a789ea4ab48538710a8f30a249b3547787fe510aa3ad0c3021a1f243b1815ea8e701642038c46a15f128485743d58f6a40641ea53e982164fa2a12c6ad0d52151c7f19424a8e317fc8e1546f9d663bc40d08e1aa72340643da85f527221c7aa36c5bd0b720b62a35c3e307ce0dc404f5469801a066aa33c4ad0da5519634e8b2f0d2d518e010815d010d518613f93309a17342c1288dfca8bf1b8c819545d86023812a2dc4df081614321e7c7f10ff61ed481b850d0a1e12bc23183ce87a70eb41fa809907a61d263a490c0a8b313d43718710a8af354c77d82591c51515621b843b0d3940ae183902a87ab0f541e9846b2315514e355839522be130c31d872a956f17d4185820f156d395e1868e56a8a31bbc39554278d96157c8f685a89a73509c85f4d359a6a34e41308d0aa89f0ae4601544d89ea1a0c821544b8612425480a5449884e457a7fcc4651ff1511e14f831aa88b167c2cd903ea8871384286531187e64c42824c48f209150562479414a37f12448df52f189564bc21c1c499070547ce27a91f2a2e30fbc8b851d9893247623e0c4910f810e061f78380a883166c367543f84e650f6329869ca22711d488953bf80f24efa7c2cf8505b950ee36e82e328730a7c80752db8b264b6aa1bc1eb269e0792a1ac0590b26312aa19c7d70a1950c62cd86d6a85f159434e4cd58dba1c0a62ccc5901723352a16c43d087608ea96fc72508d64b7aa15c36f07c950a62d083a2a84f475c41554258b3a1b429c8c3f12721420624b9080a84716043595421803e2cae20c8b2a839300dc0e4541f895611e40a54f7d85623df29b7d36f0fad50762c18608a83714c42a1869aa83313847e9541780be3dc2a0ac4dd088941b6156906ca827087c99254119e161be479b540f8432164466b505d8a8e0ea482e5209883e4822a06c0e301c2193aa05c7170e2a175434d4d2f87ee34baa04c2a3280f1a948c654058cd21e9282dc47f0252416a3ffc20d0ffd500e2fa91cc9edb3db47a95245892604341519244a0bf48542d248a3807a0e823e5c4df114510d621a844720be1f2aa00d1b70a1140f681e9026a37311dc8dc53ff824e044c0a353fd89c64b2a230d03b08c212747c5472f8e5e1cb2808d01127de0c7a9fdc03b02413d6e7f685a31eb61c42924c2f71b590d8601e8360a103200c924880c8fdb19cc84047878f0e1fb29fcc45b22c240ea9fbc3670fd61f5c9fac7b523694fce2ca8dbca3cf479c3ca51e98d4643e436084b123d143e635190f8a5fb044c97e53f181de03e420c80a8a61312ac08d9308a493406481b9248a7df1e3c7f090c4a7db31dc316506589e641929f5c691146d4fa632d8a36a60b057463442af855e201480093048fbf16443ef53e785ce4c129f2c5670aca40e29f1c66522114f869b08d6aa13b427438153df884a0e9a9eec65b08bd4f6e40690372775011e023801ea43f124c90f53d98cc61e928d1c4eb23454f5e21283a0a7ab12648e453d389264f46331910aa1cf0c848738164a79f250c1a68930a49349248c252fd82a64bf29e6c05b25fe03d29e5d3611af94f2633f8658a78f153c0c253af894e4eba9e2c21b06411486119852103094f0e0528cc4a783156c0c253bf809a027a9d2c34d274a47329ded283011d4e2e1e0938b0df94c261aa8fe925064a7c020481f8a2617fc20d84c109860f8c243872a8ebf172c2778085081a05943af87630f62207c98451cd87de47329ddc497276942662739098a773108c2f253b780e203e29dac4e10a1548fe24b923ea32b119c8ca43d987b212327e0c45b1f8240ea9d9c4eb0e0612d41e0531986964c629d8c4250c9d46ce6ca8bfd0346358a82fc36523651b0e2c784990f9e1b0c235905e8e831d043ca53af884e14723d2c4050f4949fe93f8916a33f02148cf90eaa75b0d2c1d153ab8562085419142af855e3df29d2d37f27494ea61a693a48f4b13941a6858f0f494e9e1719304a74b124c2728444a73b04a49904cd9990e30bc0568cd89f934e7492b89ea839307247e450e185524382991c3ab26454e8e2b3835a8f4b12643d253a1a6360c729cfc6a524ed49e61109278a5f30da420c92f8a73b08f492b866914654e6e32d86bc8d1f1a3c33e8546a733106c8a850d5880a43528a3c4a321db105428a47c583ce07942e490ec8f4b11143e28f6b0f4a20148a34f7d8b221aea35ecf7d0d794e5e16c85c58b8a0eca9cac21b06494e4e1fa87bca63b1fcc3174fb98a56182251bc49b1f7127c651b931d13e14e462359142a71f128c1b4841507413eb61a38faca703151c0dd8f74a34b1eb480091a4a2d71034109916aa633042c22b51aba1964e02361c7cf0f461b0c8d5837e960f4c6440245138bfe106c58385130a294e362f88cf49ebb0eac04b8f5ca7170d2c32d92cea71310742f253878d4a0a9c35e45a38aba168a4eac21113a94e163318700a7071b8c93853818e2e1c5433d8f56a6ff1eec3e2537d8d76437c312537b81f20f740775379806e4cc28f6c52b23d9)) (q (ReplayFast.packedGroup 6 0x4cce00f87772665489e2ea9226a7af17e48ee537580b6019c09991f0a6c718dc375535f828204c424652eb83a24baa8a4c4f322914d762f684010dba2c9c3f8935b8f6a40648a1846b0e3d27462e589d0a67f06e400f5337a49e142a978c4090a194b66295857f0d3a1b5295cc2ff265549e65c593611cb142e625690b8a1470a7c851524fa6ae1f5a91bc5d928b945f624b917ca3cf479c19047d38cb61f4a8a4d14925cd41ce1539072a43b0a9c81551ff8422493a8f2c6a7061240428d3c0530335452637186ab0f9a40a43884feb8d565142375cfeb0dd64702866c2b7204942de1ea87d68af71c5436886d30af6432a85ac12900be3dba837c4f31fd317647e3c6e905f21c5a7d6d0370fa13eae7f493f89e1f13c47f4935e9d9f1a24766c55d0da129a635587308a3f147c2918a6894a710e421d84cd099e294a681cd031a0236ac12e8da09a073b3467f82571a053b3612a82631b493a761c8835a9ca7129c28e4e078b56157c89f826d0ca6169490a849d0d3514863b687670ef214826f9c561267d37be0378dd58b6606da698c19d033601442464cbd9af232f40fc8d669a5b003400280689a1334246ea8d2d04c2091c6984d099a1237cc70382511bdd37ce12482631be534266848d0d0496344a696cdd51a5a093c6a04dd584ca097c1268ecc8e6b05b484b446989563eb400f805f0741056e2e583ad09de17b436e84fd06ce42d48d387b708d21eb48008735078e056c3814d3f82de425a61ec14923ca051260dc14526ba1792609cc1304b209347634c139a7609046994af5834638f251dcd05049a367a488c911147634541248df49477097c1238d32922338246a1824d1d9d228613a8f4e886b12a4252843082470ebc1f540cf80ce05ac10e80cf086a0acc178812301de14ec57993f08a770014609412382d60874178833d061e499c4508e9d086a4874159829d024614ec06780670956022c0448e5325f20484579812d183602a421e810301ee43341f6814f15ea0b6c26486e90d3237549a781930ac626cc7e48911187a34fc1738a3a9bab4d8c0f34af583760b3441c83b315ea12f427b8b43242a4b0257ad23709b21a6457a4af38006003c09092f0914310d490e82b30a76033c0b58067043a12ac7878af325e2051c093823b0a5e14dc4508dd506c52bce033816b043a033c29d84350566487478780f9083203bc93c84ab020a3d3c29785370b4a492c1d2836d15e60482787c08b1f56394a74ec4350566048c0b5926712e9394e03384ab25e2051c09392fe9837066c9ba8c1a987b2e0c61e8e9d03623c3c72992150335143e9a48fc6886b08740b580671ede049c29d8129243a4bfc0a280cf27e200146e98120824714ec067816b00ce087490e850f024e04a497f927901de03e404b83ed0832137c09189b9134226ac24794008247125c0b58067043a033c255853b243a143c094812725fe137c07c83ed24f2048c27c85090fae1f643ed8f6b0f9e42dc8a490c3221e25dc7f886a520de162c0858434a293125c88788faa16f125c88789a89c77443c4dd450f8a1e000c10e808b1bab00140b5806727e1306e0ce819b0afe0e92609c079286d143e0b590930566019c25581470a1e14ac0678121001e066c6be450f82d6424c15980670956051c067821d2496064c287836b074a15fc090843d14aa4852551c6a50d7d143e0b590930566064c033821d0956051c06792f90242003c00a850f01524332287c067043a066c287453b819e05ac03384ab0a6614ec004801b06c62a8c15988a10242051a450c0670956122445084789547019c2558f6f23fe1224450d3d70b49033e10e816b00ce033c4508c13028a04745514c13843a05ac45080cf05662a8e42b82f10a8a05fc0bd85330302079c2ec869715f122860678067043a05ec0be853b0a66143e2d28b42819f487406742d5910a216443e82a32291033e0b58067226e10dc10e84ab1142022c04492ff1f5a4bc428782ff216e13d4a4386d905aa17640e780cf009a2a8a067c4f502d604a4978811d00ce44dc21b84ab25b2033c1d38fc70a6e485411d84cb26b52a8e9b08a5715451afe24b92b88a1f5224033816b043a44dc45092ff0d7e12ac978811d011602247d6948f01064ee428783ed01ee0e8402686d9182625d44da86651c7637540d18c1a98274a04609866507e223d417382f11ca5304e1f889a28a1f019c35f812921260a742878425219a01346095149892e138428487db0f9e1b0435d866525411afe20c93368a1f143c47c89b112ea26d4157c2e7055d143e26f91490a1e0eb44b8899f0d4a19942c886bea293125c4dd86a50b224524360450f892e143c3ec87db0f5a1f3c1e385cb27c625daa44c4ab00ce05ac89b88a125fe4bc408e808b01123eb4a47821d02d604a421b80670956522458bcb1726c1522696c80cf013a17944d089b307e2304e6098dcf034638d2450c16b00ce44dc10e84ab24f203bca44948d05662284178943700f23eb4a4781ef0b7a17741a993491f8e0e92a47cf9526fb064c2b183a4855f19941574911929224444a3937d12691f7e3ef850ea6fb19942f885cb269716449be48a180ce12ac1aa88a10236117c9a58478a91b05ac10e948aa8035004988548b85e20d02a44c06702d608740779279095642dc27a930920c20bfc89b84370326) (ReplayFast.packedGroup 6 0x32647f58d2b8bea222264cd51f193133aea8f889710ca179c64cd3f710c12cf624a91cd0f6a4ce2060c87d10ca20d40608099167a179c43283ff110a49cc8db9476967b22149c88feb111122962fa837f89be0eb445240c186fe20d42828865068a0d1c59e842b095216841d2805701321bd41ff92f309be123c41f8509010a1f8c3a880c0967b0ffc59e86f5068a002c00c92f310c20d340478c99107d0dfe432883507fe14141a28347085e34ac67586f510f22174979929d04360dfc872888910c21f742f684a9073e1fdc9034ceb8a0a10bc00980190142219441a83ff0a7e14c42ee809919d621e4a96c5cb110934ae2828865106a0ffc7fa88791a562222a95c20f07a554a6408808505be057a652c3bf1949544e25483a4a7230ffc270850d27221f5a472c4df11c9460e1849182a6df1a9c42e887925e60c242f6936f21c9513e0868d509fef198c0b78dc48f470a9c191437f87fa43943ed87a30fb21eb426e849506ce0eb41a6837f27ed37f67fb8cd49a57219429f85390c2217b4302842f1e71342e6fe8d2b048a093c685529da53a470a99cc7d726714bce1a2800b003a0064009886d1cc64bca2efc16b05720d14005853f0a7214c473191630bbe0bf4a8991d1028a413ca2755278bda3e1aa92c66d2011548e1528217063954862108b3caa3f109459e522da45a36f2a82c68b258d45ce24b9172a59313c496452c7894254126fecd2b258e090c1268dfc8993133c264848caa3b12f425f921489af131426b50d18dd24342a8dc5f1140152fe0e894beaa330bcc17885e0a653175c9945517894a1b3a7c3c367069a3e1aa1fc56d287d2f360578bccaa2b518436752af850a4cc280dd01b255d45fe8bf83451cc511969da846522cd45fe24f917eaa2700740905511834238f2a87c6a52a1b0aa435f5359a6b2443aa85c5ed26b554261088722a6371a9c3e5c30d0f951eee41487bb23994a3e98d862aa3131a0c38a50b392d242cc11788eca1674b144b4440184360c2420090b29eb71b8c7ad43f986ce0fe42f6928f23111f061b387c0a3ff0c2c8ff5507884e1792a79d4f328b53d96042945b1eca057aa82c11d08bd525e3539496aa0740dca2d4ffd8f1e3f847fe52df8d1628da200d0190f6a17b420092dea86f1b74a1b550192ba499c25390f712ba024480b91ad1ca631a42f08dc1077e36cc8dd83910726358c6de81ab17f953fe1f985cb0dba33542f6935b102553f632d90aea73f124c331939ea9f71a9c3924723a12a1c8aa7cc6dd22e31a9c1869170a41f129483e84210b42407427886d1090e483a8d8c41d293d3ee62db8fb92361483e1cf94910ad6483aa7bd151146e4b3c01e9152a9eb16842568c03090e1b441cf83a70d061a0490754f39eca43aaa78c39d086138fe6e5824d1c7d228632988a0a9df35d40d48d54a9db1ab42cb86d6a9d71ab435494e98c9e47f432654e797e253965988d6aa0f7365c83d8da0a56305ac84648a982d622a2849c067212642d40a281272561538e2fb85c6a66b392c0d28e2ea40b05ac99a4a698d5629a4902872ca9c3140c52b9361099e4702a6fc03d06b953760b69448a9b7031c3a7831aa2ff398c34184f511c645faa6cc19914ae161c39854d78332295c3589144a9ab105c8ee5111821a13a4888451b82e2146aa69c31b203e4392892c4f50dc64492a68c42122a10f46107809906ce0f42a67c6870cee409aa66c09907a1144e28985ff2997130c8e04709a8d602921a8c4a1207100a60148350811b1c24387808c955703ec55554c9888636caa63c4870d9d531636786a90475530e29e869ca98300ec141818ca97f0a1496154bd888600a4087c0fb0ca2094408754bb842a434aa5cc7e708bd52de7bd9386a96b083c35e54b3823a28daa57d4af237d52c617f9270a317214c22450b78bea42dc87250c78d56431a257c4970d4612d42578820a257124c33186a32255347659b86f916890f7e68e85f50fae1ed480c918b07bd45ce3319172a95f1efc3da91cca95b1aac8cd54ab82e2405a88bd1170e050b4616782d0a1db13c424d90eca9530034047539389da02149c953918dba4e4208bc1172075529e25384f30a2a1a0c73190550236521c8a986d0a94b05b4802545d9eae5172a51c4ad056e052aa50c6a128cd527e0b68e52870b1b44a33858b07092e1624c86631709527635686a91ead526e34590aea0930434824415385a60b640a98d36a93305bc15982ef264d525e18587ca8b8317041d9474f8e9e1e52a4ac5610d9d524e29585790d3a1b3a812c1272049524625483a6a0bf158c82f54798ada51e2636cc6d1c2e074c6504c6d83b6075463647499b9e06ac72f43d1875a1d241e8548d99da18ec67a54898d461c92399c73303311bae2ae85dc8c8b1bac3225487a02e04dc51b50cd84160812089c127022643321c2d1d12372042c02b8384a08b0bdc8225437854e403a039c073011d42f614f90bc94834fc4520541d92de0d344b9437f8782184c1bf47418e820c72a00d3f112f12906520897aa7e34fc44df866d13554fc633286691359296663280ad17d92906331897293e3155452c49ef93e229044f7866d146916fe24685bf2839416e093905aa1171a8c84553778c721baa9a2d3451e854dae9b08e549a6b1b8c9b547e59a6a1f949bb4095861e0252032c05f00ca)))) (q (q (q (ReplayFast.packedGroup 6 0x2ccc0bd90ab14ca2cec13891eb83ea2b2a59dc75314ca2cec8f1c4d1099e0b6a238c3b708e12cee1418ac1035a293a532c47f08e6478a3a9cb33047a05ec54e91eb23e607548558a65167647ec2218025166601bc0ae820b28c61d143a981109677196c23e84730776481459d47718ee206da914c1f51665481631e86d326c929960bd91f321562a740ea8b3314ca2b2c0fa8abe94cb47ac26884cf14c947ee0fa8b80a3ef1dac6ea51f3877e2ef28f5ca9d03be0efc96b8b1ea3d31adc484519f886e10f49fd4b0580662c128ccc0eb01be07a2855c5792155464e2b083a0a2d703b428a5127887610dc2af86cb0d3543a6336866513a5271e4e58663138d42ae21d84390aba47ea852c635213b16dc3045089806a51ea686c70d1a19011e0168439087a01c40234f379f1651e481c47238bde1c8a689c3bf171d34362b294549a1714ac2968606994b0ef45c940138026006404f4c9d88de0af46854c9189224222394c4870e520f8a646cc8d193a3ca41de8f2e991b323479b83bb195d32361dc8ca4955f0cbc55780d5213a05cc645c81f06211f966468c8b192111be3f28d1308de343412d8d40a13b0354197822c99170ee46454fbf801e005404f4f0f8c0e3f347df4d138fca11bc12982571a2539961ba8fee859b13cc7da42cb859a0b2a72fc20f0422239a71bc35b23d6525271ad1f5238538be33193a893e3008c4f8453b80e214ea6e8c49723d130561098c149b9f155ca5e4dc98dda538a695c49b1e1d33ae3559516955709445554cad875e4f5a014c55700512ac6953808c8b8b00c4a3041e183c22ac203fc07f0b892db65b6808c982b02649894b6f894247ca470c09922d522962799270912f18b463b90e491131ab42bf8c029037102c91e47b189da1ec425b84b5213a43aa3d8c4ed010a0f1c8cf87b10972206c38148658f2a40dc91448619a522284744410f8df2043a42acf3f1c4a06ac628484f849a0944714483ba3ee3b023e5ce5f1c6a06946e747b98f72213c0d781ad18291ee66078e2f0362392a3dbc7b7266a06840d48e368f6f372c6e481af1ba119a629694c28c2b4af468a460587e223822a1c83b0a86185c30d8db68a87363c3098d8c8a63117c27b44fb9b8636d430a8dc087f3269c4da866313650fde4c589830cc6262218bc52f224d0b560b693ae8503129c8c8416589e61cd20a8c4772289030622b8281259d02a63dc882707f1028681c828908b50236432808d10e2054416a81651112030435280a1110a025442e883f054e0c1c27190a5247e216432d8b6710a90286432808d10e2054416a81651112004c00c80c1092e138428487db0f9e4f8c42c80a110ba02a418b40a1a7c621643528345054e4e1c90f865b01410c5e187860d0bce0acc1779205067220d404c948c85ab0ffc1fb883516de21820b2c0c10d4a023443887cb10c9055e1f888a482a32194046887110f20ff406084970b22054444485ed02ae221427092352325055e3518497107e138c28486bf0fae1f6c3ee90190f9e1fdc39286b90c4a18b418b865b0b922174179871282a321e42c884970d4a20fc27185090fb61f3c35f8151054e025442e4151910a125c35a834505aa1ae432d866301434b1c436408d8182055c42e82a709f6221404682f70dd213cc050927110a902860a8888902ae2174060931510f1023627f84fb110a20fc0ab885d10b20b8427980c10d6a0d1400584390032004c334941b08ae405c09b81350e6a3b8461a883501420be40468cdb015a324a0a8c4fb110a13cc0ab885d018221941a280190026129c5868735232220d405083ed02a2115c09b809919b5054644286690c0a1a946758151107e1ba427986b50a8614c4436869b092613a417b938721561c5c402880f0b923f843d6879702ca0574874416599c2059405783248cd333ac0a8883f0dd213cc1a292cf0e2a411443682df21422162302c3450cb64b3c822886d0cd2216227dc0c10d6a1bd4964886d0182198c37a85430d6a14c434a85390026066c73741578c0a055c43680c10d6a1bd49644157887e20fc06086b510ca002c29f8543003214c427d87b710c2055c43c8e65106a023c04292c5110a1774a9686950cc632b23dbd3a50cc61816962888489f7179c3068d2a82af05bc8d640c190ca21f406088971fea222441f86052a42466443092c5110a1b74886886d0bea47343db87ad09da0eb427d834d295e4bd40ab83c28c0b030443e88971fea2224432853f0a7221e430285ed10f214fc29892c52671225e43e80c110ca14fc29c929d112e1814444883f253a21e42f68345001600749b79391110a4bcc73191ef10b20484a27539190ba20d410d86dd05ca0c24391536f90f217b443c853f0a62529499cc5dd2a5a3d1a94ed4dd107e548441a808500160064047929ca0130b94804529d906a2184005801300d201645e9520782e251228dbc17124cd46661f6816f22bd33ae27f8349087213cc8cc489790fa14fc29c86ab0c1251422efc4e70bbd030606088708bbf0b8ca9243d586120b9480a882d0f2e40c21e7c3d52865030643e80c1112e219443c83cf1fea222447285df11090f3e43c886519d622242f883ce99d721e41f888e526dd0f3e4328879253a54b41f88345068e4fdc1e788610c4a12a42c58c9980ce0e9244bc0c110fa2194a8f889719d6) (ReplayFast.packedGroup 6 0x3f621b8b69175609a437c8b511b9e03f2133c17f087610e42de85690a8d06160c1817500022ccc21b85710afe06140d681b116d22ebc134827f04ee2d445d98b7b02f219440ae826703961f9c48284431721099e5bd8bb3099e12fc38c8bab0c2e16c437c85510b9a213438d41858afe060c0ba80011666133c25f818514de299c0d7843314ba0b7c0ae826904fe296c53981790ca2099c0e58a6b0e321be4426854a84cf10dc3f38905088629820c2c001166614ac0188191087210f40bf8049267d060e0ba8001166605fc21c843d1596060c133857f158e06c452780310092007c03c818484cf05d456592dd149e06c45638fbd030b07e454b418382fe10ec21c8437157606940d18ac7149e15fc1cc826f0b7a433a0bacacf02ea05a459241758522060c16f815d02ea2a6c54f81a30b0a4b745254175852214940008b33040e020c11e806b015e3ea43a28767030a07bc0ba8aef13e22c7a0c2c17f21560614021858515de069458d4185847a148c52b8aee8307060c17a8a571629060e1488525030600045998185047a0c54133827b02ea2c8c5888a7115dd0a46148827714ae2c541488a5700022ccc13f8269047a2c8c55e8b1102ba147c8c381cb163e2aac37c87ec8a3f05740108b2316222a7c5558fa90e8e1df2148c0011666060c1488b5d038e0c560ba8b128523060c1488b5f15820004599820705be057418a851f230e256c5528337015e22a228fc17f0b8610ec21c851e8523000459981830521147e0c485470b0a2c4a148c2bf0b8605fc21d843905920a3c589856d0aed06160ba8b148307295c0c280011666170c0bf843b08720a442a3856303050a462bc8182830b0a740008b3302fe081c041818505220a540f780430b0a0684577429185ea0612137cac9077e2b120c2c29d00022ccc2e1817f030a0b0c1488175004e0a7410387b6830b000459985c302fe081c14a81750f6e009e21d84392405008e17a895a8003000401181f1057a2e2a011cacf0046009c0d08b08804f020c01180010302147c0da8207087610e4013818903d616dc85585470b0a060e0d78b1a81fb46ec5c84027800209cc011829d036a10dc23e8473004e2e0c07f8b77088603f436a8b7b0d6e274a07fc4372375009e25f829d099e10dc23e847302ba241438a8bc70da625a43318908804700040118b7304d22c22011c0010a3e01bc11e802304de060c2908027158209b410c8acd0ab206143b4874701fe021a013c023030201bc11e84cf097e2dcc136852721561c644b482190aaa1d143b38027030a15645dd4555a8c6172c5be4527834a2ed2291d3c7030a15645d945218a4200020c1c183000206d4103808303ca14861338b7284df000413781f10a4109be293818304de147c0da8207010607942aa890701ff147c0f9852302ba03fa2aac6331779149e011806f047a15540c291f70ec9148e58a816915511486133852284df0004290826f04ce2c240d08b728a4b008c0108aba8a470af45af4521959e1494291852116f20ef45be4521836a148c000823d086e1484293826904e646ec2ba8b9d174a29945c7457587763292293c06f086e149c1dd83bd16022e4c5d58399034629aa293c437173a2e8c57d89f1077e02e45c7839914c5148611e8083097e06d4103852303d600042678521035e149c136871912d215d45d186f9174915d6010806f017a0ef4a318b010e8a1d9c9e3452796d60ef45b245218b1610dc482847b08fa11cc134827323761b541cf85211212240c35b834d1729148e5d380010a3e148c292c15d170d148e0378021017a021c3a28767030242ac041823d08fa11cc2918525278e2c24134827316e61b5c8f48bc68a4b06048558bb48a4706042db81b5040e10ec21c81e50312151c2c28b24800300045ac452196e2110c5b1451f83ea2f0a000c1b509a2133c118800105be0b6a07fcabd03ea07cc5658169152d010e21d843923f9000607f800100862bbc5898277162911063bc8aaa808703fc037823d0306008c22080fb00862b02000c0ff00de08f4000851f15822bdc01080fb0881147e000806f047a010c01080fb088207cc54d816903ea2c0a220c51f0a4206da021c06f047a2b0c55d827b00462b342ac81850eca11048f5400181fe00045608277158500060378177004203ec000877d0e721dbc0db852500861cea000c0fb004201bc0bb823d0466149c29181b70eda0004021c043032d10ce52e827714bd03fe0378177047a10cc0d08575004203ec3378aab0466149c29181b70eda0004021915d01fd19be0bb877d0e721dbc0db85250e76010c8ae8b248aeb15d421945778b0a151a2bacabd02d211c60f98a9688831dac33981b703e6148c11980fb152e05a455e443383ea2b2c5c0843303422c0a219c06f087610e40bd828517822aac39c876f1baa06dc5dc85af0ad2151c590857f035e2eba07fcb1516460a1457740fd94ca1d4c599856323f647cc0bd90ab0aae0d0c037823d0ac605dc21d84390866077c0ea8b37148a2d042da920504e22cd432881b70eda1de43fe8737046615c42bb857501fa03fc99485a50d6a19bc33886fb0dee1104238520588fe11cc0a551fb8ac605ec1df91fb0afe2c7a8fdca5314ae2c7a8f9c47f08e6064401d814a94cb1d4c53291f3077e29aa8f9c1ad16770efc5b54a658ea6)) (q (ReplayFast.packedGroup 6 0x3e2c05045ed8bda1b7427585cb075a4d6c3d5881327152a8e94f8f3726621182445c17b03020a4c4e2888a93af08ec68449cf8f6e1ee4018934e939700dca3e49c7a1d2271a4e2c18102f634223f5c4030fd51f8661f8e0903563c42385cfe30e25175671f8d168b532cd43db459794ae06743f044c9877a1f921fdc6e91696410a049c09302d6088c179833d1602273c31e84c901f24ac459082b907f617542d485d920d64adc182829d258a29542cb89cb169a2712049c16b04462c044e7863d099203e417992b105720fec2ea85a90a6e176483580928b2f17542ec870b0e0e2dec2cb44c9939e0bcc95882b907f62c042ea85a90afa14dc890822302d641ac03081390266050ca8e84c927f2502a4e2c9c9138a100c26f85951545273e5ae822302d62da46be49cb9396273c4eb84df169a125420182310a121f5c843829696bb2c042ec822302d641ac95b8b5c9717128409c8faa96f7128421b92831f6d2c061798713044605ac83592b105722e2c27a927d16f6193c20f8b010c8e02543074b8b844605ac83582f325620ae45bd864f083e2c043238717265e1b9c3074b8182864dd2580c7130a5614dc580869a96f70bcc38992b1057205ac11183fb20d62d5c2d48b010b2d21964328ec71bea096c76d43fb884a0fec15c94f487f705ac11180cf07f52dc66e282651a0921964328dff049e3bea5b5c5d51cc6411c01e912f1fdd2da65788b3101dd2d966e08c69077e36ca5aec22316ca2da475c81ab1c7a2d746174b69844606940d18c4b16ba39a25b2c2231c3e37ac0d88c071bae2d7606f804922ba1932049c09304752c8e5918e1f180e06c46f54b599ac636f40d28d9496ab1ba416d4b51898213140404b4b898a0b6a5a0d2e31c7a2cee72c81f11c592cd659a8b2325ae54447274b359bfe37ac0d68c0725ae375a592cb231bfe37ac0d68c0696472c8c61a81a1185d2c8e0d391f8964315fc96b8f9901ed2c6e1a3834907c602322cbc5370b2e1a6a58ac475298d2c4e15a9216832348e40c84b118bce263c59e899a9607139464846e58c9615e4327467b89ea1b9433d8714960313d457ec2f317592bee5e781b118f12bde6c08d9503e63312049c0150125006e004801b02410fee21283fa95df12b4a768fe3284a519a56ac00f000604820c6c18d2982299a565d0470da52b1e202834d07892b0624b8508957716dc3188fba8127001c04945559826155468a425995760964692824d1d09096612c82411a452aee6f08ddf1a0d2aae0028dec954b165c7f1425da8ae2a9412d825d1a292a9669d82651bfd2a7e12d8e0c8e63081c05f80b318b116967fa830f0b4a3e6c35887308fbf104c24b87de951f53bc6b5415182a243da12ac5f107a5090e1218255151e340c54dc0071a6d2a1637481db03861c4c26b82db1a6e235600a88d484ab090c7a788a10a5e4d9c54242458bde1d6a121ca9b0486366412a825304ae3564a3c8d9c84870904122823f048636ac6ae94791a012a6e6d08d9720f609241258cff28f2369212acd971b32095467e4a8f9a064cc4547473d8a6e1cf2547ca8f1b42357412c8d00951f2a3c6ad825f19fd2a3e129825519f12a168288a8504c2095c6ad4a859b4a094c6b04a73892e4422538c52f032529be3368dc494d74a1c84d8f7704763d3c20a800f000e01a48ea475b8eb62c9a533c16b00c20512532c129282d298e3778fec94bf098c8844a5d8546441a397c6ef0e5d296e25591328c2f10342e5861694a310248a74a4ba0521ff20b0c443096e0582522c40b21ca04343ec8fe12a5127c60b981448f67465c3ad86248ec302143b087b313a7463c875490386421e343ca8465a03240dc23248a9841e0c2c84a916890cb09041228e28909b121c23b8c988ffb12a4355912c8fdb13bc8b247e7a59e438c51b47798836457a3b7cf69237d1da625682b722011d9e3b38c47198602cc6c547678ece02dc05f8bd68ecf2fb405a8cbe8ea7362c5fa80b918cd1d1618589988e7714ac54747398cea196239bc17f05922b5238dc4f325d91bee24f848c8ce31234025809e8cdf12a41d04617896e12e488b83c68aef1a4c81d457585463b7a2b8d1930b5515566ff82431be9099ea3c82668307060c6084525893e1492293c347011a2db400985ff07d5149628f86870d9d148e1508e4e8a43125c33293db2211147e2b0855f207110e61a28edd02562cba219c00700d10e664329030862b4c3c38142918d561294974855f0dad060e0c18e5084ef160c1b9426f809a4a12133cf950ada51920c2c03b28f9060e0d58dcc82eb15d46898ba281af035c0b9410f8ac23a7207ecac91776110c5c94001964a00040cc857f1662011602281a50346299a022ca5103622bf2000c18525ba01140008b33030a099c23f847301fa09dc0a540fd96fa03fc1df8b76808b00045998185030605d4022817f28d203f45378f9903f2292a07ec439087a00c48b7404584ce06b40d880fd02ba0084139827f16962da40bc80fb1f7a03fc552804516c503f60ae802101fa2dc45d982691f7a03fc5aa8ab3172a05e407d804580d601147d4834320b103f625f84cf05be1c640ae80fd1f7a03fc0878b3b16c5043e0ae843704d2043c5a98b4f0df22a12087c15d004205e407d826f0886155c0878bbc84df2e4c55686f900d601147d4884d20b1) (ReplayFast.packedGroup 6 0x232434e949302da33ac93385a6850f52b435586ef0e5635642568287294a20d445c883105c20a7c3874d5ba95a1aac377872b1ab2179c18286f505ca0a1c14e82110c4e0c72143c6ab0dde1cac25692e90dae1a74531853d0c1246c41434d59862614ac296860914ae08448d88bb3845a38f24f7cb2d056e0a44974867913de086c35594510bce52b41828bb3110222148fa8d2587a6268a5d9c21b0bce2eca4f7c275165a0a1e35594510bce52b418288c905ca08444f742758d5612b415b86d705224ba40b6949f0e6a107426184c50e563fb48278145050e09d47bb82da9a4740fc8e04d17a14622e2689d1cb132d330e3c790bc94730c4c72f822d062605cc6ca4a31a6c2359a113c2271462330c24784e9147244e41828d098a161f8c3cb90a312ed28e62478a38998b0c1c8114cc3965a123c274850b0fc61e5c4dd82e521e928c64d88227844e123c274850b0fba1fdc3f18797095a1aac8cd9451060a179c1088323053a1b5c2c58a30844f330c1088cc5044e0b844ba42278dde47041898a571caa38f417c82268e1f470435585030da61b5c7708b730cea1a047f6870f05823f9a661c6ab0ed2330c680c2e51369330e25682b70dae330c4b14cf98cda0c1c14f85cb215933164f58975136a043433687ed0f1e2972661c2f525c60a947224325821a0a7c33683250fda1e3a634c10d24f52ece17289ee8c534b9c1f691c30bce44e418284f30dc6129435592e90c520a749d04bb1a536169a143c28704f24ba25d2c53d0c112e4e18382e514ba4fbc18a4b5d8b2618b203dc4f700f529ae247850b14bf1f8c3cb8a5d84220c1c1904a3993763c4c4bb4a3585c20b944bd49eb85c20b944f54a31842210243164a27821a34a2510c4090c5527be19086278b961e3c3c990010fee4c0c5ae8626862b08442e5831493c7172c31349e1a10606ec6e449d18dea273e83790b281871d3c06148e5935221ae4d58553054e0c1c433d21d0f1a1e4484387cf0ae91e2618385cb0cca42b22e3d28f063915d6429910e8aa70abc4c1425584260952157c2af11ed0ebe1d785c6855f15d4434886d11ca024c17982af095a0ae4a7690b915de1fa429685cf09ae258410f81bb249a3dd40f58d37006e005404742af855e15d44728093118202544d7886b10ce0c4c4d587d10fb61f3c3ec87ad1fc21f5c80c86a3092e102c04286f5061a4614257872509721b8436f91db1ea217cc90990eb0aa61cfc52f878905d523962ba82af09da26b44728ff5057226bc4e788c128b61f5c80c91bd12c20c14178932a939f3fd44d782b902d6423416f8b9291cb26b42ba82af1356125c5d282b305de258410f9325220a26ba2bac2af09da15d404a88e4939b493c95448e59352330c4d747ff89561cee03392f88a3305ac15985188e5b16443ff4575855e15d4460840b09da1cb44d48d39135d1cb615784ed1fea26a496589aa8aeb0abc27689a9135a172c2048575135e239436e8bb30d4e0c344cd888f0f66263c2c58a5a8aeb3fd44d586a50b225432157c575055e269c0b791ad1ca6106c2138d0111820214187860d0c760cf417880910416321a2d1c02f1f2e01a2157c2af0aeb4b144d34519895a0bf49688cf921e21cec767904f23710abe4d682af1a26269c4d485cb057215d44608085198a0bc428c83408aeb457c15c8ff5083a289c0a78f472a322ec42f045199b82076c63442af8a32344c2ba82b313c226b41598a6b24ce26b41578a351472278c510849914b90abe4d582af12e515d628c8d130e5a348c2ba8a6b135915d64d692670aea08742d585e1139915d634c89d105e2168c51a89e313de0b9c2ba45a3a4ce26ac51893490b4606644e74a318b96499c2c885ab041a3ad24e8c5e1135227444d592670b5628c2535c8c1135626a420685cb0d4a16444d78bb30f6528ce95281e68e5b1464689872d134d28c62c882a91de528be9db80f68e5b0bbc19d83411ca60c1410383ed0e5a23044d689ab0d4a02144d485cb0b2218bc98389ae8e5b394c933841d1a0114666898d1713c21464377830f0e5a183435786b11ca628c453582f11a1228ba518ce5324ce10745178f77250d28be17889692a320bc42d589cd93a2273479f49e1945e28cc51882af13c1348e34c8a2f146628c44f092570b960b9c1518ef72a323b7a68bd499134d344e0b789a69a130dd4a804d07aa0620aa533c2ff268d046608c8a669a0716b47344d01935a26bc4c794f9133528a600194a8944f28a42fa85ef144d33fe20a851c945328a451c415b87e6056a67ec6ab1b722ca267cc2b51ba533162f0809113a232ba661c4091a71206e042881a8f63172c20687b0997f1024a214ca58982134c38a4c998da21aa434e4c918af21b5a633c6191d2d312e74f832f1dfd30be20893549827421c4294c119fb24e1a5fac2f504492f5e434886d1045240e185890297830c1c1528bc129752f3e183829f1787428c5e0c78d0f2a421c81b88530a152ee64d78973287626b25d9c5ef13512ebe8eb879497570b8417289e4974f0fac0464ba5935a26ac29089729747493c3e84b9da9d61b425c9c6dd220a0c3424a91bd131e20942d090011fca1b425c7c2b925612dee2098d3896bb196c2c58cea94b7019c52d4b4d85ee42e2551c4051b6902860508aa2964307bc0f293e526992c0603f82ca8143))) (q (q (ReplayFast.packedGroup 6 0xbd411289b513aa1b74391483794d626da3f6c9b1137a1fb44dd47ef8bde0c2c36e95088fdb0c2476147cd84220c2c8f3422b8bde0c2ca844225891e08448f340118f9a08ac11280110fda207c3a7c2e1118e268414f8307041e026418d874f21811fb63e682e1021a08ac00889b9118e086c042815f1fc2330a115c43f04560044112816d161a1a64a008dc48f9b08ac00889788ee70be4930467d86ce0fbc3da914c8a4f19b43f64399860e0e62115c2250a4e129c8c88b0d02da004411583010cfa1b8c17b88a5137119f6112852700222c34253919102da1b8c27982f70e2e1724822865b07da231c0428dbf132a451c47089a084571b8c27982f70e2e08ac4dc906f0c8206d474f422b8dc613cc17b871706261844463821b1d3e08ac0ed8c948a4f004429385e385ca26fa293c52705ea08942538503170e4daa293c01112cd144e22183c886030b94859420384060c0437182872706176491384c109ae409c4f0945088f30d344ca422589d20894247850b04531f8c3cb8227860e08248694225802226ca101c67d25c106d610788cc831f0bd477f402da28a174c8414011862610fc113818f05aa08a437791c1005a14cc2a2801b002233ac34e92e70c7611e2008c009002e023c0bf817b00221bbc8e085a10a4e18e431b8d5903d24b9c3658303111500b6113818f04521bbc8e085fb0bee144c04686ab2292218c6758c0314ae00b42b290a50f9a178c3f7915f22ee04fc26281b503be2d0a0dac2db106e2d0a016c2270626063c21f82290dde470443186ab180633ac289808d229217ec2f382d5005a081ca29863b044a04fc8bb84bf098a06d4a1f81d1037e0b6a0dac6ab18060a7432d94ad060a13a40da82df06361e3c7f08f6b037a04340af8449089612449d68085117906f645c83d312e106d63558c03053a52b4182843f037a0e8c9a081b503d906f6a5683050dde12b435585031b2e34dc16d81b5836a28d418d878d0ee6080a016c18f0626089c11486ef0d56218c67591c114ae300c289808d229217eca5682d50a06193c21081bd057e0c0c01693310ada000ca2a837326be3622016c1e9168600b4696808e837b063c11388630c9e108411486ef2382295c3558c0319d6144c04691490bf6140c0de93310ada000ca2a837326be28d46b641bd831e089c431864f084233ac11486ef2382295c35585130bf617dc16a84ad0a0634bc84b84bf098a365c69b82db037a07bc0dc808f005a2d0a0dec1bd1a5a2d0a697c6ab0dde470452b8c03187b04fc5a148638a2602349b186ab095a10fc11486ef2382168471b93770a4e218c52b82a51c92082474583b91d1908a6289808d05aa1aac15b8823241e300c008800902f63fac31c8d58831f089c0c7843f1b02151429983130dde470425682290d3a11e431a84d705f20c4c11744d789ae2b8a23cc479144f1764117447982fe08bc17c8b3484531bbc8e086ab0d9e1ff42a285330bf6289a0c7c2270626360437791c10bfe023425686ab031e218c3679029295a295c2f38a35045218ec23c92c303a208840b98d6c88f3081c51a84ad0d9e196c14e8305062611e40b98d7306361e343c787731ed630f44ce88c30132433261ed049250111e651a831304420c0c6b68313060628d409f87e08453089c6c086ab06261bbc8e085ff011a12b40c788630d9e40a451a8a57187a36649bc93310b8a2bfc11487cd03be03cc0b98d2e8453089c1898d810dde47042ff808d095a1aac0c788630d9e40a46cc856d28aa17149b48f950a0652b42fd8a57187a17dc21f82291b1611e46cec173028d36661138d810dde4704256818f10c6295c5a1813f1b1308246b34d2f8412361a114c2270d56360437791c10bfe0234256818f10c61b3c8148a35295a295c2fd85f70a0610fc61e8d2f057e0b04114937926623e542b6800328aa0dcc9af82091b12363c1df8c648453193c377850303d208a404680e301be022c04484f70766416c26c947b028d34be2818b351a5e07bc998856d000651541b9935f1ad934be32785030452038c06f808b09ee2c04a3d92fa987b28d4189830325862d0c09f8dac90c71bbc8e094ad14ae17fc04686cb0c6218e486382bd05921c4c42f896905ca395242fc1e7139607aa0c7cd81087e1bbc8e086ab180618dc80e85ff011a17ec2fb94ad0a06217c5778a35031d217e0c0817b10de006c42b885f1a5e218a0c7cc030c7218c42ce901d28ce0234256831315de009c0c78d8b02e636b416084f720ba0ecc0028aab1879365e007812723e1362e04684f716022cd4160905d07660014044819303d12cd60f3937903d5063e0c78b349b031aac15b8c031fd618e414388231ac305ec59a4d5980d22c92513cfeb0bfe17dc31b94e1050e151c4378863206a217a293c63d0c62532c8bb42878692149a113c227050e3564a568305144e25dc08682e11ab7083c7fe94469ab30adc9748291144e21e443a86790d5651445d9c5e723ea083c1e9899e944f1aac51386ef0e56179c462816d2362499c4bb899f13260434a574a2784ea2312143c287044d27be2e48fc68e1f36e43874287850e086c05586ab06261bbc3958a5717651c3e27986810e210a1e355831313de1bbc395843f1ab2356c1438211144e232438791b11abb14dc5d24a27a94a401445c822d026e289a387c4ad0d56) (ReplayFast.packedGroup 6 0x1c8e61989b1136a25d44f5829f14ba0c1c3c6878f210e400414b84ef172609443914381946a138c1c04c339772288634582b71fba28825dcc011198630cc4d3882d89c625cc5dc8feb295a17fc182882d133530ce0088cc317572eac6194cc3802232fc6618b6d10d2208a662c2e51359330e4d689e1135d32fe4d682e5186726a4183821106421e5481b89ad197e269a431c74d05c2218a542c4ef05ca185a3e9c4ef2011045e24f868b022d12de172945b096e3d943ec834b021640043e9845e947f1e3c25c8fe121d5289e1078a3e8e03516c7b294f3096e1f6408584b9069640049ee8700896f0214a2d94f30fb212dc3d68f5094431a2c08e9505056e528c44686d093a717fc8e04903911a1b52445d02128b5218e3c994468ebf053c04c938c8c2f021430b875e905b20b48514837886e4f947c8482d87e22eba08ac1150211205e18f82090f1a304c8f34727881214343ec868f9fc21eb480093030cb6172c34787028e470b94981468fa76643141a58fca88970d4c22f438188122ebc52e41b58b9628820a4d01f214500460a483810d1e06d43938723015600444df906f137242fc416879708951da6085815e8e4f0b9434787ed002106d61c090b302921a3c05581b507020c04a2580108e470c2c008468f82921a3c463838105ca05240b684a70e451a3e0a488c7070205b4008814909d21a3c83289e1137d1a3e0b684a70d1e1c8e87b89be8d1f26e4a7f91b11341173e262904a8703330c1c0444ba976231a1eac417195a391c3474381829226ca0c7c3d5051900460a48011138105260c7844b0ed205244e8838105c20434a6e83090bbe356c4644381a9ba13a421f88b9010a173c87d92e712de507420d849112e201641c045cf93c225ea0a4c44b031e1da40a4422b8376217a0a4c88b106e13a4661897510e221bc18482a50292043417085cf0cb61b1c36587270922264411588c3042a1c8a115c2a500ce1094115820710c60c6a393c313144e1c9a2e7c313120505264458837095a13a421f831312ea21c44378309021a0b8457785cf1206196c4e98c03091611f424184870e4e12444c8873902e605245799479250a2a3a39cc067084a5242393c6a705c204342748449102e1efc3e484b920321e5c39387391509274e2d08991092211243e4879721e9240e3b9822e91170b941048903111520de41b897a9117222c4ba4799a46e08ba3b4c44b031e1da415b920f29ba1d2c274843f0f320b944648997010a12441a6874b29ba232415b920f132e101c15280590702268c20d8c3322f23b9a3ccc2b7241e53743a584e913c223244cb8309080e0d343b0879520611da60c7876908951dbe2fa899c8ed31d2c3b482e5198626d23b4c30b0e961da44da82a520451da615b8769091e402c833865b29411da63a5875d93c226d2225c18f0022112c3ae89d1136d1d76247875d053a112c3a584e912fa0434170830721ea08243c794d31fc23dac0af83bb088d1d7622586f5139e26dc225874b12fa04348b68a451332232c21294f48e971ba434282b70ed243c417b90bb0b3a1e6438984c50b9e18f45718b1b208d112e3a582b713a6537446584e9138628d44be810d0cda02140af876f0eba26643e1911908421684225813f2759274e4db89c318d225f23a5c9c305ca13a466294dd241e232c4cc8085080e0d3410a8a430e963f843d689d2998b0a946624d2f8d5a1aa49944cc5936e0b946624d2d821a0c1c6ad4a3f8612439c51f832094bf083c18486a7212a460a521c40700b2031a51ec49124211dbe3b7815e93c30b9436e89e08e73081c911422b8b4212a489783a70c9a19d42c194e8831f00440c78a3d045647bc4de883712ed1c8e7fe831a8457063c51e80110e7208ac8f787390bde1c8c374830b09e64b9c189831114863c8c16f814f0e2a1c5c1e6865b0b92297a391d4a50e451ce6a528739119528f66618a3d136133e61858211217e0a7c87f4a3d947a330e1148f52947b004451e89b6992b42fc7eb8a5c950b0c24a234a6b8dea42ca52fc3ed12e202146df841512dd290e10d80ab0dea42cc17c8e9f150a325239cd1ef0e720b844be47398dd2086c8f784f3200a1bd44be810d21660be47e387151d3e350c0ea86751e9e40ba391c8cb106e22e211bc12900b60532112c6e90d5208dc39c418f831e08944dd4401899e1344858422580221c8c112818f13862324353830904360a9486d84010f1a1e4c4d190190e9a1c942f3840d1eb2031c04b80591ebe265a115c10d04550f56864828a831f063c0088723118a0f544de47ed841e512a0c7c7ed031d0c962468589234d063e39180111196063c172832512f9063e008831306220b94183818f12d508ae170822a8e3f431438f488b8616222a51fc78d0972414a293c10d0a4d28f618493570f1a436a192c21b06491f062c987c093c30a9480749d58da63e8436b488b85ca13a43368ff92421218e3c6878f210e3dac8c5422b84220c2c11593ef064120de08687cd85c21f32391c72304491fb636e82e504551c8e008816d06260c441838db0844b004411282e5138626d47a987d7203242fc3f64225844a043439187cd853e4792391c72318d23d4c52f8a428e4728f451f821119f10896274822512fa25d43918976844b13a41124723891e1f32112c7ed06260c4441b83091dfe)) (q (ReplayFast.packedGroup 6 0x232418a897b146a004413d9439147e1fe213dc27b062a270a1e1c07727790c560b1860b04f60f0c18a801084f709ec0b19151084e0fb4a68881f1192268c1e8899684f7058c13d850c815f02bc5ef427b89e242bc349881f011a19fc24d94d1023a4fe400490271f560b94001945109161ac40a5819b04f63952286c16329a24544213801105ca126c28682a707da13c410783070635143600888b9117a199424c9387101e1e5c1838d1682c7058c4dd801102c605b4462831585ca13bc107830720e6021418a44b7a70e203c3cb907288730b8428643c385ca0044a1b88ca82c705b40b184391192086c08e8457069613c4857865b00221a9415384b7132e13b42068085060e40ac35e878f0f26118c3d6874d299a0f0c7ac8f5d134512de15386a50436196c24c83070d7910e60b68011119213c424d8a35054e14321a3c2a7002109d698a801184ea004218dc08509da12dc18d42a58132268213ac3470292418413a82e112f109d615280ab04ea052421c93990e9e25e221cc2a504ea13c424d8149137225e414f850c868f05242f182a50c5205244dc8275029210e440f94d1041e45444d0834707da5332314c1490f6226fa21cc27509e205244df89c1087253f43e946278bea1eec8c142a584ea13c439a82a482c70c1c17281628c1705b4a83427984f209ec51b450d810a10342769395096f1e3c3ca8fe10ec246840af432185aa239218ac4b721cd058e10884ef062a0c8425c878f1fc240040b193e9260512de3c784b909de3f84800876929090ebe2fc81bb075d0f3e1ff85f5079d0f6e1ed848c887325e4a1d89be854b0524463427584ea0a940a48979060e0a7c2718bc286930eb466142a584ea138c0089061094210dc0a48aa1062610e417a82a502e64d841a48d6c854b10e483084a1086e052455082a504424d842f182091c6110e60a489668023052400889aa86930b945e088ea868f26841b38994863f0d1c1a48ba6854b05244dc82a504ea0c7c271829f13d640aa18fc14912f10a960a48275137200440a488e520c2178c83084a102921c9c4df4275829226ca118c6ab16da19dc13a414980220524118831f096e0e0434386770d06196c8a8841b011a0fb4278907d1442537451a843906121f4c152899700b20854a6d44b787021a0c8a8841b011a0fb4278907d1442405c21b94dd094a13fc050838126c219dc34384390a1a1bbc8e084b70c7618dc61e450d93320f444d244b78dde470431b91c4887328e44188274870353dca4386d0863f0c7c18494dd11820c4c4f082150c1626b483e8799131e25cc4318a42863f537446089af103e1bbc8e0899b0bce54aa13ad0271fd508c60a4823109e2526c18f8275294e304a13ac4f110f221d435586ef04ea149439a872b0cee2ecc462431f863e0e04a5384f12936270c51a8c94873305b49c44381863e13c4a4d86f5150a1cd451c431f84ea19dc35584f10dde1cac2f383870e6a14941ca8439063e220446491f50436349218fd15107da13c4a4d94ad060a0e1c51a8735094a13bc347878f278a345a13ad48725d108c60a482310022529446089a9043609d44d7830923de25cc1709439097212c404290e684eb5294460821b10d221b425286ab23861b8c596870f0bce25cc17086290cea47d41e9899a8463052400889a9135a0b941188c95135d08c64d482e50d5609d44b986ef295a0a7c3958305063e179c172823084eb26a427782e504ea185c46042cd8d5612946dc82cc846308443134149846205241c09055021641841c384b705c20a7c1cc91e5110d0e667318683068a127c83f84f520ae0e6482a44b7870e4154085897d10ae0c248bf86a7054a0b7c808439996d61ba48534381846205240088381134e138c4b9829f05c20e644d786a70612222c18f88c10f1a1e5480c90370e4a14342f3896107da08842ec864a873321a443691c328e2292c588438186261e620a4c23100220e0425b881720aa042c0a483990f9a25da1ccc4e307310526271838712fa26f420483070291205e1c39055021625d43e689b6870f398c82a8683093e10dc28186ab2386516486b86cf025a0e1c7b944b78702205c4d389af061212da40bc38122720c144d384b789c626a44b9840902910e068308b2d0702138c4d489af073310241848baf21b50e0683089a684630e040088bb9073228d4118882d09c628d440b8a39146a138c40b84b712f6270c14f8309111512de2718817095a2f5c25b897c902f52b418288168463269c4388d091fd652b41828230873300441c08bb907322eaa51cc8cb119250ec45c4399947228d45e784e307322f5e14f830711150e661cc8976979f28e451a84ad118a1c9c4644bb986260e040b980111772240c4608bcf135a269c6839014979f2f5c4d74bb986260e040b98011197e240e15b84ad0d160474a82814523a2240a5b6c49f0d0e1674367438198662ee41c08b6d1a12138c51a88170616138c5e7897c9a1325d44da943b136d330e1f7917a8e73168439c4b6d998652b41828feb16da28d411884e3102f0a9440b4231893e21bc15290f50f1a421c14b8231299e431a661c2b71fa11c8e2ff8fea870330cc1c08722982725dc4de943b13751c9e271872687030e044bb84e3053e0c1c68490a318261e320a4c1490a192e4e169926d05b127ae3ca903725e1) (q (ReplayFast.packedGroup 6 0x58e113816305e225d44da89b709de1b7418691bd104a40047e987030cca26cc15c8281268e172c4d8428182d6312c10588c2844f058c101c0111309058e10181630022262c4c6896d13121a9c277830d22ce209480085271fa6260c32d838082c7058c101c2f102de36b20b1c011131626344b684ef0cca0c3480341498d4a0a9c36041258cb6198c85788e4802300441148726805b4a342aa401182c6080c0a49061005a08f417b8963005a004418589a709260a044d882090e3a0c4c1888125044e230a140c6a322ae42148874227844238cc52b8af10b2e1dbc7514125824a00420a4c02d00220a9c0b1871d06260c4418586a3029225d415d918d02aa2d845af8280840700b43ae816382c600b400882e5136a0b844ba822712c5058e0b1802d136e0044016829720c2269c2498307055a26c41018962852f00b44ba814906260aec0168011054e1a94281918d134e10dc250822fa6c2393a0b1c20906120a5c0168011136a0c1c153831d0f1a1e4484387cf02c615d44d84163805a08bc461802d00221a941538307063a1e443e7921f134e12843c6908710e221bc9ea88531322058c3608067084a196c2c592e1258e0e9c1a9836b12c61c3c9948c74861300b44db430180ce4f7a14bc011005a0a9c4ba89b5060e41cc3c68791210e1f3c42993e2845f0a5c1808313045e00b40088227854e26dc18382270f1a1e4484387cf0aea080c4d84297852e0b840168974852f0c040168313015605cc9248296860300b4680802d041e0c4c055817300220524153829715420c1c839878d0f22421c3e78853270e0fe421b84a126c235b45fa8d66852f00b418980ab02e600440a482a7057625d456e8adb1a5a3b14140c9a702f312849b04125854e0044016820906461e3480c91690292049498a88e5113a227c180412580220c4c117802d0bb20c8c3c887cf27aa1e3480c91850dbe1b8436d94890bce421c3518ab70be6201c2338125232a0a5c7bf865b0a9a05e411987190efe130439f889929aa226a13ad3611c79030e21b932108521232053c41b050100b600882a7005a09d4053402d894e029c00886a3018613cc184802d21ba05b44c98517083a189c4cf402d8612029c4628347005a0524472887710e6030c37a820f06010c264e880c2814f030c2798735014d06f617c8fc725223d5a053c0c3014e29ac837820f042223120b0c3172565029e0538a6b0185029e18380c30022029c83788c5054e219a053c0c305f200440de8493014e517c32d86a5054e1af2053c0a7037a030c83784e90022124c27986a5054e1af4191865b0f1e471c7f087ad0b92021418483c702c20f12184c40d1379029e06182f9002206f424980a702920c24a2f92a1054e4e6a184c0a712f906f6061802d037a230207bd3cd01ed0c06042830909d2004424986a30d7a3dfc191865d0f1a1e3c80c8fe10f5a404ca4484b9096a152c28990a881870c6c0b6830101860044190949f24ce0fb44cb91ff13750c8616a831b81860c2c18080110d46029c01689ad119221fc4418493041e0a9c19186bd0f1a1974333908720324614a4486e10be61e2a180c9e101850ab68878f7b2a45030e15680c30022232416a8307054e219c4dd4163854e058a156c2e50559058e88193868187030c1808163041e004424982a7060e0c8c3c887930f9e1d3471d881f2436268a0b1c16301850c0618082e513850c064e182ad818600443318493096d058e00884930cc61a9415383072969030e016814911ca030c16a88c0818700b40b18cc5005a0524472881f010a266c1fa802d0292239440f899b0022083c061907282c700b44d740a780220ab40168149014e501c43540a782c613cc37a80a70e6a273c4624163814e0b8401680110292058c27490c321421f0c25c8819262e232416a89ba82c70c8446040a7814e021427682e1144d029e0b182e10022029c0dec4a7005a052447290fb2322263c1f6841b07a2266a0b1c2e10022029c11e802d02921a64055801111ca0c544d7881f014a33dc4cd40a7810a51d2016c02d02c6418427880a705c21cd445c40a7805a00440b182a70f761bd424d84f10a2a1cd41f6821114ba1e443c986c30fee22f48a388bf0be218ac4f790b2805b1eec008816320c20a9c278849b005a4c5421c402d8f76086c05581630dd2418424d84f1014e0c6c16f82e106021c5c33d885710b200b42f391f503790c6e24d84f100220a9c18d4439887225f2061c09901851eee0b190610f7643ec4bb82e109e243744628011054e126c18dc20f0a2a0c1c1f6831a8f77058c3748b6f0cb61f3483083070f751f364e881628f7700444bb899321461264a5b4799a4660b621bfc3f106fd1e5627594fe8ed30c54a0044d78dd2135a08cc2b302311bc637892e48ec30abc48f474f882e32b2393c7d10021052635a81488e1f17ec2fb85ff011a151a347d1c30bee17eca38808d1fc5019694880648cff14dc96c4645971a49e2314c4e7273d182e1a290928bc72c6c322450d890a416a258c6cb1c0d0f261f78b84862b1ad4520416382c6405a13dcc5514b202cc5e64163862a058c30588c90a1a047422b84f1215e196c18a827b00220a9c107830b110621fc1a580110d460c8c3c6878f0f2240643d687cf230a1c9435d84b1096a1b7c042854b0791143618a81630c16) (ReplayFast.packedGroup 6 0x2a48a8901709e20a0c13c80e901da2c921c0c50505be149c05482ef0f8e0b7c293838102da0b5480b88e48703004421f816d24ce0e023e3c50505be149c05482ef05f62332293c2df05f620543e38526913f0d9c7b34527916205944a984eb122a255429391b7295624bc4a08445869a124433692430889149e4a9852712a91f1e46c82f311b2443446c881505f60b7c157889f236e1f1c4ab893327b20b544a847c7a36e0abc3e389fd05aa253a44fc8b5113e22ca46cc2fb114e059417d8815114e2364469498d82da405a46cc4eb11e224040b6926711b1205640a88fc8a4f0b548d885271135205617788148f8f0c4c3b08663092613ac7e9881d0f8e189c222481585f620542788735114d205640a82fb114e527c16a8423133623ea40ac2f711a50bee40a910d131a284437a82fb102a05bc15782ef122a1a645374a139a0a53246e24a1185f6205496289be85f720549628a110d320abc7fb82fa913f0b7c4a6889e94230bbc40a4513810a0fb424991ad08361da428991df13450bee40a8a110a0a0b7c17d80a8942320540b782af258a0bec34c927e85f70bec859498d935e205640a8989102a22a600888fc902b22a440a898c8eb302143ac87ab02be4c649c94815902a22a417c895a902b22a416f8815202e284428280a91ec5205650888a90a0a0b7c0548815124d284645480229417004448048d9802223cc477849911b127f64989405122d22a600889011152269e37a89a693df004447d48a985be22a24f5c01111d9278600888f493af04dc77a49cf942600444a748d391a6262a4d7c50505be0bbc05449ad931a25fc4c089832a4e262a4d5c31105b926a66fe9014934f0be4859499b915a4f6447b498f89fe115c69583891f4525ce278949a91ef260c00888f6919b22ec00888a6915b25fc00888f28aef235c00888ac87a3129c278811d0aee0f423d8c7b1119925864bf898927b2260a092c6b50249253615188ee855b0ab4a8d493997da36340d58d568c17172c00888ef0cca4e9c314881911ee1f3c27886bb21ba00443054925860e171a48fc7ad20024eca25bc5cb096d23ae3fa862e902b02a44858761054620521c0c98b12fe260c36e838091b31b743518b0720d90e061c088aa91a7004447f48158dba422c40a88aa817b02dc05e8bca915f02ec62b48ab89ce4e12454c011115223fa44fc4e70cc6124c84f486b800e00d44eb478b90d61e2a0e5c60511cd06462de81cb0ad2064244ec475090e36e244dca11002225321f7ca1f14460fbc51542cb8a060b2a3dfcfe315951e2e7838c3906f63c0235ec4090d791ca624f86770d9d17b63df8b3685c30f8c394836f24010a162b28ecc83f3395452b8e5505c20a1478b878b1f1a07e474f42e19caa4b8c59887e0850b39dc72a85ed1d3e0a140b482e0850b17b41428e9e8bdb395452b8e771e2e36b40fe81ff0bda3bfa44cc57f25811e663cc8de3184606ac74b48878c6e221a445c0db24e9221e2bc83dc91070dd4218487f915e004446c487780624cc2439c109211d21b619a822c90d721ac781837d186d21ae1bb837918751bee21b86fa90d311dc9b048678b8646a2050c49b0141218e20e8bb08f1f082449146c38d861e3a416c637139620b232cc2690cb120b6a3f80f2902f19dc7e7480f8a6e524a3fcd5150dad1f4e0bd902d26f11f362c0860e88fb11f4267872a8f7f000454347bba3760e448a847a197062ddc2218ac28f331e6460081b11c051e660d281a318751e561ba835e8f1f22bc10789228f172bc4670476f873a18dc38f475d8c7a53c23a6cc7725511c9e2b481d515311c7e2bc91148e3b24fc1088760850b0a1473b471b9176084c4c343dd87ba3dda387c209041a282a381c4f3265d1b0e109821111551b062518cfe8b2f17bc2cb46bd87e6101450e465d917602644c0462791e60d3447b460b91f6234c47e447988f226aa2f6caaf19c1165e4a885f1127915d61a689328a97249433187608a4f1e5449c4513932e0d344d644b789d6335221cc5cb131510a648385cb21650a160fa8f1685070a14141846087f313a484c87c90f861d8c40c816709724e121e8c457093613c460d43c38022021445d438388aa3e3a1c0c7a11c5d0d4e2dd91dc868f041495a43218022263218ec16b06810c6e21b83c28613012454742e58c160e82170c1f319c10ab62f785f513f90a5e1d4879884070fcc2f64163904a4132054c16301520a5c101896312ea0ae417f911c840b0834102429782c602a41018963136e26cc3518975248a0abc37484f5296226c44d98281861a42fc41387cf0f060aa42ba420382c602a4101412b8bea0fd404c907881531bd400884ff216613cc05484a5200a4b144b6885d10b6529c4c1810d0dd20be47e38715170e350c2ed85d3026e04ac82390d91fc502a696286f5216600444b692c5002226344c486a320de261c2f780a91306043486187bf0f9240643b1871e81530044962906f130e0be44c68989094e13cc14b851707da02a44c0871b083a25fc45d830d185d02a64c689870bde129c1e6814f16fe02a44bf93b9050222ea054c6a309fa163c054836707050a5e00892c502da26344c388bb04260c44186822d1d210a061e68099014a053c66f416382c6258c0b189690022256c0b7910d2a0225644b58a3d12c1089e008910d12b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec2a2869505191b0623b86af1f811af6290896889f31f443ec900109f222aa14fc29f055d17f62718b7a8bf317f42fc870a82bf510c1de815e8cff16849d84629861a49421b3d361033210dc1b3461794ae4b8c323460b84163a3a27cd3bb0fb213e48b981590769031e20580c68bc308346b342ad8c220ab2248c49121a90fbe35e83ee814313c405045df8f763e2a1d7c6f3075d0c0625583008b8f008c993451b80464d1a28cc2af11ed144e354872889db1aa440b44e580462292149c2ef05250a3e177828e852b0bbc14a428d85de0a32145c2ef05150c0e177830288cb0bbc686444b85de4baa214c02328bd077617781dc87f7170c39b4243847a090a0c7c2ef031d0fe621e8d96831b0bbc0c643d38d5a43621b3c6ad0cfd0d260498518867f2bec639432185e60fea17ac32112010bbe17a82ef13d6256a199c1990b510cc6409846510390ca64c28327802223e218ac9ef130d0a7e247910482e3214c9da416587fa17c444b415b835e35d20a8c49d0895008e0b2815b1fea0594179816502a20c54a5582af236e0a7c01181712362527c1f689b9064e27cc51287c114590c9e0b282f102b60a7c0b283150046172c8db949f07da46c40b894ab0d320abc2f0860d0bce46bc4ee84e513bd05c614f817113760a7c0b28315236e16ac01194ab0d3216443b48f4282e30c540b2802329561a640b294ab055e05c4932431582ca0bc4193829f02a20b7c18a89d8864f0c9c1788164864f008c0b2910d055e05bc0ad830f064e0cfc14e95012166271c848432782b605947f986af0c1a0c3c0b78d3f098a130c886833123a22aac7a78f84862b1ec48594165934e05440ad86ef053e004418a81652382179c39a91b105f613c44c388d311ee26047c388ac82cb004439a82fb09e2059218ac151002222ec18a88d302a213b416f8616862b0a7c0a88011130d05960b288d2853f05440ad881f00460a7c3148329221a05bc16a82af235a0c540528699118e1da41938479054a537c6734315853e0b5418a82f1116d0c5614f8151221a0abc0ad881f00460b540b791ad1ca60fb42498629062a0ccc086832905be02141fc8512866722e44b8941d24d50c9e4bc810d064d0ca614f815b094a1aaca5683291fd50c9e0528699118e1da41528cb6853f05440ad829f05aa207c0088989130223347f585e704160f4a14fc15b05aa054416f829f11ee534440f80111302233445687590f6a19741a4429f80460b540a882df0852043486187c90ec60f0c0af402385de008c0a84291814a197462e428397b22f541268bdc82cb25844c341518506056c377833302ca05c4a55829109e60bfc0498151200a146c7dc871124fa1824295925285230ccc0b294ab02e20a0c0ad86ef05be0a7c25286ab240e52b48e0915f064e107414892e90dae1a747f68ba4853f52ac15791b71a7e0b5426d829f06ce23ec47f93d911f90d9e498892f125a19b424982a30d4a172c93b429f922a245c48693d912250596199816506660a0c0ad86ef05be0b542ef84a5295a470467e83050bce0d9c305829f12461cd48d882fb09e2247448d8f870ec10a7e2f3829f0e6a527c8d882fb09e20fb436085cb0422171a360c93f126e24b433691cd26fe2c0a305c9130b9653847354367939e1cd48d882fb09e20d9c2c989308bbf0b5447888ff11fa253430588fa8667056c2ef86c106650ca6194832722be18dc36b46c185e23fd44844333934e229c0ad82830bbe1bbc16f86c111de23c447f88fd11f60a7c8e0840d0436172c19946c18bbe0a0c477815b103e1bbc16f88f111fa23d414f91c107ea083c18380990bce1d0493946298dea0bfc85945df8bbe0bc447645df934e233414182df0bbe1b04491890b124e0a8c35284eb0cca172c47092770c52247424c876121da246a360c6c3054e23fc47d878911dd177e141815b103e029435a894d11ea026415d8cda84f3321c13c8ebc89cb0d34272889e86cf250c4a78931127612441b391cd0f3e43522bac3bb190d149e6d98385877e3702199c5e712490a0e17a88ec82b7149c48085270666056c14182df0aea457c80b83ed055e177c36088f305720e1432d8b030f86206425b82f1120d1b0614182f12165177e0ad85750666177c36e877911e645c447a43338a4e056c16f87c70dba15d48af86c107da0ccc25b88132a1623d2199c33311f51f1e0ad85750bbf401447f457582de0a0a199c28302b646b4199920e8a4f141416f80a905de0a0a214c01112d90e0604285cb158d0bee211949e85070a0c28282df01520a0c011c01100450a0e0ad82fb294a240447882fb05be05b416a901724ce0e0447f82830fde244c17b893e87030bd417d816d05aa17842148dc085f7269c48082fb11fe23c416f87ef11f50bee46688f102b60bec20d91510702251422289330aea101c79491bb20d245e470d8f350356311a1c0c38111fd111620d8779094a483c2d0813f20050e0616f87ec85f7240416f8a5f11e90bde2758444850724342ef892a815f02bc5e94279877e3aaa0adc15b135e149a0adc2790a4e004417d88db02ca149c008827905f6236c50c8a17002205b416a91b124ce226c4ff815b13ed09e6293850505be02a417b850505be149c05482ef07021f1c2938011143609e4504816d05aa499c50a93d913f109e628282df0a4e) (ReplayFast.packedGroup 6 0x72112d467293a1c4a08cc065055e026c52281188447200469d82571a85046604d80ab00ca0bcc04a82af09c614140c68811023106360c6897682330ae42568095044a1a1458982fd21760a3414a8fdd2a3a052c54e875d0a7e5172032c2af00ca08f408681190ed2200208cc2231102221408c82af00ca043411e88010cb612b415c94ed0da61b44354859d12d24ca42a3821f05e208aa111c2af18d2019208cc2af09c60194086809b18d220049f88ff502310196032897b055e123c271850b0fb61f3c032829f12fa3fd434c89790ed24a847f99173243e11dc24586b102160a740a592dd1cdd06365bd897c80cb0bbc1598065031a088c992821f12d1088e0c68ff500ca138c4dd92cb137d063604d8065011a0acc4e1830d031a26fc4b48205843e063a0c6c09b056612b4a7686450416066471e832f1af90236271811880cb0acc1778065011a3fd499282af091e138c10f850b0fb61f3c9e88966811b0194157848f09c6142c3ed87cf011a44149e889c082b30564455408d8566026c25694ed011a087c0cc80c5841638f2046c2af091e44144b54065855e123c271818d1fea142c3ed87cf00ca4f444dc4065855e123c271809b031a3fd428587dd0fee1f8c3a887db0f9e1f643d682e5040a084c1118ff50dde0c3c97e82b305de123c0468065018a45cc33191750d4a042c1a582370d71031605580a50426104c4d082a5018a059439981b319910816247820485cb026c157848f09c63fd428587db0f9e1f643d68381091e443c4ca42378b16507a102c4e30a161f6c3e7910f12cd063627182af091e026c28587d90fba1fdc3d6818d042608dc1028b7b05ca088e1b4822285cb02ac052875f134908de04d82af091e138c28587d9031a1eb41c042238826138c04285cb036a206c1e385e7264508164cc8b7b1325044e20b8112831f0aa4305418da20a26f208cc9bb16f6270a04dc2af013604640c688b91eda231a0c6c119055e026c45c8ff5119631a4464818d021a20c441a916d057222f4577874f263622fa0c6c2af0136046445c810d1fea232c4188835091e138c462921111920bcc25682b90d4e0634400865b0e26173c369946d050a411a0c6c48f060a1fb20b3c2b91029046604d82af091e138c08c818d01261a643b4818f040a04341738fff089212e43e48f6b0f861d8c3ec881902ce14241de86fe840b024c0c7820512fa183452b8e6e840b0cdc4bc418d82320abc0c682052812025427189b91382259c067850713290816157818d021a026c08c816b091e138c34c876908921f247b58763100a1f6428483ed031e3ffc25c820505ce059c178821d1a82020c1a0813901f108168848966831f20744df418d855e026c08c897912ee063404a820512f906369508979055e138c3b494810cce033c4ac41198232088c5c784ad05720bc4a768199031a16a208cc09b023205ac25682b9102a08dc0cb852312b104667fa809b055e123c2718119137a25f44e1810d0cda11247b587d92551046615c84ad09c604644bd89bb021a1a9c24785ef061a42fc923882507da0ff42078f6b1346265c223806706d20d2c337411982d6123c27192110dba25dc35385ef061a0b94923409b8232026c157848f09c6063c04a8ff30d42142c3ed87cf118e0d24464418f855e026c08c823d091e138c463882f1066232c351830d0a161f5c3ec908720323dac8c28725069e1b8436f85f30e7e1dfc15490628233063c04d822305de04641599324866f1b7427c41198126088c17782af07be0acc08c816b25fa14cc19b83050b5a270c331848f241a442a2d6c48f09c61a8c8be88850b5a007c2f08a2f00ae0aa4a7345e187da107c92385f5134516b602d90b51a2605121efc9c1053e26fa1a4c2a9243d063e04d818f118a4ff4463418f8136063c17782b302d60d244de830f066e08744b2434985660bbc9fe816b264e27020c7c09b055e123c27182b3031e05ac1548349216a065c72743498b5a16ac77a4205891e4d620c7c6a710a626e204dc2af0136063c2478ff5106a20c44659105169a23220c7c09b05de2e3a089d01d0b422e7204dc2af01363fd424788c5139a232a04dcff5055e123c271809b02264cdc1a489c282270d244dd409b856a05ac256823702263fd404d89bd12d605ac10e81970bc1026e0b582370232123c27186dd0d4e063c43a8879003e0c3441083ed12ca087407b8a2f0136019c4cf83df1325063e35386dd02d608dc08c848f09c617bc18690bf248e223c412882907da0ff47b587750a7e21440c7821d0409063e0c0817b031d081607b809704092146428895d2842257a429c5ef061a1024923481da81225ea40bd47910ee051240ac16b22c5199ea04896e869f0d3c333941485cb0fb442b888f07fa25bc4b8806706d22cac172481182162042409c41709561684a7a922b027e36d229fc5390a7e181c58d47ef861a46123f6c4090fd317bc92347c78b163742283d24f0a0d1c0617384e30e011f0624a910482af1b740ab43ff87fe026485b43cf81320f3a3ddc2210cfd1ec690a8b428f3f196c3f440c584260264062428d830205ec1464789946607ba3acc507081e164c9f6401d803a0d1473181208e830c341058db10656365239bd2bb1b3d1ca61548da68e2306549bc87128de7184c7584695a60a3412299c1810a66)) (q (ReplayFast.packedGroup 6 0xcd414e82b9013e087c374809505e21c5c86884f5250e194c45082af03861a6c6858141003a1a540544141877a23f204fc2f12086211c389404b85720bc404d804b0bb21dcc0a0930d013d0506a308788813f026c374804b29620bc42ec877309ea027c84d832d166a06e40a082af0c2e41bc14e8179003a058413d88c282c31c447a684b324ba05844f4417982f209ec45341798e223d3492e88ee82c31a942074141a4ea21dc92a409f9f663d2c003878880e70dac1b7842c809f1c4ca3081ee80970bc4039853b0136027c15c930d15e24dc4027804b014a14047df8095258a0504196819d0b5605840bc419d89562bcc9ce948f0cf64acc5a14179a6e24c342d5843116861c24a308ca482834b1404a814107aa1cf4685869b0476426c82141619a1649620a0c43709420d142468161168501ce15c8073065a050452b8d7c8283026c039832d05e232f4962889903322cc40cb819d0a5614dc0018193149a050421b81788283000c1578af315aa1a6c1b1843105ca111a039c2b901361ba404a82f1053a4b140a082d317260c5c329873d00e6068a0a0c09b012a1ba417881412442295c39e8d0b28463f347cd8583037a0b5c268935f067906f6a16823b000e049c0c9848d02862d0a0a0c09b012a2ac437482f107fa426c16b84d109960504250834526c20cf433d8131027e1ec40de43ff9f5a20320a0c09b0dd20bc41fe82d7099613449628095067a05049b083d487fb026c962809505e250b418b833d027e04dc1ea834508ba29542588b42877b1a941fe83bc87ab0a740d1c2af03460ffc22d86a51cae0f5222dc6a507aa0ff42f7894687ab252c1ea895087ff124c00e86a5231a27b49ac89e68137026c0b783fe8893066497193610a561ab4a2a86ce888f314c622844317c910ce48b8915225624621ffc09b09fe129c69f84bf2795027e29d809e87bf25442e5895687031954135434f8416083447343178332065c29b8171801e08ea0a8c20b118d026e0a882b301360c5c47c409b853a0bc40a882b305720d3c03284a109c60e040b886a7061a1914196809b0e82232204dc9bf019e026c4cb4171861a46f4413882b0f0640dc0b84381938625f41acc2e703f10d3e47e890111fe23bc24b8380862f0c5c054434985ce02a2143cb31162d095e480910511fd054618782f106920544187919b0d5e1ac417892911fea095c10f8287067a4ca409b82b3068a1b043c4909b000e4bba12bc2b305e20c3c37787332336054423b8257066a35f212bc3450dde006412b4349843a4afa0a8c1511fea068e0d189b2803300641a4434589420d3c1a24349801a001400a82fc84af0d6412b83488347007447e418b927206940d18bf682a30acc18786ef05e2466c350848708ee1ccc0a882af25220a741ef821f050e1cbc19e813f07fe103c2ca84b30316523c4c8440f91f244444ba43ff855e00741fecfdb11dd0f7e18786ef23361ccc7fa869907be3f2473743df8d420abc00e8fdb12260f5626e90f2862f25d417389b482a30acc178830f25223fd40a8821f050e1cbc19e919b0bae05ac09b86c121364bbc00383d50f11054617884a102a20acc18b89b1137614844bb43178b2208346de83351d7105467fa830f062e05442d2826b2136147a1ead46106890f1e10e82f106790ef64a58629128d0e06186924086b34ef45904257a1364a1c69b81b9000e023c3c4856504ad0d3e7ca94792662116c0038d3721350d26250909b0692117c08d8f4f26761e221a4c34906b200e412b4349811e1e242b38256868b12847ca835108be426c08d8a711e9d01ce94384a106a240ec7ca803d0cae01cc0f2428f80262ac2005c49f02f63e54597845f098a1a1c9988007001634dc9c04237850e1cba0c3d2fd023a128417790af258e0a5414784c3068a061c11b8a6505f90cde08e84a10d16088e14a8223051d05462d585a50a56054217ed29126650b961f483ef1e6a06c475941518b4a3f140a8425783ca07bc0dd85dc846f09c47c5845e844709c4a5c409b8b2a100c35f40918812294463b9442803b0244157848f09c6026c28587d91ed61eb43eb901900ca088c00e8095046e430c352897d079e0c34205808512e2461439284af23b6179c7a885c9283a2bf426094d4846f29144bc4091846e026c11182b3040a0244032809512d5024615980650446138c11b86a3055e123c28587db0f9e1f5c80c809116ce176495c821f0cb60c1435c87050e49024604d8237010a02ac0488256853f0aa4772423780ca007404a89c100ca088c17782af091e138c04d850b0fb21eb43eb9019003a21ec43e83cf0d4e0c34205808513421c8425a91db1ea2172423c8afd0e2613041ea422389c60abc247809b003a019404a850b0fae406411b8223137226f490984b90fdd095e1548c92846f138c157848f0136007403280950a161f643ed87cf0f5a088c4dc89bd061a102c04284af1ea2110c885422380ca0254157848f09c6026c285801d0fb61f3c887811996f62702089c2a929ae393a00ec065055e0464179874b095a0ae4089810d0039044e08c806505e60ae43a5809501360abc24784e30a161f647b582230bb21dcc10f84d70cb6505442c897d283a0ffc08989708447046415c84ad29da026c0cc80ab012231f200ec2231002006c00e879e8457003c219401d8016) (ReplayFast.packedGroup 6 0x3daca0a89010c4e0f3c205881311e9006e05c8ff50016012c00d8685051a002c05c82ff00960a3c112401b8172002ca2682af1fea04ac04a82ff00960a3c04f832f028623e44d8801b136e25d40548213019e043411f88608287007420584df120234e447d401b844a224400d89c4813f12b437482ff00960ce4948809f02a61a040dd81c5208e1efc57e90d10dae44f4a8e412b80164b1405c812b118504668659288822712847ca929f26620d42067c30d0426033a05cc0b900164b144d9800b258a050c4db88c30096081400592c5050226c205cc00b0286044c00e84f520c23fa405c84e3003a13d47f48119031a410ca2d865b0fb61f3c53941138286012c45388fd0226081447d411391fa044c48040b9918e23144538ba311950256025800b05fe025405c8151200a21c443782250d0a205c72a8e4f1bae094c4ba41519112066205cc00b012a012c17f833b14ce04ac05c944d003a23ea05cc30502a2513400e82af1202123c26e86a701710546a6b8d7c8257002c17f804b106a20c445382250d06007204ac0950016059c04a804b0016299c0a88281012a002c0aa812b02cf4b144d94155812a012c0058a6702a34b144d8412b8096299c17f8167025626da04ac04b0016299c04a818b1371025604a8151022617f447e41138d46125c18684df01710256025800b14ce02544dc8113137902560058155012a27020aac04b0016299c17f815502cf164469a8dbc82ab4ff4480415182aa059c025800b14ce0bfc46388c3118a0544182833a82cf1414005804b14ce231c0b388a682ab232c005804b0226231a095c04b14ce13cc917812a82a31a7c1f6872c82870254005412b8b221ea2064c30d025502e620987e8815f336405780b301723172062ce4f183a069c6eb408d99321b5a032cbc7172e110c567400b85e201940b7800a80331ab425494308017002c00c8065095a03141978ff5095a023432240c59186082c5a381428017031400c80c9003a28847fa84ad0096002c10f815116ea0d9c727400b818a007451084ad00ca012c0aa84ed29da0664199800b026a046ca3e87b882ab031400e8a211fea012c305815189c60a840c640c99192007451083591171006600c80650096032419781511366023414f415180ca0324197821f003203142718151118e046608c89b882a3007425087d10fb61f3c24b801d086e012c1548ff116ea162c9b081548193012c06489b3031e230a064c0c5003a10dc25080c902a2050e5a4827481930074250843700960aa45ba822e80330324062830f0dde0674948873302863fcc306847709161abc0d189b3061e0064025801d030e047434989b910fa052c8fa841326e20a942178cca83470c3c37787330552012c7274143861e1bbc399804b1c9e0aa4150897881930314025830f0dde067439988c3003a39547f986b10286061c7e288c700960322067d32d1d1d0316062816f00c90316067804b034612b40de821f29da066406288a6837b240445388f911fe23ec2708b7a834723f447c849704ad033e032816f1fea067406788b3129e254c3ef8948833b012ca0940cf9fea23e4270819d11f9023618689b680cb01940468395097e13fc25693ca811b0bc406781a300ca26d402593471fea023446440cf85e206f40328ff500964d1c1a789b71362033c46141bd80ca068c00e89031fea012c9a384ef037a22e40a1911c839f0a846d341bd848606320d1c8ff00ca012c17893471fea240436e88a711f223ec18684e1082640343538821104e119c2478783100e0abc150890311dd050e46482e71171019603284370942050c10f81a3118e082c56c8a308347012c03284a1086e0aa456e93e08287050c0c589c1118e26fc4dc90bf0bde082c3ad41558552055472585911379059e46193fd1189050e02582f1264d032642488c480cb012c06488fd118e26fc032820b1366146c2e389b91382033e12290be81930abc02580cf043e03240b3814281930abc18786ef0b8e1ccc06484e70cc6067403289b10b220aa472591291c99067647d88a711f21644209950e8317012c394416789260aa49ac830d225626ea00cc2f1061e1bbc00c4143937a270c4e088cb0b2208642e5840d09261a9487040f788ea12240a640cf8096522a064c9b5003a23fa061c5d31eae411ca20409b892e0ffc8844093802e002404783ca809f24e40c58be70362357a025c2b90136012c04980cf0b5605ac96282b302ce087404a82f1009e1c445b48d02809f16ac027817d03322cc40cb8af10b0e14ac29b8539149a003c09480f70d361284061404f8b561ba458e8b430272018402d814302664c040ce804f0d3613d45c5404f80c214ac2ed86b30e2e2cd402784bf0982032406f81bd170106762a286530eee042499f8b5482cf026c0ce904309ea0abc1788713065a012c0b382b3019e4e8c0e781a3269e00ec50941cf85e21c4c10e8b69062e073c19041a38096026c0b38093019e16ac37482f10b9e2b8c82184f3097a1c4c652821d012a2d0c09c805b028604cc98081a3064204240dc908e83472d0c16481e501924bfc06f82390f96068c7ab419d833a05ac02541bd87ca0f9c1b78fcc834750ac1f7419d878e012e159804a82f309f42304161966246ca0a0cc1d15ea375a025c09b00960cac04f82f10dd2054c0e2871709e6))) (q (q (ReplayFast.packedGroup 6 0x78e0f1801c85f30be400e41d383a600720ebc1d70039076e0ed801c839b073400e41c7838e00720dfc1bf003907160e2801c8387070c00e41bb837600720e0c1c100390dc62e8801c8443088400e41ef83de00720f4c1e900390dbe2ed801c844f175c00e4189831200720f2c1e500390226044801c8117022c00e41b983720072061c4f10936008c82a86831cc619ec1b382270e2600f43738fef0186116208cc11900390d9e01188e30d1a4b3a1accb2100390d4618387a2869f0ccc36a418d8b86072a009c18d002504660c6811882cf06340b340c3831a030a17ec18d05f90d260c685f885c306341704345831a1f4a1a0c18d25550cf60c68d22852f063414b4231831a08c219dc18d1a5d045e0c68116867306343854337831a2a9219ac18d20790cce0c69046866306341fd432f831a38d2195c18d26510c860c68a68863f0634892431d831a431a187c18d26ed0c0e0c6850c85ff06348a442f3831a4d8a178c18d08d10b960c6944485af063489142d3831a4bfa15ac18d0eed0ace0c691f4854b063441142a1831a432a14fc18d20590a3e0c68fe284b706346fb4257831a420a129c18d207d09160c68f7483eb06347ab41cb831a151a00fc18d003d062e497912b126104ee0c6813910e5034e1ba85a6805b07d4016849f01a500b6122813b00160c0c0ef82ef0059034e0c682450aca07d410e867701a616dc04a854681a7008c00582450aca04ec18181df269217742dd81cb01a605cc7c140d38aaa0bbc01182530dae062c88991d1109a03a406983ef1a8d094e827913d0295072e9a4800b004604ec18181df0aaa0b14122856503ea10dc2289353090a120c0e5814b209e1b5a122c13b00160c0c0ef825c83eb04ec005830303be0bbc12e855503e31594a1e413b80160c0c0ef81d903e204ec59241f183e2095c005830303be0bbc0fa8245050a0232122c2ef0d3248ec43241f580160c0c0ef825703e20bbc36b869910ca07d429b8f4e83eb002c18181df03b207c417782570dae1a6443282bd048a094c0e681f5087634c459d41f583be0bbc36b869903e9094e17784830dae1a6412941f1831a0a3c24f825700160c0c0ef81cd03b20bbc10e86d10a260a1436b8483208e3d3c2db81f104b50a3e005830303be0bbc99d934303e9094e1298b7483eb3d3c43241f183ea0b040f8428d82e60a346d341f59bd63a3c1208e8883e307d477281f11ce907d613a82411db207d4739428d82e61cda12bd33b04ad09d66ee81f51c4d06860d081ad17fd095e0c682ef1e9e1574005830303be073410e93490752095c16e84cb10ca4a2ca1786c502361ddc9ce85a684af0bbc7a7800b0606077c160825684b70bbc2328383285d095e1778865251650bc3648455106e2dd4585824116b5094e585825b179109166f58e8f04b63b02121cb3922362afa11fc74512fd072e280842f03962ea211cc18d29da4ca2117c45509ed072e46f822f07ea237c0e5422f9456102c3024227804640ca017c02f114508962ec801c8447358c6cf824f1b89087e320816a843b002c42d801110790816047816a83db213c30a41e783ce0072064c6a7019107ae295929a839f06340bf921880ab0dc404e8054837b0634389828509e612942bd41a78e9a06d20d1ce711d7e07f4752419d89e6451a0c6c00b107e004442e400b801600720c5c4ad1f86300a0b7c1eb003905ae0f6801c82bf125c60893ba823f1b8c8c4410b884a50a204dca3b1ac5007608f809b11da00444ad82b911da00444ad809b003a51344b48ff502de062c4ac82e7060a05ac8a584e312d646f4412882b1fc2400481b941919aa196c64e810b02bd062e476801112b6026c00e944d12d205bc4ac82e71fea25ac0b5914b061a0cc47728a9f283105be476801112b6026c0c5801c82d7026c476801112b63fd40b588ed0022256c00e811f823e258a0b5c09b11da00444ad818b013623b4008895b02d6256415c81ce82d723b4008895b02d6026c476801112b605bc0c5c2b5066d05be04d8e6312d2127c476816f12b21c0445b416f92d2047c47683491391047e476801112b644344768011031605bc08f925f2a01047e476801102de54041ba80231f1245e483491d329be1a543f0409b92ce23b40ce809b12b250240c6896281370674476801112b600744b389590d7a13d437482f3023e026a0cec9670346062c476819d12c60474250801112b60acc111865b092e0ffc88541a391da00444ad819d087e00744b1419d85de23b4008895b2166259c0c6816f05660cec182819d055244aa0cec8ed0022259c0c6816f12b60bbc15990b30682394c0d1810b028a03ac476801112b641c40ce41a3855248c20ced499119d063e15390fc82df05bc4ad418d8316089c476418b855e256c0088904830f0e241cb848c82cf05fc919415596162edc0d58a7682a74ab475f8f410c463ce20a1c1430c3e186475d41438de63aba095c749188d043636e837e819f36140d88bf08173138436e83310df9002e178800a813f08345ae404b841a4b6a005c00b043a012c18e40958d5a324200dc09911e9004e27a91aa8017002c96280b9001651347fa812b05fe012c00d821f0bb23fa43b9809309b6196c04a8013136e21c435385f901922672009c5d90c96191c2d0842b075e2bbc009831e812b0abc00e8f530fb2) (ReplayFast.packedGroup 6 0xae01593c0809b05f4026418d82fe063202ac05b00a9047e27a811e8303060432981ca839f1b8c7ea868f063a470435587d482c708f4435415985c20d020a6c639105902fe9488296817b160440740b18b2e08e2056c0a507ea33b2053c4c31695028661f8c530df2314204ec00b0142027420d915113050286005809d0142029c2228988814f002c40f82f50016027445d843f0016027420d881f11e20f0c4bf8a49080e0c441868f1b23a6325a050c00b014e234c005809d103e0bd436e88f1014241344128f6b2002056484c40a18dba13f41da816280e301c462380bd0161027620d82410142073c141841b00f20534986809d00461304a35863907fa177c05640a1839e0a0c03c814d261a4dc404e930b014213c41ae80ad88363232050c28300f205349b8930b039e106c053930d103e008c8bb827507fa08dc05080bf28e602b213ac41b22ee0a0c03c814d26e24c2c9df80a7103e06fc13a8237025602fc20380ad802224bc49582b1015902fe008831311620ac405f4275840e08dc2f28aaf05320a1a0e7c28300f2106c0a693bf26e207140c881cf04ea1c220e7c81f15762d0a0a6c41b293d0276141807918be022c20d828300f2317c06585e520ca1de404e883920ea207c11b80110046073c2538127028e4ffc0a683470d320a7457c8433121d02c60588bda85070a0c2448475090e13fc23d83250626207c18883071cb10a1e505831311a60044191878d203245a447e428388360f9413ac4c10483129c28a42378626062e18582f4817f15dc45888b5116612642ca86dd21f102b60c5893280e302b405f404d80e2013400f4209856a0b6a05ec0bd0e62311a05ec731017906362bc818c83bf0f5c2e041d98862002c2908988839b039c06d81e88347003410e82d3003e07a406a8080823734dc4509024805b06e400f401d8e6e369a006c00b005a0bbc10e8227034608dc00681d9062e007417a8209061638ca00ec00b11e2076408d81df05de003418b800b005a087411381a3046e2d0c00e87cb04820b7c054840300ce22b200ec1d905de003418b81cd005a068c319801c84830bbc0d1800d062e002c0e681d9004605cc59d8d6683c712b436741a3857a003208dc00d057a0bbc006831703b207340168631003b2cec0d1400d803a046c0f181df005a0dc4113800d04820a0c14381cd04e90a1e10e84310c6218cc2c283350c1e31c492d92dd0776384c98f929521c50a0e006811b005a077c0f186d9050618cc6388e130776386a141c241001a07340ef827484b323041a688d6848300340ef81d91bd5068612b945080a70c445a0405184b21eda00ec00d03be375a006c01d023604dc0068466803b077c006886508610036177802d0236119400681df03b2069471e8225003a014c143401d9842089410e92dd0a6e47b4256801c801b06840068051086209041278f42848306840068ed480a30684006805080a71b34227869880a311940298051032d014e23b848326c101460288053005a089c11282ef048250bc34b8bb70df5090629b8198827b32141dd8ea8801b00b410e857f065610ec08d81df086200344328479027a4d82006c02d044a15fc31e811b03c60bbc10e84310db209043658699284e04dc96e819b08aa4c2489b800d05e10906120845b1da5068608d81e308620684141833b0db212bc120c4b9048232241dd8ed089733bac1dd8c92895f0bbc365849380160aea19dc4af08610a0e0d0811b03c610c47208c79049e399c36c83bb1cb5096609c8b42834339a4016863d1cc1043649489271242043448e411b80160bbc0ef811b08620aec2aa411b805a068431e84b908ca077c0ec80230016046c0b984ad01d2124a05ac259015a311c058c0b701622f42056c0b50159096614180bf98b202fc45741a183be10c4011800b034205cc04d41a18972119401681df03c60764177821d0016068415d833b0d961b343268a571686295c099813f00ce03d47c98b1d091906860d08b310b510686218825901e62bc40d085d48973077c25ac1ed086109be70f8d4904ca3d0a016c02d04de04fc5988d7c84df09bc01681df03b20bbc0a0831708620bbc0f68ad10e1a11949b086cd09421a62258c53109b109be016813d026e04b40e681d90962119457b8aed04de35f2258c02d026e0be4258846783be119a258d33b04d512be737824f1c8500b621882f90059124e1438b4289172f1430d8bb687b314041ec447996b62c2c1278bc888b70904778411b83be116a020c11b0081088e09b822288cf088c21841ed83da37d42338eda88d32dc46b1446784ca34ca230c8f50022260222dc09b0861116647894091311111e2c684d313a510c617784138016103e4b683ff802223ba176c46327ea1fc2175c2ed00220baa056c73118b202b464142f785de008c16f8a0313b6283450782f713e90c566448c6104a232ca11cc00b0629007611c801c8027004c00e416782ce0072049c09300390ff63c4801c87f71eec00e42fd85fa007214bc29700390cee19d801c87df217c00e43d5966a00721e7cf0f00390f2e8cc801c86570cac00e43c798da00721dec7c500390ebe7e3801c8753139400e4397a7060072169c2d300390e265b3801c87074b4c00e41f583ea00721bfc5d30039077e0ef801c83ab075400e41d983b200720e8c1d10039)) (q (ReplayFast.packedGroup 6 0x241ff4017809a00443558017094a011c71b80ab103e006c0528ce9279e087417f4085809a00443558017094a011c71b80ab103e008c00d80a50c4e3372026c0ab009a00267f580230bf617dc04280090c72024c1524009894a008c6758009238902162fd80230c6218d467580930cf20caa026c04d0dea005c055881f0d561294011850308261bbc7f580a50bf617dc04286310c6a18cc6dc8ceb238a45dc8af94550302131409b813f26be09dc16d8a29032202d2042c0ab103e3fd432e80a5009a1bd43558017094a011c71b8085016607246748c5d077e33ca059c04d0dea02140558413295a008c05981ef00ea0b247a6891081673fac2fd881f0826087400b86ab094a008c2819453061e33ac8e283f91a6e04dc48840859fd617ec10e80170156207c35584a50046140c042816b03ce28a4a29830f0c760dcc8e29177097e4d7a042cfeb0dde087400b8047004601940b7830f0c7633ac8bb943f169501969bc89cb19d50136252821d039e3fd446940178d561ff483e84c3238217ec2fb9119203a16842108023056e04dc09f841307463e542b581811221002613f829f002e00240bf8204808f1aac27885250fce0874118402d80162332010c4cf097e15b41da400181fe1344267802d05de00041388021008e013459c83bf14fe20e416d404d805a0bbc000827d04e2011c02680651072478a032c5c9035e06b40328a89172229841ce817480cb0ee41df8a8b151a0e74523404d96c610045998839077e2a0a023c02d000209c417784d1099e0b6c0c88b1f08f611cc9718b3107490086016800104e20bbc26884cf037e0b6a000c02d004209cc17784d1099e04440008047166606fc41c8b39167e0efc53f4047805a0bbc010827308010006016802104e60bbc26884cf05b6011c0168001004209fc41c8a83009a0644548404d951201341dc8a8a809b0e740d78a8c808f00b4010827f08b500860108839005a0bbc23f804723c609a47b8404780ca0134010883916662d140bd804706e101960e98020809b0084016804d0486002c1778b37099e10dc25f81e10e322cfc37c83d6809b008441c8b33006e01940f98aad087a013458c4065804200b417780850f42019405980e315bd02ce0bd843d08f611cc06b83a080cb00b4177817b086e11ec23988c100ca0e845bc8047016e2aa2032c437118220e4599802d05de05ec21b847b08e6002c0f0818900ca07cc2198aa9008e0e92042c02110722ccc01b802d05de05ec26784bf001607840c480850e3203f422186f9043202cc0238470816710f423d8473074a0e845278433042e02cc54b804d1579085e46e821711d1086621e847b08e6035c1d080e306490216010802d05de05ec26784bf03c220e40c48719010a011c59981f31569035e02e82d2810b002c21b847b08e60e941d0843300ca2304071871d00222b9c37c8a0680cb085410c8a04804300b4177837502f611ec2398065074a0e8404282af004229fc1a790ab0c7a212c9148a928043035c0008abf02ba0082157c085086e0abc239847b00ca0e841d2864307e10d3e21b84bf055e133c38c8a91069e0f5e4a18011140d0216016847308f601941d283a1010a101c1214085840e0212032c02d06ea019439383d7088a090c042c08500022a52222c43709a20bbc3b0872701ae133c010800106322a0c134811183220b6a010c23d14fe2d1455f8b39005200843ce875502210f5e01680650e4e035c17784d1099e064416d826907ae29fc0ae8abe87af000454181af151a4b5c53e40d785de17b2042c2430002035a032c02d05de133c21b84bf0e32002c032801108960f5c1a78a0701ae133c25f82ef0e3210dc0088a070002090c042817501d623721ebca9116fa05745644065805a0bbc26784bf0e3210dc0328943177a0d3e1a783bf172a1be45bb434f950e1be454a40d794f2110c544402d82f60d3c222803108f611cca3f839f005a071c011800b09a2133421e805f003e020406b83d685fb171436b402d888a00c49a7834f05fa1114018817b087a05bc02f802c88972b3454a815d17050f5e00683d6888b002c8cf847f1ee211142258191089d1196106878e889f1344267843b087a08ec16d444b88e611ec1d2844505fa0d3c0b7843b0ac6059c2cd82ba888b11cc23d83a5233e0d3c218800d08b6449ca16844508960efc227445b88fe3dc2227ca79152a0944540444b95922eec1288b52888b2e545628251169d10ce31b859914a50bf61a7847b08e60bf41d283a1080f190c00583f183aa0f5c076822c85fb00c422584cf069e13440df817b099a10f402f801f01020fc455782fc87e30d3c39383d794f62b9c1df8ae4869f42240e9803708f611cc1a7937c876b1c5ca2a434f88f611cca3f839f01be07740e48b3302f6011c0ca9379069e07749bc837108260ed41318470876b07cc554434f899e12fc38c8437157e2cdc59f8d1d04860d3a1b8c1f315650d3e5a2826313c90d366ff8e290d6e387a1a3c11d17410a5614a846f08250d066698cd10c32333a19dcae911910c965728ab908862baa191c02309e62eb210fc21f03c90c4e1ff890a85e3190c31e81ee85c30fc4898429983562c220acc9d309a617fc20f92090bc622740ac4297a386435c04a8601051d0a1e26f92f0850708741a74163806e058a13ad48303c9) (q (ReplayFast.packedGroup 6 0x14f435485a70da604dc096911f0c1213ec576838a831b10c401d82ef062e347c6eb82651cdd05d6011898509c60bbc18b823f167607f43ac405380a608840ba803b031505d61778317095a3d3c35481750da5062e218802302e611a2029c2c3057a2d02021c02302e62d9201dc2f900760bbca1682c7058a07447ca800d095a008c02180530da2078ca6286470c9e120c1c0801503be12c2029c2bd038e07445a0404380760af40e881c704722d0401d800d03ba0bbc7ca81d104f212b436881e3298a014c356800f0336010c09f83850315010e006804515f500ee0e882ef1f2a0774006803b0086061436881e3026e04e43568239208200b40778f9904f2014c022818b995e188465440539e5e18847954045877e39aa021c1c705de3e540ee800d0862010c18a8053008a37bc1df876d1a8a11047684045808a10c2029c00d1e920efc799403b838e0744256821d063a014c0068b1505de078c368821d095a0c747ca81dd086200ec18a818b027e149a0c5c2f903a212b4177821d063a1b440f18b1500763e5422f800d0c8e179c14e864f03ba008ca89818b005a10ac95180ae8317107c0c582f708c22cf4456418b80460b7c0c583272046146201dc1d1001a191c17781dd26d200ec09b81390a5a523c0e4818d005907263278023015610ac951827a831b4dec3e64175826e35f20b1c50107b5057e3f283bb09923ba2013cd190352009a08fc01108620b7c67c89008223044430f86191c41044670b86131c3103f6110864e81af0e048ea407d80ee01f40f4405588120ca2017cb2b06d2106410e802f00aa007a061c023002223f4194815f11a502de00f807d80fa3e0205ac25d086102ce0bd817f03cd024e9cb84d8810b248c1f9891c80cb16dc12b404d9c5606ac60440478356305a022ced704a2353a021ce731a420944741402783662ffa000cff5000100266ae869c800300040328009045900060328047043a00242528023008601cc00084c3098a13c47ea91c1004e19e434482b3008a07bc0f3807505923d3415b828a808b1aaca1f827f0dae219c16d40278002130c8e084f1097e010c0398ff500ca011c00486ab094a008c28180bd004e46ec04a937907aa3ddc026938f01260214361831311e222cc1718044810b02144694095a8fe0bf2049c0710a2209ea042c01110fe234412c85cb05ce3c12026c3e100f219c2022c0451901009e02180730002130c8e084f1094a02f403280470012008c0f781e700ea4d0493a8a291eee4e3c0cd8b430abe3e72000c043094a008c28a8001004e07bc0f380751fd6077c05a40279fd6129435580270dae000428a8395009a04c41ec404d894a1aac01386d7008e09fc0218023001201940398001009a05bc2b685031aba1a74377831a809b01fc05a40459d320efc7494027804e011c2b6821d0d96129428a804300e60024355802304ce0fbc29b833d13aa219c4438f60804f011c365821d0ada19e401184a500861454144802714c6072a013c5350dda0cf43b7818d02de00dc181814a8003011c10e8009004611f40228027009a000438f40458086011c35584a500461b5c022802184fe0082022cb47094a1aac36b8045027e0e52039c0230e05010e0428043094a0024049851500ca10b467e86e30046087402386750d5636e408c8fed00e6030c9a083a5072a470c09f8094810b12943558db9008e08740048cfd0cea0cba021c4a5012600240218023010a02cc0f240b5859652b2059c50319fa2c0489c40858dde024c04284a50d561b5c00491c11fda4272049c00909860b348e04085894a00240118085023e33f2042c4a50a2a011c032821d001233f42e286cb238619d40fa91bb085a160c1d24043894a1aac6dc8065043a002425f843b08fa14541598043000210b2021c47d094a011c10e8043012a161485584bf187a0e52032c98d2362129400494a519fa0194023821d0d56008c39a84c528a235740f5869d056e1b5c04a818d03ce50fc1224065894a00240328cfd200a03b4973406580461c0c02380090d561294011806522a2457c28a80e701aa038426084c3098a470404291811aba07ac34e80930dae06340b5943f05b5024e01186cb04fe49a40b5836b02cd0216032915f01c21aac8a884a51c6e3232032c0090d56129401180e501da108c20e8395098647046ae81eb00ca1b5c04a818d222a05aa032c41d01da0e5426191c1202e011c0048d5d03d60adc34e4047801212946758047010a130c8e08fed00ca1474933886280cb021426191c100ca3f546758fed09e2008c02384a5001210a467e86ab01da0384049859f066205ac8dd8c8c812741a4646408580ca011c252916b072901963559451004633ac9748047094a00242148cfd010a079c0b7871f00ca437413480a6810b33ac00480470b8615e48d88608809b170c2db81e6808f013402392e919d6002401182b705721bbc8e08f9d1ee61c7c29781ef07fa058c207404da5d2002402684c310da0e52026cfaf1fa9011e9748ceb043a00242cf83211f5e1aac0048ceb0b3e166c10e82e506420cf419892e9094a10a467e802303ce05bc032804704d2029c1ca4047801233ac10e82e525d2167c190832d045a166c19e84a5085233f435580230662079c15b8064802f0cec171865c80133fd416a88cd01560134042801705c6) (ReplayFast.packedGroup 6 0x4cc404a8aff01e627c2028d4ad1fd6005c25686ab043a0144367831d0c620b24139405180a2087425681cf0a06112407e4051843a12b40e7841300021c8c00b94ad046207c40b9850308921b2c0288131027e2d0c7f58723043a12b40e786ab0a061fe47ca856d0006042ca2a8277091901462098001043a12b40e78723002e52b411881f102e63fac2fb85fb0d5601443fc8345012a016a028c21d095a073c2098017295a08c40f885030892014404d4173801605cc15e41f1859250fc0f881de802f002c10e84ad039e1aac0008413061e1b3c3918231058208840b980a5002e0af4450943f196a097c65d42c18016088415fc17302650af600580a5002e33041248247196a51e465d42bb9aaa091c12f8d69114233ea094c1291f3d0ae615b8c0285430a840f542b39dce3bbc1df87e4808302340a5861303c500260048040855f00243c5421f8012087a010c00900410a560048e048167002405941838012060a049c00901250a3600482f08143002405040a78012029a104c00904110a2e0048396837b00240de40138012004a08cc00902310a2600483fc84f300241a4427580121e6205fc009017d09ce00483ee84e300241ea426f80121f82133c0090cf50976004833884b700241ac4259801209d212bc009079d05be004816e849b002418f424580120ef2121c009122108fe004946c83df00240f7422f80125042111c00915c50866004936c842f002416b4205801237ea0fec009070507ee004929883f300245ab41e5801207920fac009213507ce0048d1083db002470141eb80121c520f4c0091e11079e0048f0c83c7002478b416b801205aa0efc00903cd07760048eca83b3002469341d780123b220e8c0091df907360048b88839700246a141c9801234f20e3c009170d070600482d883470024743418d80123c1a0c5c0091d2d061e0048e30830300247004175801235b20acc0091b0d05460048bf2829b0024785414b80123c420a3c0091e3104ee0048ce0826700246d6412d8952166c7d8412b801207e2090d0610575047e3c382ea823700243658712822b002461f410180123a7a07ec0091ca9035e0048e0881870dd41b040b584d20c5a048c55f0301023e7c591bb00763e8a046c0091e2901f60048da880f70024389406189424a0c1814027804e346460781ab1b95008e206840b1361002600482f90016008c47e843111e2234c33280c28047002c0118011130a004400581d905f2234a029c12d03d90116240858304b5010e6a78d510c263522020ce9518ce3a6a01dc47723c1005637881ca801b02d414a400980760bbc0048d37000e4cc415e94ad024e003c161942d114212b400a800b001a01043658043028e019c1e580fd0472047c4788db1047e05d42c98e7e808700340218221281a07a2021c00d039a08e442a8c4302aa4a145a18dd701aa03b4026812b03f6187c66640419a6e049c45084ad023607340a5401d801605ca00ac00b05de002418b800d00760bbc0048d37000e4cc400a82c30082075c00e4041804605cc569803b05de0024011817302361b1c69b8127285a12b44508147045600340c38042803b023c0f4400985de00740068f9503ba010400482b900850076218801d0136002415c802302e60106177803b00121b2c020805303ba3e54a5f92af0006065c19f800d008a397202dd45101de4dec57f4053801212b4177801d00760be402086cb08622b442248dd7181a093468d81ab17c1010625682ef043a007401d80090d8e0ae443b806100b604cc15a81090276003416981b903d20884068808116a2133426384d307620b742df872b0621007617c801d001100be6eb8c1d035639a200ec03b027204dca3c86cb095a0bbc0aa84491af9002617c8053003a1aac60182ef043a00ec2af832105825144377850300465154006800902b2088411885f709ee01ec26c814d00fa0eca004c01d0016003401d86ab18060bbca2885e70b16008c00481dd1f2a52fc13c870f08ca00444698091130d002600e86ab180600ec2af80530dde3fb482785a7001a0bbc10e8321057e0b04a288503001207a4045808d01ae19a43ff8608801300743558c030076157c02986ef1fda413c2d381d7020200241aa80408013014c0808007003a1aac60186ef1fda00ec2af85a705de0544a2884ad086200240178554820300743558c030076157c02986ef1fda413c2d382ef043a0c8416094510a06023406b87ff0011035e00e86ab18061bbc7f6821d0076157c19082bf058251442818053022a096c9ce84c10345023601d82ef043a008c7b78145020208bc12d8120803b002c0a8808d003a130c26289aa811b071c0e085a8803b0be40a88053001600ec25682ef003a15b4a5f811306222d04046401d801a10c406281cd0039014e005803b0046014c4f89479051a10c2029c00b05de00ec43b843100460a3201dc00b01ae014c01d8431025b088c43240d780a600ec25a4053807612b417782c300a61b440f194c50d5a0e04007819b025a035c00684310316073423440d7804608ac0b980d6831710c40c6826e825b014c0f186d1070200ec096818a831b375c737826503562f92096c2ef00a6078c35684ad298a003c0cd86d107022c5401d843100ce035c1d3826f01da12ca029c2ef285a00342568053047206347a7852f0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x115c1a3865b05da1ae415187cf024a031c7ef8f5b13ad0496139817309321a942c7865b0d72201480093e705b902a628280110002529c4b980a905ba0b9c17640b1809613c405880f38e6a00b2058c0971f160d2c0b9804b0022103405882dd20c20bb41b381cf21c60d7c54d82428163163c30880b123b21ebc40c91a2816313c400881250cca0bb204bc04b0162025c27886ef21ba004416982dd093613c4308802d059a0c0c60a840d00e6105465093e51f6a0d4c2ee40b1809613c400880b0812f012c2788011012e02c2063c827217e0b7a05bc30d05bd02c630890dd228e029416582ad029e33d204bc49b09e2004400084290dc63f7c86e914704e61a4418180a505960bb409d8c5d0546057466d81371971015e12a807280970bac27180b10a06184400882870fc61d44025802d003a0b5c063881b00ae025c11692cb0ece43bc56b8273086a4d82025c2eb00aa138c05880b701e6179c02591c3024d012e175801102e6138c169804a81e705cc14382790fb902de175805509c602c403380b700e603cc093d2cb04e503ce2f882eb00220a1c3eb87b5236a118c1b287d91ed61eb402a84e301e6162ca89834b0f7a0b842e482d3070e01ec09585190cb605741cd40f3850e1f743fb820d0c5902de033841927fa09cc09681991cc102c6175817105bd01c6038806181e600b202fc0b10471008e8dd803f0ade008a005c033001615bc8dd802398164184089400b911a00cc0c286d90ad64584605836300ce0e4c82a86e900be08940059151004606a470d405f80ce0a24830821d20aa017c0dc8271058610dc2428061024e02dc0b5427180ce00720dcc06721f608b20c2c88d00f60dfc1b78225160a3fec22e84a100ce0e4c09c8135030a17941398023069a06a677881a91e690616341828281772fb43a980bb18c905461d18173030a06e40a88c2683730ddc1be8c24830b0e8c0b98ead18520de475441679e6a0dec794411b9e7e31441bd8f2e8047008c01640178d56005c0a382b9056e358208ac41502e502ce0b6802c80b702ac00e405180a2016c08a40198032061411281670d0a08740dc82708033061411280b30236193c00c81670d0619fca0680df02e6473c18740b3830a08940b3829500321a140598270852b061400c822502ce1a14138937900ea49d459241858032059c34284130d0608840e988d5256a34dc1214167844a01ea059c2210166061414a801700f619d434081bb1072059c19b86e50c8e037c7058b428373089403d86750d0200640dd81b91072070c0b3833724ea2d0c2c28646862312ac0b941a18b7a089c0d0429f8ad6515200ac29f06660052187d22d17f90c0e24d84ff09e20c6a17fc57d0af20fa217ed51302e50546753837b1d5901f60ac8151036201f2058c0b100220ab217cc3a502e5090620483f30482004449a417984fe05e217bc15117de2fac5fb8bfb17f216cc310811e84f751e40f7856505e103be077827b00590abe1d182af02e50bd6212817285e707fc62d42f183de4d340f242ef86d205ca15dc4a302e50ace8aa8172823f092c2a886f9023e1732039c9e104ed019603984290aca41dc032915882bf24f400882ba8243057c159400b8016048202ac00b00a90216005808485db002c4b6410d80160432175c00b06510b96005845885bf002c17a42dd8016234a16dc00b13590ab600582ac85b3002c2a542d780161c6a169c00b08710b3600583c28597002c32e42c780162922162c00b07ed0b0e0058f548403002c10041fb801607ea160c00b11250afe005885a857b002c44a422d801608b215dc00b140109de00589808483002c4fd422f801624a2115c00b108507f6005884083eb002c4c241c18016261a0b4c00b062102760058c8b05aa05a426284c3013a07020b4c41b048104260b48b42820f4da4003819304d2042204dcd750356355204acd6317fa35f40d592d51b7900861178f3a8033008404d82250e9601ec3408675082621dc0b5809521f6006204ac22500f61d2c43b8094813727440058225075e01ec33a84ad0e96005c04d831103e9026e7a78106804312b4112807b0d0219d43a5821d03fa0af4110818503de05bc0c9887700062bfc077809b00f60084363811b26be09dc32341078016041c6ce4095844a01ec341874b0456168c256822500f61a0433a874b0826025404dd4ed02cd025603d813f1f66026a00ccb31003204fc15d8094803300640b342bd844a0fea152c2b704e506d610685f1034e0bb40da429180ce05ca145c3a302e5018e1cc841d094e018c39d42798fee027a114c22928b509ce454800b1311018e251836900c60e841ab913309823e6c8ee424da3ba05ca0e5c00b0462140c40f81cb093613c416a83c30dde0c6c14841cb846205cc16a800b103e00044c483c31302260c0e583c9131508c600588f083e3087412641498fb61f3c0a441bd843a06f20e7c3670fcd072e279828a830b107c110822504f2192a0b9c00b115905c685f882b206e0a1a0a3c2a5002d045608a81ca80b7016c028411584ca051a085c1710335025600582be812330c45f282490229016e130825f1aa5014671480d704c6345200bc017043a12b435580010a06104c3918feb0bf617dc028901d238a1b4c179863104621b4c04883f900b6155495a81ee80b7002c3698185068a) (ReplayFast.packedGroup 6 0xb741398591268905f610e811880cf019c11c415382a608e200ec01d154d05d600e8a6c810b0074042410d803a04320b9c01d0e39006e00e801a82c300741ef415d803a0b62043c01d010d056e00e894482b30074117414f803a08aa099c01d03f9049600e8230823f00240c6861b03d103ee092814f0449015e02b828a802b088c00a40f9813a08e2077c61101f1020602d81ca80fb313430f8c4880c7025c0b840578822015a024c031009208e40d08db508160fd400e80490472018c47c404984e602046da807d0092370c30e8d950c7e35f2024c0490c2207e47cd407d809207e430880ee8093184413982dd0102012403e80ef9f3613ea03ec2dd04e6020402486111f6a1bac2dd807c817718440b940818b2236f203ec07d1b6a09041f18aa305dd0126099855d0abe012203ecdb50a3a101415d407b803a0ba2016c0bb0059013e03a920a806300c46be40499b821be46e2403180624b5c018857f1f3203bc0b0883915ed00de106823880632d640ac8031006e06445788048806f00c401b8a570a8500de01b8b31006100de0188159009e020403e803715e203ba01bc0371072518417b81b11b6e36ec6cd80fb1afd00c6040804f02b200c40ad85c51af605d403d8d7681f716cc08f407b8df201ec16e403182b617146bd803102ea07842b4934f26d208f467d81911ad2318c6b2865101f601bc0ae82330efa19cc3a3878528c608541744159809e020413480b502b617140188d7b269e02041348159062e09a47ca8c631ae20efc6bb4159810209a40278037032614ac0ac810b02b735d40d88be8821714bc295810a82b3020409c92dd19f605d41318412809f013c6b340cf838208e2027c0cf1b0605640408b31032e295c578804f01de000c6c881e128c2363c2a18d930b62047a067c081016a2cc40274081819e02046c68d8503662cc45f640cf9ace056c6b54081810206bca7280ce8103368c0d68bf7166235d2024c17d03c203bc024803104b2082415a84d301024bf400f428385de04b40b3428180ce0aca13cc16d001605c2138c127091908b615d822c84ab0bbc09683e884a70dec17c423585de05b2116c03b0a2d089603282ef02e108860b892f702cd086617783e48157026400f4069815601a210bc0ab110507c6055842e814702ac05140f9815608b2016c0f9005903c6078802c81eb03d4016412d825a00b20e7c2f50059017602e802c83970a4401641c1883e00b20dcc41d0059038e071802c81db03b401640e181c200b2065c0cb0059036606c802c81cb039401640cd819a00b206ac0d50059039e073802c8353109c01640e981d200b2075c0eb0059037606e802c81bf037c0164089811200b2045c08b0059036e06d802c81a3034401641a1844200b20cfc17f034106762b1936880d30dd4034418986ea0d6a0c2c37506b905ce1ba85aa82e30e9c0b9416d873e05ca0b3c3a102e5053e20b8172828f0e440b9413b872605ca096c41902e5049e1c68172824b16840b940c98b3605ca058c59f02e502b61c7817280bb01740b940a5893a05ca04cc36d02e5025e1b5817280cb12a40b9401185820044422405782ce311a025c235014d00ee0b98423005900760088065079a012c00e82d5005a026401d81cb084202b201dc065079a012c00e82d5005a029416f803b00ae10848b8817280cf10840b9403b82d2026405b8ce2803b01941e6801100760b2c00e403b80220bac15f84e3009608840648273092e02c404b850b08261f6c3e793d522163fc40b9865b0b1612ac0338425060200ec7d8819f07122d0c3dc82c5031209a412993c9066a0cac32440b185d6138c03280b705be406c05840c9809608841758065002e031e98d82de816317d4a7d401d803a4f0a025c04b04710196025823900ca05cc03180b100e61404255801103ea05a416f80b7018e09cc15480c90f8e296a064c01d1ade2b849b040c786d2105c2d08739292200745988d6e8163018c032817300e6111c2c684c104e600440fa82bf092e1f4410b80970fb60b7420987cf27a6442ca7e851880cb012c03280b1018e08e404e815e818f02c41ba804b0022072c11c40b180ca012c00882df0162126424a8273057a051c4d840b1802207d4271806505be012c008850b0fb61f3c0e082bf028e02a69ea8272812f09cc00882e50a4214640f882dc80cb0194025823905d60c3424a8097003209cc84093d4812f0bac88282dc80cb012c11c8063813a01ca02bc6db0dba0ea416e404b815209cc04b861111ca012c02b806505ba198c008816d05a64f640b98f7900c601cc2f883f305524d2a032c27302da2c340634057805a02a413980970c222394274804b002201940b980b1033a015a063c28105bd02c616e82c5059a0b4c20691a5100a4f4a032c04b005a02a413980970c2223940638065016202da063c0a904e6025c30888e5009605a4058d3d90f4a0b7432d842880cb09cc617861111ca004415f82df00ca4f6416e40a9812e012c0008169000202dc16f90bf10521fdc054817305f6000416f90bf10521fdc2f78611002200b416b80c9164e01cc0ce82dc815300040088375015205b4a5282db083a10146d740a986ea000416f85ef0c22004401682d7082218ac16982c704323c7204bc09702e6012c24d84f10c22004405482730d4a163c24c80b1259e)) (q (ReplayFast.packedGroup 6 0x5a113cac7002d05160a28016844b310400b42238f66005a09dc13b002d04d609a8016823f047c00b411d823a005a08bc117002d087e7be8016821f043c00b4107820e005a07fc0ff002d036606c80168187030c00b421ba622005a10bcb27002d02be0578016842b44d400b4213a2b6005a108c809002d02b60568016841f17a400b420d8c36005a104c591002d081610d8016840717bc00b41fd8bd6005a0fdc613002d07c62e5801683cf3e9c00b41e187e6005a0e8c405002d073e31180168383187c00b41bb8c32005a0d9c409002d06b63128016835318ac00b41a19f4a005a0cfc593002d066e2c78016832f17c400b418f8c5a005a0b7c20d002d057e108801681f318bc00b40a3881a005a033c0a3002d006e0fc86750192046200cc47b14ea2e5c1298bb4802f049400b801905d5005e03382df061603e400b8067003649bc0b48ce48033057c139801905ba13845e0801682bf005ca2d87e30f2e063c00b4067802e019c07dc12504520baa033c00104e603e40398125002e03e4937801b07ea083c1a88ced0f1a19f403340cf8576147200bc16f002e00c205cc3050171005e0928197002e09cc24b84df0a161f8c3cb83070f01005e0cb801905ba1ad40b78017016e05a40cd819f02be033c07d84031d42074418c82e300663b8a0cfc19700320b740b78017033601cc3e080fa8337525c16f40fb839603ea0cbc0b305d505fe33282e30d764f6c0fa417b857605b204cc09905f10276308809c8137184404d40798c2201e2069c61101a505e6308821681f703ec11c41738c2207c202fc61100bd005e00b823882c3184413d4019803208e20aac61105e10216308808482a7184484e414b8c2205ca0a4c61102c1051e30883dc828b18447cd413b8c22095a09ac6110ae1047e3088f90823b184437541178c22143a087c61126e5041e308934881ff18449a840d98c224cea061c611267902be3088b28815b184489d40a38c22181a050d3450295027690a80d28137470402f8ebe812b05c40318c19012702640cd408f90d2514200ac2e3082606ec00a4081a5c639b203fc0db006101c618881cb02cd01a6326815280b709dc9ae8158809b17c413b400f83be2c3c0f240038006051c09d8037001e00ba024c04d1b8d003e01b8003015a04ec0a3800e80670a94209400f82aa4d845da829914e9001e04d8be8800b09b489f8d37001e4a12001c0370066001407180ed03de399401e85670312000c038800704ce4184209823b0485000e01b8033000a038c07681ef1cca07942b38189000618cc0cf80e901da038c1468b23086e12840988169016e2e340244005800a016c0194049851a01a42c4802e806700dc024803300060252024c04904e6454c9f94049809200dc040856b0f2a0624003868b1a6e01fa040c0370092003415b8051082501fe12184130d160a4a027d26304e50126027804880d3066c017404f807a114c0c24049807a39940618037233a0b748a9804900b2028409c830900d1012601e87950a5e061422691531cca001401b8049034207bc06f8b23009e09ac0fd404f806e06845a1803d030a113421b9360809310dc96685010472164c9b08d74800b00dc024807f0472023c0058005009e07bc0ef81b90116454c0718080800b012401b808f00fe08e427984ff07da0d2c2e485670f2a06240028039007a10dc82a81e5146e4fac139865b0e0e104c121811d059e0b2404982130371023e03f823900920fb41a58207011e17242b38795031200f482a8a3704e6196c08e40918bde0562047c323009101fe4e88049809208e40d4809d05ba00dc04786410c8601640518039043e01fc04840a38f2a06142b584f10936405c0508135207502460bf82dd09fe000c0028033007a02842b58189086e13c40488117244a09ca048c41305a20242047c049047206a404e8037009e089c3ca8003000a00e401980a3015d013e0f781df0072013a024c08f040e012416e83ed006e0d2c07f8039007a047c0dc80d90b26172c275862f0fe61eb480083c123460eb432d8277146e0b8c0c4810f0a92159c083411f81de023a08ec58f18d623aa083cca71c3a05d467740ff8f2a15ac0c2849b09e240ec2b382dd006e521c2e58205023a104a047c611006e01e42b3856103de077c01c8075241606e403880df01032d0c89d854280f31e5401c82f08093184416e83ed006e0d2c0248795031200e4278849b04b6081c2c985cb123e4c72038c0e301da07bc2b382f08093159c2e5808c807f056410182768013047c00486230c3a079a01bcf95237600dc0df8a21007e01c46fc804880e304740d68144807f46ec510827300460b7401f803700b6068411c859100e100fe8dd811d25be09cc27881790552065a01bd1bb0ade00fc3ca81b3006e13c40bc827307a202cc2ef91510502045411c926f0036503a01bc1b3004600dc2c5827305ba01c609282eb092e05249dd4037806206cc8dd856f007e1e540528023040203fc0bd808126c2016c3dc946102f204c401b84c3098a073c083808f00c6121c04c8079003e0cac0448070806f00dc16e41b3944246ea0d7c0d51b6906b613480a702f1065e8dd84f10ade00fc3ca85df050208e42c88ef482df068411c403784e608e482f80370b22052c75c81d5268901e6a30865880e305bc03c80708327) (ReplayFast.packedGroup 6 0xcf4026815f0136034c020404d812205bc75f402f823a00a406180830b6e15042ae858b003e041c2e482dd000a005c051820b09d603e43f987fb0f5a40dc1e2834b005e0cf4022c27302ba2b0496781f4805f082c02e8ebe805304742dd85b70b7a15042ae801f020e045c069833d00520754077802f0082017c7408cb103c6389c798806f0ab6098400e4041825a0932017c003049a017c0404029820e04742de81170aba034c00f800502aa067401b8757005e05bc64381011ce234a4755806f00521e6ca31402f802e082c41d8552803f00140228e6e8033005c11d81f4800b0064002855f022e06842bf82dd03e239aa00cc01f000a0a7416e8273041201040178413003205fc0954019800a007c14e865b00320104017869908260b7413982090d76202c3fb80b309e2179408983ed0372060c0b7818f05c60132017c27f005d010e06080030bc9010632d829d05ba001413982090d76200c80c801f00820c148b4849304fe010c0a48855008b041c0cc4043800a124c1008a5704e608245da808e808353640028273041202dc78f401f800a196c14e801f0033082c00c401f800a072c09f804e80330b7413982090d7607c405190df01f1001600286cb0d8e0ae2002c6cb0d9a01dc002829f0031001600f800505ba104c02081d30186025c0f8808c8083104c16e801f000a1b2c36680450cd201f402b80410086097c12480b903e250fc76b405788260b7410385e7017a019c000812b05c6154c0fa848f034d011603b82dd003e001436386cb0d9a1a1c05f821308261b2c0228457015a04ac02b828b025a0b8c0fa81b504ed0116112821d0d8e1b342288037048605ac89f82cf008a123205fc41305ba02fc001915102560b8ca2881f5012206cc79c40bf85ba081c59784570986136c09580570e560b8c0fa8091021a08cc14140b99c3e389c0fd8e2480ef02e43438005003e01dc2e282070d8e1b3416e8413048644fc4c780bf0b9202bc083821303ce4b7407e82e303ea056427581b30462055c7308277024e058c09140bf88260b7410380bf05c607349b080fc817f07d427581f1042a08c45df82708173007c2e2866900fa0b742098243287a042c07e809783e2389412f8d4e80ef171458481c7159e097c209401f8d961b3436c8077003e04e400c407780ee04fc5764077976e2e64240825314ed007e36586cd28f2007a02bc09d00ad007e9b08139005d001610e86c70d961b34074856501b2084ca2a81e7285e01a42dc800301f6104c05c8195000a115401a811f00ee025c08180df003e04a45a140058d8e1b2c366824308ae44fc24680051686037c0bc812681731b1c07486cb0aca084c034800308260b7406c942f020e02bc2e4865b02c22cbc22b84c502560b8c05f8159017207d207dc239169103a636580e905ba07c475e8e25034a3cfa074c6cb0b8a0b740f88ebd18a206c479f40ad83e2046a04ec179013901f62b281e680d7039c6da405d802e0242023c047034a06440058e1b00ba03a40c88d6280bb064402e806b0006301c1bd8e1280d7011c106877b03220714005858b00d50176023820d0ef606440e2800b0b160174035c06100fa386202ec04703220714096805d015a12ca02ec20d03623012023c191038a37ac3bd8047038a002c64181ab17a203a46324047808e06440e2858b04ea01742a781ab003a308412f824704c22f8c60f8c2d020a3eca02ec04700d606440e2858b03562d0c5788bda808f067c0e5400b839e017402381c50b7a03ec0058eaa81f7011c3bd8191038a073c0dd83ed0b16028c030807d1bd206ac615407d832207140844047839e070475e80a300ba070c0df807d038203ec0cf81cb14ae011a07dc1bf0382389203ec1bb03820fb42c58f2d19560444051854f01f605d467880d1035601f207dc08d04be09846a586d91e89017607d858b06960fb41bb828b037607041dd805d038632ac94b8c7a80bb028c07d81c1039e0ddc1f681430b160d2c145805d22ba38e207dc77b039e07142ba405985de05ea005c00b0ace079a00bc0ef01f6081400b800102d208dc7524017802e016416e4017802e0c1c07d84f3014609cc104820527561e443c987cf0fee087c07c865b0b92467204bc077241501661398209040a028c18393ab0f261fdc0f880f8802f03ec8f792e70826000c155821d200a13cc25384ff0232025c02c8259186a29d40fc8131002d025e04b801b803602c406482a0812f025c17c4119843a401427984a709fe04fc09781bd16e60f4c3408675023103fe2b380ff0426093204bcb15012e1a0433a817c82e713c496780030a2902760b9800305de0bf200bc09d002d0966a1a8016809f013c00b409b8136005a02dc05b002d013602680168123024400b407980f2005a01fc03f002d064e0c9801681a7034c00b417982f2005a004c009002d05ce0b9801680fb01f400b405f80be005a02bc057002d02ee05d801681df03bc00b416182c2005a0aac155002d09061208016836b06d400b40418082005a021c043002d0446088801680ab015400b4085810a005a12bc341002d08ee14380168473122c00b415382a6005a0d3c1a7002d052e0a58016813f027c00b41438286005a119c759002d05260a4801684634b6c00b416582ca005a117c4b7002d051e0a380168457124400b422993c6))) (q (q (ReplayFast.packedGroup 6 0x5ea012c065033e028200fc0090aa6001400382dd03e202349678193093e40e425e81f50366007421b84eb003e081c11880ef036a09dc177812d02d9007e0f781df00ea00d49059361009900763ab801880130b7400380050012006613982dd001f082405040098d6a07c404682e30065001e16e8005003e001c2b481d50012003c00e936900310076004800703aa00a41088272803300dc3ab814b003209a405a841305c6061a00cc14b056e104c17181d904a2068a007c0370cda104c13e815f107500260038569006e075400280090aa64da40b7883a8013001c01b8569005200149b4821308be1d5c23b80a504e602bc0cd80911e81001e014801f01b2041c00385e7005a0064001856703ce16f400781ed0012030c012801c801f00640b7856703ce16f4001802d0052007c002802b001e01e46f38ead01fe098412094b3082500ae00c856703ce16f40038003005a00a400f8107018603bc0158261003900ae6ed81ff198e03546af401d81de179c2ac801d18fe00bc179401d82ea0074037825701a23e64024402583e6093c13581dc80330064016802902de3ae200cc01901860714103802d0052007c06c82dd000a19b4332803904e600fc02140198186071400f8029005a00ac00c8007020e0092015c5590aae3842012c0251c22326c0278e78804b00ac6378ddb00de00940228743010d00ae01587650ed639fc022c5b503fe06dc0378c5b005f3e6463c4019805a001c00f85c905ba001400b80a309d604cc0a7820b01f21fcc3fd9001206e011400c92cf0002154c0ac866b0cbe19b410781fd045e14a43c2807a805b00b41048272805b00b415b8412805b001c0dd820d0052007c06c82dd000a19b43328273005e159c016803f00860604132824f039209ac0eb404380a6035a01fc2dd000a015a016c02f0ace0b7400f866504e619b40148005021e011c01f802c805f0b7400f866504e619b400381bb041a00a406c800503ce16f4017804300a6035c02bc2e30aa6127c02c875680a71994139866d007e08f4130826500a609ac3ab81d90aa603ac02e4043800e06ec01781e70b7a16bc00f82dd0cc215cc106854d0052010c1308265055e04e40e440438b9237947078dd9078e0d0c0bb806f0ee100be00f80d9000600bc0c082630496343c1358df0805f09840a64007800e159c109802f0052041c0cc80ef1832039c6bc4007805e081c00f82dd000a001c00b80a3042e13ac3fd9037008a1ad4019800505ba172400f8007005e081c10b87fb206e015c05184eb002e0114336855300861d5a02bc0a300b6019a003c1250052001c02b81d103960a2a003c02f0052041c07580ed0332001a02ec41305c609ba02bc02f018600a400f810705ba015c209866505c600e413981e9033e019411a90a480af00bc06181c5003e08f402b82131e4e386473e8ca30aae013a02bc23d01860714014854900ae067c035828a80af39ec64f8e15009f01bc00e402f8052007c2e482dd000a00bc3bd81550a92159c02e841300ae01a4023804f00da057c756406d82be04f2027c04f09d6327c0c681ad1c2a2e6c7928b9f003a1bdc3fb83b700da12ea034c017258e0adc0ae4057800a0b74083801f005200bc3bd81550a92159c2e483ed00ae019c02d87dd0fee082c10b405b89d6005c1f680450032082c0cf8001022a016a033c4eb002e06b43fd9037008a006400081590d4e088a02bc3ed00ba1dec2e48047035a1fc43fd87b5206e019c0af80570cc600ca033cc851d6e379c0a3817519ad01762e4866d0cca09cc01683ed007e011c0d687f10ff61ed481b805705c6057c0c5405787da154c96781f5191e4a4c0968463228609da01fc0170aa64b3c24f845f02720272016c66504e619b43bd8039008e005c2a9849f08be04dc09c816f005900e601c826118de38541dd8e108073015c0f9402f85ba00bc01c82e3025500e60f2802f00720b7400f866504e619b401480d9000a154c0fa849f036600fc22f8059a07209ac05340438052007c021805782720aba021c2611c3500fe0018567042600241308e1880730b7400f866504e619b400280010086154c01f92cf0072000c73280fe80870b7400f866504e6129433685c9000a0b8c0b9800109d626a40ad402f83ca00a4209802f0086016402b805d00ce057c0a84067802e036c6da405d802e00a407180df061d015e02c81e5082600bc00b8029003e0b7402b80df1686017403280a504e6198c28c405d84020be404c848908f64a1202cc043082600bc00185670426057c758404383ca104c01780170112022c01483ed00b2159c5878e6501fe084c05282410086222c04a405987da074402bc01700fe0a2a027c1d10366021402c81f4809b2d0c06f87ca805f00bc1098567003e001415b82dd258e0572017c2dd09d607940418029003e1724002802f0146013402787ad078a09141a583ab075a09dc177824d07d6045483a809d05f202940ae404f81461fcc10581a8809b028c02687ad0fe6067c0d6404d8146089c1e2855306964b1a017c1e501061724002808b005e399402687ad044e4b1c2a9404d83a21fcc04f402f85ba13ac014802f025a01a2017c5c9053a09dc04283ad048a1eac3d690870f6a1fcc10d9143035207dc236846b053500a6083811d0aba15042db85b90b7600a4061802f022e) (ReplayFast.packedGroup 5 0x24010831100e200c413c85610196003e0a28254801b0004092815f0042002404582dd001a12b417781cb00e209e4110856101920874009400b8576464416e400980420024005816f001a0bbc0e5831102e23ef40a0400d83a23aca005c0f500c2072c09f81d128dd0026000800900460b72003c0bb000d0026010800905de01c2004c1d102de3aca003c12503a2057c0cf8eac800b0bfc0694001824a005c09280010012057c002800703723aca003c1250dea07c4000815f1d7a041c0a98ebf032e01ca002c009016600640044001824a00240f880070002076c0e1808d05c6002c15d802101ca0384044808b019a0374002822d0826003c0b381e100960044055400b824a074400b8005800203940708db48003002c0028125001200040e8815f03e2067c07c87f50f9e02a2002c1250012002c0008021000e1bd401d800504e608241588121022e3bb401481e100e5002e01080070012002c01d82df024a1bd400280090576057c27581f10dba40541018825105240043fb86fd0452196c2c5820902f64504139400b824a057c0f881d105be405410188290fee06a2003c125002e001c0598008800f049437a8017000a002400185e5006e002c0c480070ad60032005c0090006179415d80150016072c078400b9be6002a00ac01500120aec00185e5006e034457f92f70442009c0318092802b0494004822d098a130c26082bb000600dc0f886f5001e010417780ff01a203340b8808d02d615842bc801503410026004812a8017072c07b801c8013002437a800b0d56514400286f5004a07c452b8e6a80170024010812503e21bd40028169060e002c7908db11dca1354142821306323c8c752805f01da03541f3400b824a07c437a8169060e3c8411f800a804b0a141094021802e049200fc28f04ba1b3c2e4858b035900760b8800305f100661f681d1019d003e08a851709820862005c28503cd002613980090dea002c0f88ef9022e082477a400b84e60a9c0fa8273036613ac0f88ac10fba1fdc0b7820901f1002637a8004800f00f40c240058012001c16e800525c603f473786f91cd50026004800b000e028c16e80050031002e0048037000a0b74003800f004a00240508b15033e0074001802102e2002c06e816a801f001c16e8005001e09ca00ec2dd03be002c00cc00300410026003800500320adc00282dd000e009400481f1011a104c00f802b0aa610dc00e903926d212f4297803f037e05bc9b08e388057104c0f891ae803f001c16e800903e20234002801f087e00ac15b84130cda388c79e81ab04be313c09c8d4c805707c4139815d04123cf2014c2ef022a)) (q (ReplayFast.packedGroup 3 0x162c1b2801c801b04b4002400b833e027c3f887fb20321e9c392846b04550026000800507da470c35585e70c02180c00f40078002008427980f28003000416e4005801207440cf8f350002002416e800703f20012003c0090042001c0e881ae80130004010800705ba0bbc004806504f202c4064800b01a23e6406682830046003402084c109a6031436581ea801b000416e80230d6a04ec1c3821d0c020a5c925828f00a200ca005c00105ba0bbc03282790432130410e801a8013000400482ef05ba0034188800b04f1003602a8db480170bbc003802101ce035409a800e8013000400540078002003400382ef05ba) (q (ReplayFast.packedGroup 2 0xc00491c300e6179c59e400380020bac00687eb0fae1ed402a82df280601cc00280031cc6146405b820300150036175805500420c440e5800d00e6031c00080110042003403991c3070e179c28c90e502de1f5c0b287b5001d0046010800d00e6137c1398ac10fae1f743da87f702de065c0c7800fa36a) (ReplayFast.packedGroup 1 0x382eb001a1fac24a87db0f9e00048e4827280030004175800d0fd61f743fb821d095a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29717 : (runProg 6 (evenMask 217) (s29717,get4 s29717 0) p29717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h22 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u19 := (R u27 (R u23 (R u20 Z941 20) 23) 27)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29717 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1168 23),Z5773,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2059,Z6784,Z2059,Z2059⟩,⟨Z2827,Z7455,Z2827,Z2827⟩⟩,⟨⟨Z244,(R (R Z4246 u15 15) u79 79),Z244,Z244⟩,⟨Z1349,Z6058,Z1349,Z1349⟩,⟨(R u107 Z2235 107),Z6973,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2983,(R (R Z7631 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1563,Z6334,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7179 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3181 u64 64),Z7776,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5270 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z6590,Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1243,Z5803,Z1243,Z1243⟩,⟨Z2092,Z6819,Z2092,Z2092⟩,⟨Z2853,Z7483,Z2853,Z2853⟩⟩,⟨⟨(R Z348 u79 79),Z4696,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u27 (R u20 Z1415 20) 27),Z6120,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7023,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2999,Z7661,Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),(R Z5152 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6390 u19 19),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3234 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z5295 u15 15) u79 79),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1885,Z6656,Z1885,Z1885⟩,⟨Z2671,(R Z7353 u16 16),Z2671,Z2671⟩,Z3653⟩⟩,⟨⟨⟨Z87,(R Z4149 u78 78),Z87,Z87⟩,⟨Z1309,Z5869,Z1309,Z1309⟩,⟨Z2169,Z6858,Z2169,Z2169⟩,⟨Z2882,(R Z7517 u19 19),Z2882,Z2882⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4778 u15 15) u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1495 93),Z6194,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R Z7057 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R (R Z7687 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u76 Z610 76),(R Z5180 u78 78),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1677 u128 128),Z6482,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2517 113),Z7263,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R (R Z7847 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1123,(R (R Z5311 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u38 Z1964 38),Z6702,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u113 Z2719 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4220 u15 15) u79 79),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1325,Z6002,Z1325,Z1325⟩,⟨Z2206,(R (R Z6916 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2953,(R (R (R Z7556 u19 19) u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z393,Z4885,Z393,Z393⟩,⟨Z1531,(R Z6262 u16 16),Z1531,Z1531⟩,⟨(R u45 Z2332 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R (R Z7740 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5216 u15 15) u22 22) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,Z6540,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z7305 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3456⟩,⟨⟨Z1140,Z5638,Z1140,Z1140⟩,⟨Z2041,(R Z6750 u19 19),Z2041,Z2041⟩,⟨(R Z2784 u102 102),Z7424,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 (R u20 Z1206 20) 23),Z5778,(R u23 (R u20 Z1206 20) 23),(R u23 (R u20 Z1206 20) 23)⟩,⟨(R u38 Z2063 38),(R Z6793 u19 19),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R Z2836 u87 87),(R (R Z7460 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z276,(R (R Z4252 u15 15) u79 79),Z276,Z276⟩,⟨Z1353,Z6074,Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,(R (R Z7642 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z455,(R (R Z5099 u22 22) u78 78),Z455,Z455⟩,⟨(R u27 Z1579 27),(R (R Z6346 u64 64) u128 128),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2457 u16 16),Z7191,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3191,Z7784,Z3191,Z3191⟩⟩,⟨⟨Z927,(R (R Z5274 u15 15) u79 79),Z927,Z927⟩,⟨Z1867,(R (R Z6600 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z7336 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5842,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R Z2096 u102 102),Z6824,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2863,(R (R Z7488 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4753 u22 22) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u27 (R u20 Z1422 20) 27),Z6134,(R u27 (R u20 Z1422 20) 27),(R u27 (R u20 Z1422 20) 27)⟩,⟨(R u107 Z2276 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),Z7668,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z5156 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1654,Z6404,Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3255,(R (R Z7822 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z5299 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1889,(R (R Z6672 u64 64) u128 128),Z1889,Z1889⟩,⟨(R Z2678 u84 84),(R Z7365 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4176 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1313,Z5956,Z1313,Z1313⟩,⟨Z2178,Z6875,Z2178,Z2178⟩,⟨Z2889,(R Z7525 u19 19),Z2889,Z2889⟩⟩,⟨⟨Z380,(R (R Z4782 u15 15) u79 79),Z380,Z380⟩,⟨(R u93 Z1503 93),Z6218,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2320 109),(R Z7085 u19 19),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3092,Z7699,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z614 76),(R Z5185 u78 78),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6492 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R Z7286 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3392,(R (R Z7851 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨Z1127,(R Z5438 u22 22),Z1127,Z1127⟩,⟨(R u38 Z1968 38),(R (R Z6712 u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨Z2734,(R Z7399 u19 19),Z2734,Z2734⟩,Z3715⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4230 u15 15) u79 79),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1335,Z6012,Z1335,Z1335⟩,⟨(R u43 Z2217 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2962,(R (R (R Z7560 u19 19) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z397,Z4899,Z397,Z397⟩,⟨(R (R Z1540 u22 22) u29 29),(R Z6284 u16 16),(R (R Z1540 u22 22) u29 29),(R (R Z1540 u22 22) u29 29)⟩,⟨(R u45 Z2336 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7750,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z5220 u15 15) u22 22) u79 79),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1815 107),Z6550,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z7309 u16 16) u19 19),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3495⟩,⟨⟨Z1144,Z5644,Z1144,Z1144⟩,⟨Z2047,(R (R Z6765 u16 16) u19 19),Z2047,Z2047⟩,⟨Z2789,Z7431,Z2789,Z2789⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1210 23),Z5783,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2068,(R Z6797 u19 19),Z2068,Z2068⟩,⟨Z2840,Z7469,Z2840,Z2840⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4450,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1357,Z6086,Z1357,Z1357⟩,⟨(R u43 Z2244 43),Z6997,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,Z7652,Z2991,Z2991⟩⟩,⟨⟨(R Z485 u12 12),(R Z5122 u78 78),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R Z6358 u19 19),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨Z2476,Z7197,Z2476,Z2476⟩,⟨(R Z3205 u128 128),(R (R Z7790 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5280 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1875,Z6634,Z1875,Z1875⟩,⟨(R u20 Z2646 20),(R Z7340 u16 16),(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3982 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5854,Z1254,Z1254⟩,⟨(R Z2101 u102 102),(R (R Z6838 u64 64) u128 128),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2867,(R Z7503 u19 19),Z2867,Z2867⟩⟩,⟨⟨Z357,(R Z4765 u78 78),Z357,Z357⟩,⟨(R u20 Z1431 20),Z6160,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2300 45),(R (R Z7035 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),Z7675,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u76 Z597 76),(R Z5163 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1662,Z6440,Z1662,Z1662⟩,⟨(R u113 Z2509 113),Z7246,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u109 Z1931 109),Z6680,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4194 u15 15) u22 22) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1317,Z5970,Z1317,Z1317⟩,⟨Z2198,(R (R Z6880 u64 64) u128 128),Z2198,Z2198⟩,⟨(R u49 Z2902 49),(R Z7534 u19 19),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z385,Z4828,Z385,Z385⟩,⟨(R u93 Z1510 93),(R (R Z6232 u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2324 109),Z7102,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R (R Z7717 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z618,(R Z5189 u78 78),Z618,Z618⟩,⟨Z1755,Z6514,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3399⟩,⟨⟨Z1132,(R Z5495 u22 22),Z1132,Z1132⟩,⟨Z2018,Z6719,Z2018,Z2018⟩,⟨Z2764,(R Z7406 u19 19),Z2764,Z2764⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4236 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z6020,Z1341,Z1341⟩,⟨(R u43 Z2225 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2970,(R (R Z7577 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z401,(R (R (R Z5063 u15 15) u78 78) u79 79),Z401,Z401⟩,⟨(R u93 Z1547 93),(R Z6296 u19 19),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2356 109),Z7167,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7758 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z823,(R (R Z5240 u15 15) u79 79),Z823,Z823⟩,⟨(R u107 Z1828 107),Z6562,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R (R Z7313 u16 16) u19 19),Z2575,Z2575⟩,Z3525⟩,⟨⟨(R u23 Z1150 23),Z5648,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u38 Z2051 38),(R Z6769 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u23 Z2797 23),Z7438,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1220 20),Z5787,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2082,(R Z6803 u19 19),Z2082,Z2082⟩,⟨Z2846,Z7476,Z2846,Z2846⟩⟩,⟨⟨(R u23 Z310 23),Z4603,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 (R Z1382 u19 19) 27),(R Z6108 u16 16),(R u27 (R Z1382 u19 19) 27),(R u27 (R Z1382 u19 19) 27)⟩,⟨(R u43 Z2250 43),Z7016,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2995,Z7656,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z499 76),(R Z5126 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1636,(R Z6374 u19 19),Z1636,Z1636⟩,⟨(R Z2484 u128 128),(R Z7208 u19 19),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3209,(R (R Z7796 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R (R Z5284 u15 15) u79 79),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1879,(R (R Z6652 u64 64) u128 128),Z1879,Z1879⟩,⟨Z2660,(R Z7344 u16 16),Z2660,Z2660⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5859,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6850,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2873,(R Z7508 u19 19),Z2873,Z2873⟩⟩,⟨⟨Z365,(R (R Z4771 u15 15) u79 79),Z365,Z365⟩,⟨(R u76 Z1458 76),(R Z6170 u16 16),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2311 45),(R (R Z7052 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),(R (R Z7681 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5175 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1673 u128 128),Z6466,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2513 113),Z7255,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,(R (R Z7841 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5307 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1955 38),Z6690,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u113 Z2712 113),(R Z7389 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4204 u15 15) u79 79),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1321,Z5984,Z1321,Z1321⟩,⟨Z2202,Z6895,Z2202,Z2202⟩,⟨Z2942,(R (R (R Z7545 u19 19) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z389,Z4864,Z389,Z389⟩,⟨(R u93 Z1516 93),(R Z6248 u16 16),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2328 109),(R (R Z7117 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R (R Z7731 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z677,(R (R (R Z5209 u15 15) u22 22) u79 79),Z677,Z677⟩,⟨Z1777,(R (R Z6530 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u49 Z2531 49),(R Z7296 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3451⟩,⟨⟨Z1136,(R Z5503 u22 22),Z1136,Z1136⟩,⟨Z2028,Z6733,Z2028,Z2028⟩,⟨Z2775,Z7417,Z2775,Z2775⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4240 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z6034,Z1345,Z1345⟩,⟨(R u107 Z2230 107),(R Z6954 u19 19),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2976,Z7613,Z2976,Z2976⟩⟩,⟨⟨Z405,(R (R (R Z5068 u15 15) u78 78) u79 79),Z405,Z405⟩,⟨(R u93 Z1554 93),Z6316,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3176,(R (R Z7765 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5244 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,Z6578,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R (R Z7317 u16 16) u19 19),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3557⟩,⟨⟨(R u23 Z1158 23),Z5760,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2055,(R Z6775 u16 16),Z2055,Z2055⟩,⟨Z2816,Z7447,Z2816,Z2816⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 (R Z1170 u19 19) 23),Z5774,(R u23 (R Z1170 u19 19) 23),(R u23 (R Z1170 u19 19) 23)⟩,⟨(R u38 Z2060 38),Z6785,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2830,Z7456,Z2830,Z2830⟩⟩,⟨⟨Z247,(R (R Z4247 u15 15) u79 79),Z247,Z247⟩,⟨Z1350,Z6062,Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z6976,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2984,(R (R Z7632 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5093 u22 22) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1571 u78 78),Z6338,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7186 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3182 u64 64),Z7777,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5271 u15 15) u79 79),Z883,Z883⟩,⟨Z1862,Z6594,Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z7332 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1247,Z5807,Z1247,Z1247⟩,⟨Z2093,Z6820,Z2093,Z2093⟩,⟨Z2859,Z7484,Z2859,Z2859⟩⟩,⟨⟨(R Z349 u87 87),Z4700,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1417 27),Z6124,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2273 107),Z7024,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),Z7664,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z512,(R Z5153 u78 78),Z512,Z512⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6394 u19 19),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),Z7227,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3235 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u20 Z1001 20),(R (R Z5296 u15 15) u79 79),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1886,Z6658,Z1886,Z1886⟩,⟨Z2675,(R Z7357 u16 16),Z2675,Z2675⟩,Z3654⟩⟩,⟨⟨⟨Z88,(R Z4151 u78 78),Z88,Z88⟩,⟨Z1310,Z5871,Z1310,Z1310⟩,⟨Z2175,(R (R Z6862 u64 64) u128 128),Z2175,Z2175⟩,⟨Z2885,(R (R (R Z7521 u19 19) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4779 u15 15) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1497 93),Z6198,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R Z7062 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),Z7691,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5181 u78 78),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6484,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,(R (R Z7848 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z1124,(R (R Z5312 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u38 Z1965 38),(R (R Z6706 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u113 Z2720 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩,⟨⟨⟨Z180,(R (R Z4226 u15 15) u79 79),Z180,Z180⟩,⟨Z1326,Z6006,Z1326,Z1326⟩,⟨(R u43 Z2212 43),(R (R Z6918 u16 16) u19 19),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R Z7557 u19 19),Z2958,Z2958⟩⟩,⟨⟨Z394,Z4890,Z394,Z394⟩,⟨Z1532,(R Z6264 u16 16),Z1532,Z1532⟩,⟨(R u45 Z2333 45),Z7146,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),Z7742,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5217 u15 15) u22 22) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1782 u102 102),Z6542,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2552 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨Z1141,Z5639,Z1141,Z1141⟩,⟨Z2043,Z6752,Z2043,Z2043⟩,⟨(R Z2785 u102 102),Z7425,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 (R u20 Z1207 20) 23),Z5779,(R u23 (R u20 Z1207 20) 23),(R u23 (R u20 Z1207 20) 23)⟩,⟨(R u38 Z2064 38),(R Z6794 u19 19),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R Z2837 u87 87),Z7463,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z285,(R Z4318 u22 22),Z285,Z285⟩,⟨Z1354,Z6078,Z1354,Z1354⟩,⟨(R u107 Z2240 107),Z6994,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2988,Z7645,Z2988,Z2988⟩⟩,⟨⟨Z459,(R Z5117 u78 78),Z459,Z459⟩,⟨(R u23 Z1581 23),(R (R Z6348 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7192,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3201,(R (R Z7786 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z928,(R (R Z5275 u15 15) u79 79),Z928,Z928⟩,⟨Z1869,(R (R Z6626 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2628,(R Z7337 u16 16),Z2628,Z2628⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1251 u87 87),Z5843,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2097 u102 102),Z6826,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2864 u64 64),(R Z7496 u19 19),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨(R u20 Z1424 20),Z6140,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7031,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3031 107),(R (R Z7672 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5159 u78 78),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1656,Z6412,Z1656,Z1656⟩,⟨(R u113 Z2506 113),Z7238,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z5300 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1890,Z6674,Z1890,Z1890⟩,⟨(R Z2679 u84 84),(R Z7368 u16 16),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4180 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1314,Z5958,Z1314,Z1314⟩,⟨Z2180,(R (R Z6877 u64 64) u128 128),Z2180,Z2180⟩,⟨(R Z2890 u128 128),(R Z7526 u19 19),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z381,(R (R Z4783 u15 15) u79 79),Z381,Z381⟩,⟨(R u93 Z1506 93),Z6222,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2321 109),(R Z7089 u19 19),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z7700,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z615 76),(R Z5186 u78 78),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1731,Z6494,Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z7287,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3393,(R (R Z7852 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z1128,(R Z5440 u22 22),Z1128,Z1128⟩,⟨(R u38 Z1969 38),Z6713,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u38 Z2748 38),(R Z7401 u19 19),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4231 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z6014,Z1336,Z1336⟩,⟨(R u43 Z2222 43),(R Z6932 u19 19),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2963,(R (R (R Z7563 u19 19) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z398,Z4901,Z398,Z398⟩,⟨(R (R Z1541 u22 22) u29 29),(R Z6286 u16 16),(R (R Z1541 u22 22) u29 29),(R (R Z1541 u22 22) u29 29)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7159,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨(R u109 Z3143 109),(R (R Z7753 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z820 76),(R (R (R Z5221 u15 15) u22 22) u79 79),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u107 Z1818 107),Z6554,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2556 113),(R (R Z7310 u16 16) u19 19),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3517⟩,⟨⟨Z1145,Z5645,Z1145,Z1145⟩,⟨Z2048,(R Z6766 u16 16),Z2048,Z2048⟩,⟨Z2792,(R (R Z7433 u64 64) u128 128),Z2792,Z2792⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1211 23),Z5784,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2069,(R Z6800 u19 19),Z2069,Z2069⟩,⟨Z2841,(R (R Z7473 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4562,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1358,Z6090,Z1358,Z1358⟩,⟨(R u43 Z2245 43),(R (R Z7000 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,Z7653,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z488 76),(R Z5123 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1625,(R Z6362 u19 19),Z1625,Z1625⟩,⟨Z2479,Z7200,Z2479,Z2479⟩,⟨(R Z3206 u128 128),Z7792,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5281 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1876,Z6638,Z1876,Z1876⟩,⟨(R u20 Z2647 20),(R Z7341 u16 16),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3983 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1279 u29 29),Z5855,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2102,Z6842,Z2102,Z2102⟩,⟨Z2869,(R Z7504 u19 19),Z2869,Z2869⟩⟩,⟨⟨Z359,(R Z4766 u78 78),Z359,Z359⟩,⟨(R u76 Z1451 76),Z6162,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2301 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u91 91),(R (R Z7677 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5164 u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1663,(R (R Z6446 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u113 Z2510 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R (R Z7832 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z1009 20),(R (R Z5304 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1939 u102 102),Z6682,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u49 Z2688 49),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4195 u15 15) u22 22) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1318,Z5972,Z1318,Z1318⟩,⟨Z2199,(R (R Z6883 u64 64) u128 128),Z2199,Z2199⟩,⟨(R u113 Z2928 113),(R Z7537 u19 19),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z386,Z4834,Z386,Z386⟩,⟨(R u93 Z1513 93),(R (R Z6240 u16 16) u19 19),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2325 109),Z7104,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5190 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1771,Z6518,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3415⟩,⟨⟨Z1133,(R Z5496 u22 22),Z1133,Z1133⟩,⟨Z2020,(R (R Z6730 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2769,(R Z7408 u19 19),Z2769,Z2769⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4237 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,Z6022,Z1342,Z1342⟩,⟨(R u107 Z2226 107),(R Z6947 u19 19),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,(R (R Z7587 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨Z402,(R (R (R Z5064 u15 15) u78 78) u79 79),Z402,Z402⟩,⟨(R u93 Z1549 93),Z6304,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2358 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7759,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z5241 u15 15) u79 79),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1833,(R (R Z6566 u64 64) u128 128),Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R (R Z7314 u16 16) u19 19),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3536⟩,⟨⟨(R u23 Z1151 23),Z5650,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u38 Z2052 38),(R Z6770 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R u23 Z2805 23),Z7442,(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1221,Z5788,Z1221,Z1221⟩,⟨Z2083,(R Z6804 u19 19),Z2083,Z2083⟩,⟨Z2847,(R (R Z7478 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z330,Z4655,Z330,Z330⟩,⟨(R u27 (R Z1385 u19 19) 27),Z6110,(R u27 (R Z1385 u19 19) 27),(R u27 (R Z1385 u19 19) 27)⟩,⟨(R u107 Z2269 107),Z7017,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2996,Z7657,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z500 76),(R Z5148 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1646 u16 16),(R Z6382 u19 19),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2485 u128 128),(R Z7210 u19 19),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3210 u128 128),Z7797,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5292 u15 15) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1880,Z6653,Z1880,Z1880⟩,⟨Z2662,(R Z7348 u16 16),Z2662,Z2662⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1304 u91 91),Z5864,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6851,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2876,(R Z7510 u19 19),Z2876,Z2876⟩⟩,⟨⟨Z366,(R (R Z4774 u15 15) u79 79),Z366,Z366⟩,⟨(R (R Z1461 u84 84) u91 91),Z6174,(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u45 Z2312 45),(R Z7053 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3074 u64 64),Z7682,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R Z5176 u78 78),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1674 u128 128),Z6470,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2514 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R (R Z7842 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1956 38),Z6694,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u113 Z2713 113),(R Z7390 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4214 u15 15) u79 79),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1322,Z5986,Z1322,Z1322⟩,⟨Z2203,Z6896,Z2203,Z2203⟩,⟨Z2946,(R Z7547 u19 19),Z2946,Z2946⟩⟩,⟨⟨Z390,Z4865,Z390,Z390⟩,⟨(R u93 Z1517 93),(R Z6254 u16 16),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨Z2329,(R (R Z7136 u64 64) u128 128),Z2329,Z2329⟩,⟨Z3105,(R (R Z7732 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z679,(R (R (R Z5212 u15 15) u22 22) u79 79),Z679,Z679⟩,⟨(R Z1778 u102 102),(R (R Z6532 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2532 49),(R Z7297 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3452⟩,⟨⟨Z1137,Z5612,Z1137,Z1137⟩,⟨Z2029,Z6736,Z2029,Z2029⟩,⟨Z2778,Z7418,Z2778,Z2778⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4242 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,(R Z6038 u16 16),Z1346,Z1346⟩,⟨(R u107 Z2232 107),(R Z6955 u19 19),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,Z7618,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5069 u15 15) u78 78) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1556,Z6326,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7174 u16 16) u19 19),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3177,(R (R Z7768 u64 64) u128 128),Z3177,Z3177⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5245 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z6582,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R (R Z7318 u16 16) u19 19),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3559⟩,⟨⟨(R u23 Z1162 23),Z5769,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2056,(R Z6777 u16 16),Z2056,Z2056⟩,⟨Z2818,Z7449,Z2818,Z2818⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 (R Z1173 u19 19) 23),Z5775,(R u23 (R Z1173 u19 19) 23),(R u23 (R Z1173 u19 19) 23)⟩,⟨(R u38 Z2061 38),Z6790,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2834,Z7457,Z2834,Z2834⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4248 u15 15) u79 79),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1351,Z6064,Z1351,Z1351⟩,⟨(R u107 Z2237 107),Z6977,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2985,Z7633,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5096 u22 22) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z6340,Z1572,Z1572⟩,⟨Z2435,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3184 u64 64),Z7778,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z5272 u15 15) u79 79),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1863,Z6596,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z7333 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1248 u84 84) u87 87),Z5814,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2094,Z6822,Z2094,Z2094⟩,⟨(R Z2861 u64 64),(R (R Z7485 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4712,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u27 (R u20 Z1418 20) 27),Z6130,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,⟨(R u107 Z2274 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R Z7666 u64 64) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z5154 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z6398 u19 19) u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2500 49),Z7228,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3236 u64 64),Z7818,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z5297 u15 15) u79 79),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1887,Z6666,Z1887,Z1887⟩,⟨(R Z2676 u84 84),(R Z7360 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4162 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1311,Z5907,Z1311,Z1311⟩,⟨Z2176,(R (R Z6868 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2887 u128 128),(R Z7522 u19 19),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4780 u15 15) u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1498 93),Z6206,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,Z7695,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z612 76),(R Z5182 u78 78),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6486,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z7849,Z3375,Z3375⟩⟩,⟨⟨Z1125,(R Z5434 u22 22),Z1125,Z1125⟩,⟨(R u38 Z1966 38),(R (R Z6708 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u113 Z2726 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4228 u15 15) u79 79),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1327,Z6008,Z1327,Z1327⟩,⟨(R u43 Z2213 43),(R Z6920 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,(R Z7558 u19 19),Z2959,Z2959⟩⟩,⟨⟨Z395,Z4891,Z395,Z395⟩,⟨Z1535,(R Z6266 u16 16),Z1535,Z1535⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7747 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5218 u15 15) u22 22) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1784,Z6546,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R (R Z7307 u16 16) u19 19),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3488⟩,⟨⟨Z1142,Z5641,Z1142,Z1142⟩,⟨Z2044,(R (R Z6763 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2786 u102 102),Z7428,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 (R u20 Z1208 20) 23),Z5781,(R u23 (R u20 Z1208 20) 23),(R u23 (R u20 Z1208 20) 23)⟩,⟨(R u38 Z2065 38),(R Z6795 u19 19),(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R Z2838 u87 87),(R (R Z7467 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4336 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,Z6082,Z1355,Z1355⟩,⟨(R u107 Z2241 107),Z6995,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2989,Z7648,Z2989,Z2989⟩⟩,⟨⟨Z478,(R Z5118 u78 78),Z478,Z478⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6352 u19 19),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7193,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3202,Z7788,Z3202,Z3202⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5276 u15 15) u79 79),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1870,(R (R Z6628 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u20 Z2637 20),(R Z7338 u16 16),(R u20 Z2637 20),(R u20 Z2637 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5850,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R Z2098 u102 102),Z6827,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2865 u64 64),(R (R (R Z7500 u19 19) u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z354,(R Z4759 u78 78),Z354,Z354⟩,⟨Z1426,Z6142,Z1426,Z1426⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7032,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3033 107),Z7673,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5161 u78 78),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1657,Z6420,Z1657,Z1657⟩,⟨(R u113 Z2507 113),Z7239,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u128 128),Z7827,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z5301 u15 15) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6676,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R Z2680 u84 84),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4183 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,Z5960,Z1315,Z1315⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,⟨(R Z2891 u128 128),(R Z7529 u19 19),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z382,(R Z4810 u22 22),Z382,Z382⟩,⟨(R u93 Z1507 93),Z6226,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2322 109),(R Z7090 u19 19),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3094,Z7703,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z616 76),(R Z5187 u78 78),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u38 Z1742 38),Z6500,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2524 49),Z7288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z1130,(R Z5477 u22 22),Z1130,Z1130⟩,⟨Z1996,(R Z6715 u16 16),Z1996,Z1996⟩,⟨(R Z2756 u22 22),(R Z7402 u19 19),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4232 u15 15) u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1337,Z6016,Z1337,Z1337⟩,⟨(R u43 Z2223 43),Z6940,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R (R Z7565 u19 19) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨Z399,(R (R (R (R Z5058 u15 15) u22 22) u78 78) u79 79),Z399,Z399⟩,⟨(R (R Z1544 u22 22) u29 29),(R (R (R Z6292 u16 16) u64 64) u128 128),(R (R Z1544 u22 22) u29 29),(R (R Z1544 u22 22) u29 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7162 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R u109 Z3145 109),Z7754,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z821 76),(R (R Z5237 u15 15) u79 79),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1819 107),Z6556,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u19 19),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z1146,Z5646,Z1146,Z1146⟩,⟨Z2049,(R Z6767 u16 16),Z2049,Z2049⟩,⟨Z2795,Z7434,Z2795,Z2795⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1218 20),Z5785,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2080,(R Z6801 u19 19),Z2080,Z2080⟩,⟨Z2843,Z7474,Z2843,Z2843⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4570,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1359,Z6094,Z1359,Z1359⟩,⟨(R u43 Z2247 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2993,Z7654,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z489 76),(R Z5124 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1627,(R Z6366 u19 19),Z1627,Z1627⟩,⟨(R Z2482 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3207 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z934,(R (R Z5282 u15 15) u79 79),Z934,Z934⟩,⟨Z1877,Z6646,Z1877,Z1877⟩,⟨(R u20 Z2648 20),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3984 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1286 93),Z5857,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6847 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R Z7506 u19 19),Z2870,Z2870⟩⟩,⟨⟨Z360,(R Z4767 u78 78),Z360,Z360⟩,⟨Z1452,(R (R Z6166 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u45 Z2309 45),(R Z7037 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,Z7678,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z602 76),(R Z5173 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1668,Z6450,Z1668,Z1668⟩,⟨(R u113 Z2511 113),Z7248,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3321,(R (R Z7836 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z1042,(R (R Z5305 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u38 Z1949 38),(R (R Z6686 u64 64) u128 128),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u49 Z2694 49),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R (R (R Z4196 u15 15) u22 22) u79 79),Z139,Z139⟩,⟨Z1319,(R Z5976 u19 19),Z1319,Z1319⟩,⟨Z2200,(R Z6885 u16 16),Z2200,Z2200⟩,⟨(R u113 Z2934 113),(R (R (R Z7538 u19 19) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z387,Z4835,Z387,Z387⟩,⟨(R u93 Z1514 93),(R Z6244 u16 16),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2326 109),Z7112,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R (R Z7726 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5191 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1772,Z6526,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R (R Z7293 u16 16) u19 19),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3417⟩,⟨⟨Z1134,(R Z5499 u22 22),Z1134,Z1134⟩,⟨Z2021,Z6731,Z2021,Z2021⟩,⟨Z2771,(R Z7409 u19 19),Z2771,Z2771⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4238 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z6026 u64 64) u128 128),Z1343,Z1343⟩,⟨(R u107 Z2228 107),(R Z6949 u19 19),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2973,(R (R Z7596 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z403,(R (R (R Z5066 u15 15) u78 78) u79 79),Z403,Z403⟩,⟨(R u93 Z1550 93),Z6308,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2361 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,(R (R Z7762 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5242 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R Z6568 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2586 49),(R (R Z7315 u16 16) u19 19),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3540⟩,⟨⟨(R u23 Z1152 23),Z5756,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u38 Z2053 38),(R Z6773 u16 16),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R u23 Z2807 23),(R (R Z7443 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1241,Z5797,Z1241,Z1241⟩,⟨Z2084,(R (R (R Z6805 u19 19) u64 64) u128 128),Z2084,Z2084⟩,⟨Z2850,Z7479,Z2850,Z2850⟩⟩,⟨⟨Z333,Z4693,Z333,Z333⟩,⟨Z1413,Z6112,Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,Z7658,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z501 76),(R Z5150 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1647 u64 64),(R Z6384 u19 19),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2486 u128 128),(R Z7211 u19 19),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3211,(R (R Z7802 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5293 u15 15) u79 79),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1882,Z6654,Z1882,Z1882⟩,⟨Z2665,(R Z7351 u16 16),Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4122 u15 15) u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z5865,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6854,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2878,(R (R (R Z7511 u19 19) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z369,(R (R Z4775 u15 15) u79 79),Z369,Z369⟩,⟨(R u93 Z1493 93),(R Z6178 u19 19),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),(R (R Z7054 u16 16) u19 19),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3075 u64 64),(R (R Z7684 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5177 u78 78),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1675 u128 128),Z6476,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2515 113),Z7259,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,Z7844,Z3326,Z3326⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z5309 u15 15) u79 79),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z1959 38),(R (R Z6698 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u113 Z2714 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3686⟩⟩,⟨⟨⟨Z174,(R (R Z4216 u15 15) u79 79),Z174,Z174⟩,⟨Z1323,Z5990,Z1323,Z1323⟩,⟨Z2204,(R (R Z6900 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2949,(R (R (R Z7551 u19 19) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z391,Z4866,Z391,Z391⟩,⟨(R u93 Z1518 93),(R Z6256 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2330 45),Z7138,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),Z7737,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z688,(R (R (R Z5213 u15 15) u22 22) u79 79),Z688,Z688⟩,⟨(R Z1779 u102 102),Z6534,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2549 113),(R Z7298 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z1138,Z5622,Z1138,Z1138⟩,⟨Z2032,Z6737,Z2032,Z2032⟩,⟨(R Z2781 u102 102),(R (R Z7422 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4244 u15 15) u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1347,(R Z6046 u19 19),Z1347,Z1347⟩,⟨(R u107 Z2233 107),(R (R (R Z6958 u19 19) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2979,Z7620,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5070 u15 15) u78 78) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1558,Z6330,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3179 u64 64),Z7770,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5246 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z6586,Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7319 u16 16) u19 19) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3560⟩,⟨⟨(R u23 Z1163 23),Z5770,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2057,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2057,Z2057⟩,⟨Z2819,Z7451,Z2819,Z2819⟩,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,Z5777,Z1201,Z1201⟩,⟨(R u38 Z2062 38),(R (R Z6792 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z2835 u87 87),Z7459,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4250 u15 15) u79 79),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1352,Z6066,Z1352,Z1352⟩,⟨(R u107 Z2238 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,Z7634,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5098 u22 22) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6344,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R Z2456 u64 64),Z7190,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3189,Z7782,Z3189,Z3189⟩⟩,⟨⟨Z926,(R (R Z5273 u15 15) u79 79),Z926,Z926⟩,⟨Z1866,(R (R Z6598 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R Z7334 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1249 u84 84) u87 87),Z5839,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2095,Z6823,Z2095,Z2095⟩,⟨(R Z2862 u64 64),(R (R Z7487 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R (R Z4751 u15 15) u78 78) u79 79),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u27 Z1420 27),Z6132,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7027,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7667,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5155 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1652,(R (R (R Z6400 u19 19) u64 64) u128 128),Z1652,Z1652⟩,⟨(R u49 Z2502 49),Z7229,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3237,Z7820,Z3237,Z3237⟩⟩,⟨⟨(R u20 Z1003 20),(R (R Z5298 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1888,(R (R Z6670 u64 64) u128 128),Z1888,Z1888⟩,⟨(R Z2677 u84 84),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4172 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1312,Z5954,Z1312,Z1312⟩,⟨Z2177,(R (R Z6873 u64 64) u128 128),Z2177,Z2177⟩,⟨(R Z2888 u128 128),(R Z7523 u19 19),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4781 u15 15) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1499 93),Z6214,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z7077,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3082,(R (R Z7696 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u76 Z613 76),(R Z5183 u78 78),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6490 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3378,(R (R Z7850 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z1126,(R Z5437 u22 22),Z1126,Z1126⟩,⟨(R u38 Z1967 38),(R (R Z6710 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2731,(R Z7398 u19 19),Z2731,Z2731⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4229 u15 15) u79 79),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1334,Z6010,Z1334,Z1334⟩,⟨(R u43 Z2214 43),(R Z6926 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2960,(R Z7559 u19 19),Z2960,Z2960⟩⟩,⟨⟨Z396,Z4894,Z396,Z396⟩,⟨Z1538,(R Z6278 u16 16),Z1538,Z1538⟩,⟨(R u45 Z2335 45),Z7156,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),Z7748,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z696,(R (R (R Z5219 u15 15) u22 22) u79 79),Z696,Z696⟩,⟨(R u43 Z1789 43),Z6548,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R (R Z7308 u16 16) u19 19),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3491⟩,⟨⟨Z1143,Z5643,Z1143,Z1143⟩,⟨Z2046,(R Z6764 u16 16),Z2046,Z2046⟩,⟨Z2787,Z7429,Z2787,Z2787⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1209 23),Z5782,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2066,(R Z6796 u19 19),Z2066,Z2066⟩,⟨(R Z2839 u87 87),Z7468,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4360 u22 22),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1356,Z6084,Z1356,Z1356⟩,⟨(R u43 Z2243 43),Z6996,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2990,(R (R Z7651 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z484,(R Z5121 u78 78),Z484,Z484⟩,⟨(R u93 Z1602 93),(R Z6356 u19 19),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7196,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3203,Z7789,Z3203,Z3203⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5279 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1874,Z6630,Z1874,Z1874⟩,⟨Z2645,(R Z7339 u16 16),Z2645,Z2645⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3981 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1253 u84 84),Z5853,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2099 u102 102),(R (R Z6828 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2866 u64 64),(R Z7502 u19 19),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z356,(R Z4764 u78 78),Z356,Z356⟩,⟨(R u20 Z1428 20),Z6152,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2299 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7674,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u76 Z596 76),(R Z5162 u78 78),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1659,Z6432,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z7242,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3261 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R Z5302 u15 15) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u109 Z1930 109),Z6678,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,(R Z7371 u16 16),Z2681,Z2681⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4193 u15 15) u22 22) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z5962,Z1316,Z1316⟩,⟨Z2197,Z6879,Z2197,Z2197⟩,⟨(R Z2892 u128 128),(R (R (R Z7530 u19 19) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z383,(R Z4812 u22 22),Z383,Z383⟩,⟨(R u93 Z1509 93),(R (R Z6230 u64 64) u128 128),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2323 109),Z7101,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z617 76),(R Z5188 u78 78),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u38 Z1748 38),Z6506,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u49 Z2526 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩,⟨⟨Z1131,(R Z5478 u22 22),Z1131,Z1131⟩,⟨Z2017,(R Z6717 u19 19),Z2017,Z2017⟩,⟨Z2762,(R Z7405 u19 19),Z2762,Z2762⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4234 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1338,Z6018,Z1338,Z1338⟩,⟨(R u43 Z2224 43),Z6941,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2968,(R (R (R Z7566 u19 19) u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z400,(R (R (R Z5060 u15 15) u78 78) u79 79),Z400,Z400⟩,⟨(R u93 Z1546 93),(R Z6294 u19 19),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u45 Z2339 45),Z7163,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7755,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z822 76),(R (R Z5238 u15 15) u79 79),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1827 107),Z6560,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2558 113),(R (R Z7312 u16 16) u19 19),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3522⟩,⟨⟨Z1147,Z5647,Z1147,Z1147⟩,⟨(R u38 Z2050 38),(R Z6768 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u23 Z2796 23),Z7435,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1219 20),Z5786,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2081,(R Z6802 u19 19),Z2081,Z2081⟩,⟨Z2844,Z7475,Z2844,Z2844⟩⟩,⟨⟨Z300,Z4596,Z300,Z300⟩,⟨(R u27 (R Z1381 u19 19) 27),Z6102,(R u27 (R Z1381 u19 19) 27),(R u27 (R Z1381 u19 19) 27)⟩,⟨(R u43 Z2248 43),Z7010,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2994,Z7655,Z2994,Z2994⟩⟩,⟨⟨Z495,(R Z5125 u78 78),Z495,Z495⟩,⟨Z1630,(R Z6372 u19 19),Z1630,Z1630⟩,⟨Z2483,(R Z7205 u19 19),Z2483,Z2483⟩,⟨(R Z3208 u128 128),(R (R Z7795 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R (R Z5283 u15 15) u79 79),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1878,(R (R Z6650 u64 64) u128 128),Z1878,Z1878⟩,⟨Z2659,(R Z7343 u16 16),Z2659,Z2659⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1287 93),Z5858,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2872,(R Z7507 u19 19),Z2872,Z2872⟩⟩,⟨⟨Z363,(R (R (R Z4769 u15 15) u22 22) u79 79),Z363,Z363⟩,⟨(R u76 Z1455 76),(R (R Z6168 u64 64) u128 128),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2310 45),Z7051,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3067,Z7679,Z3067,Z3067⟩⟩,⟨⟨(R u76 Z603 76),(R Z5174 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1672,Z6458,Z1672,Z1672⟩,⟨(R u113 Z2512 113),Z7251,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R (R Z7839 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z5306 u15 15) u79 79),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R u38 Z1950 38),(R (R Z6688 u64 64) u128 128),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2708 113),(R Z7388 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3682⟩⟩,⟨⟨⟨Z141,(R (R Z4202 u15 15) u79 79),Z141,Z141⟩,⟨Z1320,Z5980,Z1320,Z1320⟩,⟨Z2201,Z6889,Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z7543 u19 19),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z388,Z4859,Z388,Z388⟩,⟨(R u93 Z1515 93),(R Z6246 u16 16),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 Z2327 109),Z7113,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z676,(R Z5192 u78 78),Z676,Z676⟩,⟨Z1773,Z6528,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R Z7295 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3418⟩,⟨⟨Z1135,(R Z5500 u22 22),Z1135,Z1135⟩,⟨Z2025,(R Z6732 u16 16),Z2025,Z2025⟩,⟨Z2773,(R (R (R Z7410 u19 19) u64 64) u128 128),Z2773,Z2773⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4239 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,(R (R Z6028 u64 64) u128 128),Z1344,Z1344⟩,⟨(R u107 Z2229 107),(R Z6950 u19 19),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2975,(R (R Z7604 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z404,(R (R (R Z5067 u15 15) u78 78) u79 79),Z404,Z404⟩,⟨(R u93 Z1552 93),Z6310,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7172 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3165,Z7764,Z3165,Z3165⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5243 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,Z6574,Z1849,Z1849⟩,⟨(R u49 Z2587 49),(R (R Z7316 u16 16) u19 19),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3553⟩,⟨⟨(R u23 Z1156 23),Z5758,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2054,(R Z6774 u16 16),Z2054,Z2054⟩,⟨Z2815,Z7444,Z2815,Z2815⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1242,Z5798,Z1242,Z1242⟩,⟨Z2085,Z6818,Z2085,Z2085⟩,⟨Z2852,(R (R Z7482 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4695,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u27 Z1414 27),(R Z6114 u19 19),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2271 107),Z7022,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2998,(R (R Z7659 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z505,(R Z5151 u78 78),Z505,Z505⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6386 u19 19),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z7214 u19 19) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3232 u64 64),(R (R Z7811 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5294 u15 15) u79 79),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1884,Z6655,Z1884,Z1884⟩,⟨Z2668,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2668,Z2668⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4124 u15 15) u78 78) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1308,Z5868,Z1308,Z1308⟩,⟨Z2155,(R (R Z6855 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2879,(R Z7512 u19 19),Z2879,Z2879⟩⟩,⟨⟨Z372,(R (R Z4777 u15 15) u79 79),Z372,Z372⟩,⟨(R u93 Z1494 93),Z6186,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),(R Z7056 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3076,(R (R Z7686 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u76 Z608 76),(R Z5179 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1676 u128 128),Z6478,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2516 113),Z7260,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R Z7845 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨Z1122,(R (R Z5310 u15 15) u79 79),Z1122,Z1122⟩,⟨(R u38 Z1962 38),(R (R Z6700 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u113 Z2718 113),(R Z7392 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4218 u15 15) u79 79),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1324,Z5994,Z1324,Z1324⟩,⟨Z2205,(R Z6903 u19 19),Z2205,Z2205⟩,⟨Z2952,(R Z7552 u19 19),Z2952,Z2952⟩⟩,⟨⟨Z392,Z4884,Z392,Z392⟩,⟨Z1519,(R Z6258 u16 16),Z1519,Z1519⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7142,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R u45 Z3117 45),Z7739,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z5215 u15 15) u22 22) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1780 u102 102),Z6538,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2550 113),(R Z7302 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3455⟩,⟨⟨Z1139,Z5635,Z1139,Z1139⟩,⟨Z2038,(R (R Z6747 u64 64) u128 128),Z2038,Z2038⟩,⟨(R Z2783 u102 102),Z7423,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4245 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1348,Z6054,Z1348,Z1348⟩,⟨(R u107 Z2234 107),Z6966,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2982,(R (R Z7626 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5071 u15 15) u78 78) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1560,Z6332,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7178 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7775 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5268 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,Z6589,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R Z7327 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨(R u23 Z1164 23),Z5771,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R Z6779 u19 19),Z2058,Z2058⟩,⟨Z2821,(R (R Z7452 u64 64) u128 128),Z2821,Z2821⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29717 ok29717)
