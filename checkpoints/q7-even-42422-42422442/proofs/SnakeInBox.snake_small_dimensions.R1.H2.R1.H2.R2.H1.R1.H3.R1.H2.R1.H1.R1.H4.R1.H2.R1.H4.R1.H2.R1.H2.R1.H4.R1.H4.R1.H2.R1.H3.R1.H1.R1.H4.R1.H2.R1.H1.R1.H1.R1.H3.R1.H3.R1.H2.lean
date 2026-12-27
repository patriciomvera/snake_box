import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s36094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 8707718983484380266544) (lf 57349)) (node (lf 104464276209806) (lf 123156241842252) (lf 104464276209806) (lf 104464276209806)) (node (lf 1548349) (lf 864785694508711980) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 8781505939988143390732) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499207) (lf 3473761) (lf 1098992670904811580) (lf 110510650499207)) (node (lf 6789194545579406164104) (lf 837748700628860944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 927847081589702720) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 96768029491236) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892722831) (lf 1008895936393117712) (lf 13892722831) (lf 13892722831)) (node (lf 8707709974640019669132) (lf 7822257240352062128152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 1062977062656868435) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 107764756545596) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268893331) (lf 837764093187670060) (lf 10268893331) (lf 10268893331)) (node (lf 4093943829) (lf 954849988058906654) (lf 4093943829) (lf 4093943829)) (node (lf 1008921229322158224) (lf 8560145008904202862600) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17249034431) (lf 8560145024297365651492) (lf 17249034431) (lf 17249034431)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1099008063262523440) (lf 1597587)) (node (lf 125905692598437) (lf 6715299469142098378768) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 97866064740366) (lf 2056347) (lf 2056347))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 8781713133058793504830) (lf 7379454317793297612932)) (node (lf 12550758539) (lf 927820693310636048) (lf 12550758539) (lf 12550758539)) (node (lf 125908377182341) (lf 927851482454802504) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 104464745218086) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 900827138058944536) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583339) (lf 83570937397272) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947084) (lf 81372987424776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657385143260479568) (lf 17181474884) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 84122774184073) (lf 878307492667850806) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 774711502937882664) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206549) (lf 90169349013516) (lf 134705007206549) (lf 134705007206549)) (node (lf 3293443) (lf 7674692302657953431590) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 1153035865762168882) (lf 13221568645)) (node (lf 15503646887) (lf 7600770206279531741200) (lf 15503646887) (lf 15503646887)) (node (lf 12819325111) (lf 1008906378532192310) (lf 12819325111) (lf 12819325111)) (node (lf 12986944728738600517712) (lf 7231970431693979353102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 1153051260938453072) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 7822131139562495524888) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 14161362986) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 16375955498) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114910844559497) (lf 878304192522305566) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477613) (lf 6715389548831227346974) (lf 4362477613) (lf 4362477613)) (node (lf 936862535504150670) (lf 17180983304) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16443539668) (lf 6272640672762163413028) (lf 16443539668) (lf 16443539668))) (node (node (lf 1302683) (lf 102265520750650) (lf 1302683) (lf 1302683)) (node (lf 105565532897432) (lf 7600923341861002149928) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511432038938879508502) (lf 6272631652368769122316) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375377) (lf 1153019372550635562) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 134155989352552) (lf 10134610055)) (node (lf 128104447402149) (lf 7084324422609508073488) (lf 128104447402149) (lf 128104447402149)) (node (lf 175926223011888) (lf 8265042167208377647162) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990885) (lf 103364025614356) (lf 1990885) (lf 1990885))) (node (node (lf 11610988677) (lf 774708755769425936) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059277) (lf 774702703892070424) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311039013061) (lf 1071972721602969648) (lf 119311039013061) (lf 119311039013061)) (node (lf 15772246187) (lf 114361155321906) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704425491) (lf 878301994170105896) (lf 5704425491) (lf 5704425491)) (node (lf 106114751733905) (lf 837756397210255390) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436448841) (lf 8707610875103090622472) (lf 5436448841) (lf 5436448841)) (node (lf 2056315) (lf 8560081973902582349860) (lf 2056315) (lf 2056315))) (node (node (lf 103364428988556) (lf 954870336271843392) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550600218) (lf 7379517379178834346028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385241) (lf 8707655913298387664908) (lf 5973385241) (lf 5973385241)) (node (lf 3490079) (lf 7231925414389403238448) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1098986073029640240) (lf 1106053)) (node (lf 319523) (lf 954876383787122766) (lf 319523) (lf 319523)) (node (lf 4094124077) (lf 900814491527741484) (lf 4094124077) (lf 4094124077)) (node (lf 614427) (lf 1098992667683586060) (lf 614427) (lf 614427))) (node (node (lf 84122371432581) (lf 3162467) (lf 1099005865044541500) (lf 84122371432581)) (node (lf 8560118009301034107016) (lf 837748703581650960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 104464611000356) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671480967) (lf 79172890812432) (lf 10671480967) (lf 10671480967)) (node (lf 11879669903) (lf 864774696439644184) (lf 11879669903) (lf 11879669903)) (node (lf 13893197963) (lf 1071986467847127148) (lf 13893197963) (lf 13893197963)) (node (lf 1958119) (lf 130854501072956) (lf 1958119) (lf 1958119))) (node (node (lf 10671546515) (lf 900814494413422636) (lf 10671546515) (lf 10671546515)) (node (lf 1499191) (lf 927828392710619166) (lf 1499191) (lf 1499191)) (node (lf 942163) (lf 8707908112678497615880) (lf 942163) (lf 942163)) (node (lf 16846348527) (lf 1153035864822644772) (lf 16846348527) (lf 16846348527)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 846777896961278002) (lf 1409359877)) (node (lf 1026913085091496068) (lf 684626313297985552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576148511) (lf 864791189114060854) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 114358739402766) (lf 6510321741) (lf 6510321741))) (node (node (lf 2885787659) (lf 3449251) (lf 140753864474686) (lf 2885787659)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670170696942895236) (lf 954876376337989708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 130853024677926) (lf 15638257863) (lf 15638257863))) (node (node (lf 82209907429028706310520840) (lf 1008913529116033048) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16040386703) (lf 954846691940007960) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 93467615510536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1990771) (lf 16376266832) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 900827140072210486) (lf 119309428007049) (lf 119309428007049)) (node (lf 135801968418983) (lf 819747496258879528) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 97865930522636) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 8560226090190170095654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 855787295641944124) (lf 11074183301)) (node (lf 26940786663461) (lf 6346436645261274316816) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564859) (lf 8265096208204882935862) (lf 1564859) (lf 1564859)) (node (lf 1585320401457315920) (lf 1099005861957533710) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 684626310546522128) (lf 1099008067020619880) (lf 42334217707533)) (node (lf 33538124849165) (lf 6862945483724127797272) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 14161510460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 103365904662576) (lf 1925227) (lf 1925227))) (node (node (lf 936845489248256140) (lf 900827138461597726) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288670225) (lf 774706002426953758) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 828752500516749320) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 8560036937906308562980) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579283) (lf 1008908582051905594) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 900812289551695912) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 7231862344203410636812) (lf 1777815) (lf 1777815)) (node (lf 3522833) (lf 7674692304856976687146) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 140753327554668) (lf 13356032135)) (node (lf 128105521160359) (lf 8264916043329066860560) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389105) (lf 102262635069498) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 16375775252) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 878301992559493136) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304007577765) (lf 774702706844860440) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 127555697705043) (lf 119310502109321) (lf 119310502109321)) (node (lf 893005) (lf 16376021042) (lf 893005) (lf 893005))) (node (node (lf 10182981044251920580612) (lf 878307491728326696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7717969971) (lf 7379562407478526738462) (lf 7717969971) (lf 7717969971)) (node (lf 5436448785) (lf 828759097586614280) (lf 5436448785) (lf 5436448785)) (node (lf 2056435) (lf 6936777502612443775012) (lf 2056435) (lf 2056435))) (node (node (lf 990895282450497676) (lf 107215269593152) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103916399648939) (lf 819749698234925100) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901705) (lf 1098976175008923660) (lf 8120901705) (lf 8120901705)) (node (lf 3227941) (lf 1044936280431722544) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8781587024572645507120) (lf 1597573)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 532541) (lf 8265069181109560524844) (lf 532541) (lf 532541)) (node (lf 1810635) (lf 1099008060846604300) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370117) (lf 3342691) (lf 1153051259596275772) (lf 110511187370117)) (node (lf 10994736873683535806474) (lf 7822284257551779889168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 55530505183301) (lf 954868682172563520) (lf 55530505183301) (lf 55530505183301)) (node (lf 16443613413) (lf 129753378816036) (lf 16443613413) (lf 16443613413))) (node (node (lf 7600770206283894702214) (lf 774708756306296856) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 864774699392434200) (lf 16040468647) (lf 16040468647)) (node (lf 42336231399437) (lf 76974940848136) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976881) (lf 127556100358206) (lf 7449976881) (lf 7449976881))) (node (node (lf 12282159239) (lf 954857689941966892) (lf 12282159239) (lf 12282159239)) (node (lf 11437512784544503578646) (lf 6715389554328785485864) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990867) (lf 1099008060578168840) (lf 1990867) (lf 1990867)) (node (lf 140753999085758) (lf 140753864261668) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 7010609522600271380530) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 684626316250775568) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 106115691405471) (lf 864791192066850870) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 17181032462) (lf 761933) (lf 761933))) (node (node (lf 10403029131) (lf 3187075) (lf 1099008064604700740) (lf 10403029131)) (node (lf 33538124898341) (lf 6198817661073102192664) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 116556286296140) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 97867943788586) (lf 1908841) (lf 1908841))) (node (node (lf 79724190736521) (lf 107212585238552) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071953479747289230) (lf 6862945487022662680606) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858300615) (lf 103363220307976) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662515) (lf 16376463464) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 954870335600754742) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 7084387486198430908456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974937) (lf 107761535320076) (lf 974937) (lf 974937)) (node (lf 3227913) (lf 1153051258119880742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3490125) (lf 134153036562492) (lf 1105927)) (node (lf 57727649128487) (lf 7379454313390888255504) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819292319) (lf 864793388137316410) (lf 12819292319) (lf 12819292319)) (node (lf 123709823844560) (lf 1153051256509267982) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9887797121270128132100) (lf 711647908310794256) (lf 1153052362329145452) (lf 9887797121270128132100)) (node (lf 90673421238059478307602444) (lf 7600815246673852039192) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 15839420524) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 127555160834096) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 1008893184392323102) (lf 3422724115) (lf 3422724115)) (node (lf 12953460909) (lf 7084369466302363254814) (lf 12953460909) (lf 12953460909)) (node (lf 44535523155985) (lf 8560027915313891016712) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 6936741473815424745508) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 900825483422728227) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 954855485617045544) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 1153011673955860492) (lf 2023623) (lf 2023623)) (node (lf 3424537) (lf 8707718980185845383210) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3490135) (lf 8707718990081450033212) (lf 22541666230281)) (node (lf 128104984289445) (lf 7379517363785671557136) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728441) (lf 8265096210403906191418) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 134152767832084) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365067) (lf 864780748316999696) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 819738700165857304) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 1044951124778221630) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 13154844740) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295441557) (lf 107213658619944) (lf 14295441557) (lf 14295441557)) (node (lf 837769598262853778) (lf 8265006123018195828766) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223377) (lf 8560081958509419560968) (lf 6510223377) (lf 6510223377)) (node (lf 16846250171) (lf 134152767963172) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960965571011592206) (lf 954873083104755784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393259) (lf 7822257251347178405932) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 7231970430594467725324) (lf 14564368585) (lf 14564368585)) (node (lf 3211559) (lf 7231970450385677025328) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8781695110963702595632) (lf 1597575)) (node (lf 3020234789) (lf 123158389522528) (lf 3020234789) (lf 3020234789)) (node (lf 12953559227) (lf 1008900882584829996) (lf 12953559227) (lf 12953559227)) (node (lf 2056403) (lf 1098959682468478990) (lf 2056403) (lf 2056403))) (node (node (lf 110512261243017) (lf 3457393) (lf 1153035866567475262) (lf 110512261243017)) (node (lf 11611234443) (lf 7600959357463881646096) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 1008916274136842312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 96768163708966) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 837759151089598488) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819194023) (lf 900803496411463704) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 1152998479547695112) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315726417) (lf 17181425726) (lf 7315726417) (lf 7315726417))) (node (node (lf 1261056275853262868) (lf 94568939716652) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 101717107957927) (lf 774711499985092648) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 6051171644292049518604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3162371) (lf 1153018272770555942) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 8707718984583891894322) (lf 4630814725)) (node (lf 11342766215) (lf 6862900443329807499280) (lf 11342766215) (lf 11342766215)) (node (lf 12953575607) (lf 8265042165009354391606) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 6936723447322287325198) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3416479) (lf 8781695128555888640080) (lf 11476787339)) (node (lf 59927477723179) (lf 7084261376612771282968) (lf 59927477723179) (lf 59927477723179)) (node (lf 8486430125394151096454) (lf 1008922872817385556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047028777) (lf 114360618450986) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559503) (lf 878296495940796446) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450033) (lf 7600815249972386922526) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 127552476479496) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443654372) (lf 17181802604) (lf 16443654372) (lf 16443654372))) (node (node (lf 2080595987) (lf 864793393975787578) (lf 2080595987) (lf 2080595987)) (node (lf 101717107875993) (lf 8264979106917989695528) (lf 101717107875993) (lf 101717107875993)) (node (lf 679959) (lf 130851279847436) (lf 679959) (lf 679959)) (node (lf 3244301) (lf 1098975077510545450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 134153573433412) (lf 9597689991)) (node (lf 57727112224777) (lf 8264898028930557345808) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702576) (lf 864793391090106426) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 93468420816916) (lf 876647) (lf 876647))) (node (node (lf 11610988683) (lf 756683904920084496) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577771) (lf 6715389545532692463640) (lf 130304007577771) (lf 130304007577771)) (node (lf 110514274869385) (lf 846773493344731184) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 17181311024) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 89620801847326) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 8264961087021922041886) (lf 12953460881) (lf 12953460881)) (node (lf 6510223439) (lf 6494001586253917896712) (lf 6510223439) (lf 6510223439)) (node (lf 206716307161192) (lf 1153014974101405732) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12684796045) (lf 105564055633984) (lf 12684796045) (lf 12684796045)) (node (lf 67623924949035) (lf 954855488033030184) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777753) (lf 6936741460621285212172) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 1099008062859870250) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 8707746011679214305340) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 8264961079325340647440) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231151800) (lf 7600959383852160712768) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 1099008061383475220) (lf 1597603) (lf 1597603))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 9731956871) (lf 9731956871)) (node (lf 6936768500368374268044) (lf 7084387477402337886232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 936856480203276356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906717868) (lf 15973417070) (lf 15906717868) (lf 15906717868))) (node (node (lf 1237015) (lf 107213658980392) (lf 1237015) (lf 1237015)) (node (lf 8929061901273685835922) (lf 7822320294045380313118) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 7231970428395444469768) (lf 123709085524113) (lf 123709085524113)) (node (lf 1711434935858593852) (lf 8560136017098110894116) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 86441664369572064459407374) (lf 109964249989192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 864785691555921964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8781496932788888633356) (lf 14564270233) (lf 14564270233)) (node (lf 3162411) (lf 8781496952580097933360) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 8781505959779352690736) (lf 90117)) (node (lf 104464276177038) (lf 123158389325900) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575931) (lf 900814488574951468) (lf 4362575931) (lf 4362575931)) (node (lf 761883) (lf 1098982772078788620) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 3490145) (lf 1153035866433257532) (lf 92919001325703)) (node (lf 8560118009301034123428) (lf 7600896307069098344464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 954868679756578880) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 97867541135396) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671480971) (lf 1008885487811190800) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488437388) (lf 8264979098121896673304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302231115) (lf 1062977069569114216) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 114361826410556) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671562903) (lf 878304193461829676) (lf 10671562903) (lf 10671562903)) (node (lf 169328817618980) (lf 1008893184392658974) (lf 169328817618980) (lf 169328817618980)) (node (lf 123159329702032) (lf 1153029265873731592) (lf 123159329702032) (lf 123159329702032)) (node (lf 17249001711) (lf 8781532974780047196196) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 7158066364012550996100) (lf 3244351) (lf 1153051258790969392) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 6862873421732043227152) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738356244535) (lf 8264979114614571089974) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 12349194254) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7379454317793767399558) (lf 3375481) (lf 1099008064202047550) (lf 7379454317793767399558)) (node (lf 15772115115) (lf 954842291477512208) (lf 15772115115) (lf 15772115115)) (node (lf 1026937276696404162) (lf 8265096218100487585864) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 114360350015526) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 107212584878104) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040419471) (lf 7822347312344609701912) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 1153002877594271752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657385143260282928) (lf 127557308317776) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 101715094462601) (lf 900819985864507427) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 6863008542915004121128) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 91268860657676) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 8560136018197622521894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 1099008063396741170) (lf 10000375941)) (node (lf 15503515783) (lf 7822131135164449013776) (lf 15503515783) (lf 15503515783)) (node (lf 105015911309471) (lf 100063611813942) (lf 105015911309471) (lf 105015911309471)) (node (lf 12986944728738600517712) (lf 7674692289463813898254) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155085) (lf 3383707) (lf 1153052360450097232) (lf 1155085)) (node (lf 33538393350157) (lf 8264852997332330070040) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729796874309) (lf 14161412144) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 17181261866) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 792713258540826760) (lf 864780749256523806) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288702993) (lf 6862963501421172195358) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656526) (lf 6125057697579801018376) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023543) (lf 6494001601647080685604) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 107214866579514) (lf 1269907) (lf 1269907)) (node (lf 101717040758936) (lf 7822284270745919422504) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777875) (lf 6493992581253686394892) (lf 1777875) (lf 1777875)) (node (lf 3408145) (lf 846777896424407082) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 140753059119208) (lf 11208351879)) (node (lf 97318121824393) (lf 7379472327789397770256) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691421881) (lf 900822188109135930) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876163) (lf 114359142055956) (lf 1876163) (lf 1876163))) (node (node (lf 774698310208405636) (lf 878296495001272336) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 7600833261072361553944) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 134154580000816) (lf 128107132035269) (lf 128107132035269)) (node (lf 1941613) (lf 127555295051826) (lf 1941613) (lf 1941613))) (node (node (lf 46730922074117) (lf 837761893560287267) (lf 46730922074117) (lf 46730922074117)) (node (lf 864788446778294416) (lf 7822257243650597011486) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 8781397851398063046664) (lf 44535388905489) (lf 44535388905489)) (node (lf 1007731) (lf 8707655926492527198244) (lf 1007731) (lf 1007731))) (node (node (lf 120956615032972) (lf 1008911880586788928) (lf 120956615032972) (lf 120956615032972)) (node (lf 94905178115550791936065562) (lf 819749695282135084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288969) (lf 8781442889593360089100) (lf 6510288969) (lf 6510288969)) (node (lf 3522847) (lf 1098976177424842800) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1153029268558086192) (lf 1138821)) (node (lf 352291) (lf 1008919579315667022) (lf 352291) (lf 352291)) (node (lf 499771) (lf 954857684640301100) (lf 499771) (lf 499771)) (node (lf 1007643) (lf 1153035863212032012) (lf 1007643) (lf 1007643))) (node (node (lf 92918464454789) (lf 3195235) (lf 1153049060572987452) (lf 92918464454789)) (node (lf 1400875) (lf 7379562399781945344016) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 107763145932836) (lf 16443580645) (lf 16443580645))) (node (node (lf 113810124955783) (lf 107212048367632) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040468651) (lf 7600923333064909127704) (lf 16040468651) (lf 16040468651)) (node (lf 1053955576127045770) (lf 134156258009196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958095) (lf 16376102972) (lf 1958095) (lf 1958095))) (node (node (lf 12282159251) (lf 94568939356204) (lf 12282159251) (lf 12282159251)) (node (lf 34638307680295) (lf 8265096195010743402526) (lf 34638307680295) (lf 34638307680295)) (node (lf 679955) (lf 8781695088973470040072) (lf 679955) (lf 679955)) (node (lf 140754267586798) (lf 8781695104366632828964) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1062950679075455026) (lf 2483101701)) (node (lf 1026915284114751620) (lf 7600743184681767469072) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1432179320012849182) (lf 7600923349557583544374) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 794717) (lf 129751902421006) (lf 794717) (lf 794717))) (node (node (lf 2885804043) (lf 3473785) (lf 1153035866970128452) (lf 2885804043)) (node (lf 33538393350187) (lf 8265096187314162008080) (lf 33538393350187) (lf 33538393350187)) (node (lf 1026937276495052932) (lf 1008919572671742028) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 16375922726) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605750796) (lf 83570937061400) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16040583311) (lf 1008889887468552216) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 96766150443016) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13651140118578511626290) (lf 17181573200) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 828746454143238280) (lf 100066497495094) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 7822239234749645635624) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 12349177868) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 1153035864956862502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 882808893406216252) (lf 13221666949)) (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325087) (lf 954863184614424630) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474257) (lf 1153049057485979662) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9887652990688889487364) (lf 734170311808974864) (lf 1153051262549065832) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 7084306412609045069848) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874249) (lf 13154017348) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 104465416306736) (lf 7449976939) (lf 7449976939))) (node (node (lf 936845489248256136) (lf 107212987531294) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362477585) (lf 8264916051025648255006) (lf 4362477585) (lf 4362477585)) (node (lf 44535523156041) (lf 6936714436824497684488) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896951) (lf 8781397866791225835556) (lf 7986896951) (lf 7986896951))) (node (node (lf 10671579275) (lf 1008913531397734458) (lf 10671579275) (lf 10671579275)) (node (lf 34638710399027) (lf 7600959370658021179432) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 8560027917512914272268) (lf 1728711) (lf 1728711)) (node (lf 3195157) (lf 8707709972986590625834) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3539285) (lf 134156392005742) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 774698308798349328) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197744825) (lf 7822347331036307374138) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 17181081620) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794827) (lf 837759150552727568) (lf 43432789794827) (lf 43432789794827)) (node (lf 103915728511117) (lf 6863008534118911098904) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 16376070227) (lf 128106595131529) (lf 128106595131529)) (node (lf 892973) (lf 17181327410) (lf 892973) (lf 892973))) (node (node (lf 10268876947) (lf 900812289282998307) (lf 10268876947) (lf 10268876947)) (node (lf 102816619585683) (lf 864777994974527518) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 6936768480020026228744) (lf 6510223433) (lf 6510223433)) (node (lf 2056427) (lf 1098976176619536420) (lf 2056427) (lf 2056427))) (node (node (lf 120958896734348) (lf 109964249628744) (lf 120958896734348) (lf 120958896734348)) (node (lf 103916399648923) (lf 7084387488397454164012) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 846777894411141132) (lf 5973286937) (lf 5973286937)) (node (lf 3309861) (lf 1062950678941237296) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 1098992670099505200) (lf 1138823)) (node (lf 1400995) (lf 116559172272212) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 927836089292013612) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 1153051256375050252) (lf 2056413) (lf 2056413))) (node (node (lf 92919001391241) (lf 3375473) (lf 1099009163579473980) (lf 92919001391241)) (node (lf 90068884532266470469812234) (lf 8265006115321614434320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336097181701) (lf 1008911877701107776) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676933) (lf 130852890460196) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 878296495538143256) (lf 1187857) (lf 1187857)) (node (lf 12819243151) (lf 900803493458673688) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162629) (lf 6051162634893771505672) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944145) (lf 129755123646526) (lf 7449944145) (lf 7449944145))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 6862963506918730334248) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728659) (lf 1153051256106614792) (lf 1728659) (lf 1728659)) (node (lf 137455464202430) (lf 6567806593440074252326) (lf 137455464202430) (lf 137455464202430)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8707709977384637136946) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 6198817656675055681552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575611) (lf 900819986133090358) (lf 12953575611) (lf 12953575611)) (node (lf 15101305045) (lf 6125057700878335901710) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3219847) (lf 1153051260133146692) (lf 11476770955)) (node (lf 24741897609229) (lf 6346391613663047041048) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 8265096221399022469198) (lf 15503794375) (lf 15503794375)) (node (lf 8121032805) (lf 12349423658) (lf 8121032805) (lf 8121032805))) (node (node (lf 97316511015053) (lf 774706000279396382) (lf 97316511015053) (lf 97316511015053)) (node (lf 1071961176731369614) (lf 7084306415907579953182) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967755) (lf 104462731952136) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 17181769832) (lf 16577880243) (lf 16577880243))) (node (node (lf 972878684850667656) (lf 1008906383028650038) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653868811560468630) (lf 7379535391378320605224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729111) (lf 114358605185036) (lf 729111) (lf 729111)) (node (lf 3293449) (lf 828759099868315690) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 140750106329148) (lf 1006706695)) (node (lf 57727112241161) (lf 756683907336044560) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564831) (lf 7600923351756606799930) (lf 1564831) (lf 1564831)) (node (lf 140752589652184) (lf 140753864081422) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9887797121270329483268) (lf 734173610343907344) (lf 140753864851564) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 7822176175558769311768) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135754527527676485861384) (lf 1999059) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040960235) (lf 129754184122416) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 1008895937332641822) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 8781388844198808289288) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 8560054952304818077732) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 900825489529700416) (lf 10403094669) (lf 10403094669)) (node (lf 33539064487963) (lf 1008898681950797864) (lf 33539064487963) (lf 33539064487963)) (node (lf 1630359) (lf 6936723446222775697420) (lf 1630359) (lf 1630359)) (node (lf 3473689) (lf 1153025969620500522) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 1153025970828460092) (lf 40133852274697)) (node (lf 101716168319113) (lf 819734302119346192) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728433) (lf 954865383637680186) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 140749837598740) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 9731956875) (lf 9731956875)) (node (lf 130304812884133) (lf 7822239225953552613400) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 1062953972912513086) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906717924) (lf 13960151120) (lf 15906717924) (lf 15906717924))) (node (node (lf 117108257235077) (lf 927848736896958504) (lf 117108257235077) (lf 117108257235077)) (node (lf 1089973376620322978) (lf 864777997927317534) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573321) (lf 1153018270757289992) (lf 123709085573321) (lf 123709085573321)) (node (lf 208915397443676) (lf 140749837729828) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10551960982613777399830) (lf 954873085252239432) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001260109995) (lf 8264979109117012951084) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 7674692288364302270476) (lf 14564368537) (lf 14564368537)) (node (lf 3227943) (lf 7674692308155511570480) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 1099005864239235120) (lf 1204363)) (node (lf 2751766533) (lf 5829855753602429288464) (lf 2751766533) (lf 2751766533)) (node (lf 12685107373) (lf 7084387493895012302902) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 90169483231246) (lf 1728667) (lf 1728667))) (node (node (lf 6198790635083801870468) (lf 3482023) (lf 8707908142365311565886) (lf 6198790635083801870468)) (node (lf 15772000427) (lf 7822320286348798918672) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 109959216463944) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 97867675353126) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 878304192119652376) (lf 26939175854089) (lf 26939175854089)) (node (lf 11476983951) (lf 927825091357147160) (lf 11476983951) (lf 11476983951)) (node (lf 100344827939109294114947140) (lf 78074452492296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315726385) (lf 114362363281476) (lf 7315726385) (lf 7315726385))) (node (node (lf 10330573011789929414664) (lf 107213927415852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 7600833269868454576168) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544200349672429731860) (lf 6936615359831718608908) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3195139) (lf 1098976176753754150) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 1098982774628925490) (lf 9463472261)) (node (lf 15503532199) (lf 7084261372214724771856) (lf 15503532199) (lf 15503532199)) (node (lf 12953575583) (lf 900819989085880374) (lf 12953575583) (lf 12953575583)) (node (lf 778319) (lf 6936768483318561112078) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3441021) (lf 1153049061915164752) (lf 13624270987)) (node (lf 59926403964941) (lf 7379409281792660979736) (lf 59926403964941) (lf 59926403964941)) (node (lf 1646665) (lf 14161182740) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 127554758180906) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605737) (lf 7822176178857304195102) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405666967695) (lf 129751499767816) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443654356) (lf 16376512622) (lf 16443654356) (lf 16443654356))) (node (node (lf 2080595979) (lf 878307492936286266) (lf 2080595979) (lf 2080595979)) (node (lf 106115288604825) (lf 837761897721184296) (lf 106115288604825) (lf 106115288604825)) (node (lf 974919) (lf 16375709708) (lf 974919) (lf 974919)) (node (lf 3293453) (lf 1153018273038991402) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 1062963873617641552) (lf 10134560903)) (node (lf 57727649128457) (lf 756683910288834576) (lf 57727649128457) (lf 57727649128457)) (node (lf 175926223028284) (lf 900822185156345914) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 96766955749396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940485) (lf 756694357259911184) (lf 9731940485) (lf 9731940485)) (node (lf 103915460059301) (lf 6862963498122637312024) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107132035271) (lf 1044951123838697520) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 12349489202) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013756563) (lf 107212987891742) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 819742001653530654) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 6936723444023752441864) (lf 53331750412305) (lf 53331750412305)) (node (lf 206716307161176) (lf 828759099465662500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14832279693) (lf 107215269232704) (lf 14832279693) (lf 14832279693)) (node (lf 94902964506261946789871642) (lf 1008898683561574440) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 8707628891700623392780) (lf 6510288981) (lf 6510288981)) (node (lf 3408159) (lf 1153051258388316202) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 8560226102284798001212) (lf 79791760605869319544422404)) (node (lf 128105521225897) (lf 819734305072136208) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231151792) (lf 7822320312737077985344) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 140753864130580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431687) (lf 79169938022416) (lf 113809185431687) (lf 113809185431687)) (node (lf 8707709976289488486564) (lf 7379535382582227583000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 1062965524495695952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233580) (lf 1999032) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 2080579607) (lf 878301994438541356) (lf 2080579607) (lf 2080579607)) (node (lf 4094058533) (lf 8265042151815214858270) (lf 4094058533) (lf 4094058533)) (node (lf 123159329751240) (lf 7674692286165279014920) (lf 123159329751240) (lf 123159329751240)) (node (lf 1711434935858593852) (lf 8707709969688055742500) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 105014032031887) (lf 113262784528460) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 7600923344060025405484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778333) (lf 7674701295563557027852) (lf 778333) (lf 778333)) (node (lf 3195179) (lf 1098981674983063600) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90119) (lf 3457325) (lf 7674728336952530599984) (lf 90119)) (node (lf 855771350710796430) (lf 10939727948) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738222026797) (lf 7822320301741961707564) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007699) (lf 1098986070613721100) (lf 1007699) (lf 1007699))) (node (node (lf 110511187370119) (lf 3514795) (lf 8707908141265799938108) (lf 110511187370119)) (node (lf 8560081976655523119240) (lf 7822257235954015617040) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 1008911876090331200) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 12349374500) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879669927) (lf 837753101628162072) (lf 11879669927) (lf 11879669927)) (node (lf 7181279307) (lf 1071984268823871592) (lf 7181279307) (lf 7181279307)) (node (lf 1958123) (lf 127555966140476) (lf 1958123) (lf 1958123))) (node (node (lf 10268893319) (lf 864785697394393132) (lf 10268893319) (lf 10268893319)) (node (lf 169328817618964) (lf 86869472280606) (lf 169328817618964) (lf 169328817618964)) (node (lf 696403) (lf 8560226073697495678984) (lf 696403) (lf 696403)) (node (lf 17249001663) (lf 8560226089090658467876) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1153052358302613552) (lf 1089541)) (node (lf 1026915284316102818) (lf 7084234350616960499728) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356244511) (lf 837769594302578742) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 103363622961166) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399556) (lf 3408249) (lf 1153051259730493502) (lf 7379454317793767399556)) (node (lf 8633913990596238000266) (lf 1008885487811264528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 954873085387358340) (lf 954873080219074632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463))) (node (node (lf 44533509398541) (lf 927848735823216664) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819161231) (lf 927825094175735832) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823)) (node (lf 1657385142991847472) (lf 129756331606096) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094446217) (lf 900819991971561526) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 7084369471799921393704) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 93467883945996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 8707709970787567370278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 1153051258925187122) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 8264852992934283558928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819325111) (lf 8265069186607118663734) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348696) (lf 8560136005003482988558) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42332338626571) (lf 89619861889040) (lf 140753864622160) (lf 42332338626571)) (node (lf 59927477755949) (lf 711652312061558808) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120437257) (lf 14161428530) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541313192) (lf 97868346441776) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 936828446616682632) (lf 878307491057238046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416572945) (lf 7084324430306089467934) (lf 35737416572945) (lf 35737416572945)) (node (lf 1071971074416623758) (lf 6272631650169745866760) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147507) (lf 6936723459416915230756) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269899) (lf 927848738104918074) (lf 1269899) (lf 1269899)) (node (lf 864792845495894168) (lf 8265006128515753967656) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1777863) (lf 828752500785184780) (lf 1777863) (lf 1777863)) (node (lf 3457297) (lf 1062950678538584106) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 1071986466035187820) (lf 13355835527)) (node (lf 128104984289447) (lf 774698305845559312) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691421873) (lf 954865381221695546) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876131) (lf 129752305074196) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 7822194189957278826520) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 103366441721916) (lf 114912455598217) (lf 114912455598217)) (node (lf 893029) (lf 129754318340146) (lf 893029) (lf 893029))) (node (node (lf 5704458261) (lf 837761900606865448) (lf 5704458261) (lf 5704458261)) (node (lf 1466419) (lf 8264979101420431556638) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 8560054936911655288840) (lf 6510223437) (lf 6510223437)) (node (lf 1007723) (lf 1098975077107892260) (lf 1007723) (lf 1007723))) (node (node (lf 120958896783508) (lf 1008913531800387648) (lf 120958896783508) (lf 120958896783508)) (node (lf 105016045559987) (lf 7822239236948668891180) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120967257) (lf 1153018271025725452) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 1153019372953288752) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8560226095687728234544) (lf 1204357)) (node (lf 417827) (lf 113262784872526) (lf 417827) (lf 417827)) (node (lf 4094124077) (lf 1008900880974053420) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608356753915930) (lf 1153049057351761932) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110510650499205) (lf 3228003) (lf 8781713131959281877052) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 864770298393133072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1613893) (lf 927847084408291392) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477))) (node (node (lf 13892706439) (lf 878288798956634136) (lf 13892706439) (lf 13892706439)) (node (lf 12819243175) (lf 7822284261949826400280) (lf 12819243175) (lf 12819243175)) (node (lf 44535388921925) (lf 17181868115) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976937) (lf 17181409340) (lf 7449976937) (lf 7449976937))) (node (node (lf 10671546503) (lf 107213927055404) (lf 10671546503) (lf 10671546503)) (node (lf 11437260579116744491030) (lf 954849990474891294) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1745107) (lf 1099005861554880520) (lf 1745107) (lf 1745107)) (node (lf 140754267586750) (lf 1099008062457217060) (lf 140754267586750) (lf 140754267586750)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 134152768077874) (lf 4630585349)) (node (lf 1368103) (lf 7822104113566684741648) (lf 1368103) (lf 1368103)) (node (lf 106115691405495) (lf 7822284278442500816950) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 130851414065166) (lf 6241820749) (lf 6241820749))) (node (node (lf 5033287691) (lf 3506553) (lf 8707908145663846449220) (lf 5033287691)) (node (lf 26941055131661) (lf 954842293893496848) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 113257751363660) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 17181229094) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605750792) (lf 89620399194136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 855780697633505422) (lf 6346436652957855711262) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 97865662087176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 129757942218856) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 107214598144054) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729171) (lf 103363488743436) (lf 729171) (lf 729171)) (node (lf 3178761) (lf 8781695105466144456742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 1044938479991849020) (lf 13221798021)) (node (lf 57727112241189) (lf 6862945479326081286160) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819292319) (lf 1008906380142968886) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 8781713106670514438158) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9887797105876965343236) (lf 684626312694005776) (lf 1153052362060709992) (lf 9887797105876965343236)) (node (lf 59926403915789) (lf 7379454317788934766616) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 14161674320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742795) (lf 107763951239216) (lf 7315742795) (lf 7315742795))) (node (node (lf 936845489248239752) (lf 927848736225869854) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11215908654132547092496) (lf 774706005379743774) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 7010501413119470108680) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 6494019616045590200356) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550660251) (lf 102265521111098) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399019) (lf 7822320299542938452008) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 8707601870102859120652) (lf 2023635) (lf 2023635)) (node (lf 3375385) (lf 1098981674580410410) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3359063) (lf 140753461772398) (lf 1122313)) (node (lf 101716705222821) (lf 6863008529720864587792) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197744817) (lf 8265069188806141919290) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892515) (lf 1098975076034150420) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794823) (lf 837748700024881168) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304812916909) (lf 7084369463003828371480) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668971721) (lf 855787288863948860) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 12617973820) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408787) (lf 900812289283219496) (lf 14295408787) (lf 14295408787)) (node (lf 133603213631667) (lf 7600923336363444011038) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750363153) (lf 7231916385199915925512) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 1044936279626416164) (lf 2056379) (lf 2056379))) (node (node (lf 1302559) (lf 927851485340483656) (lf 1302559) (lf 1302559)) (node (lf 138001394393267) (lf 7379535393577343860780) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901657) (lf 1062950676525318156) (lf 8120901657) (lf 8120901657)) (node (lf 3326245) (lf 134152768061488) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1153035865627951152) (lf 1204359)) (node (lf 1466531) (lf 116561319755860) (lf 1466531) (lf 1466531)) (node (lf 499757) (lf 8265096202707324796972) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 140753864065036) (lf 1810587) (lf 1810587))) (node (node (lf 110511187435657) (lf 3408241) (lf 140753864458300) (lf 110511187435657)) (node (lf 10994736881380117200906) (lf 864770301345923088) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 97926681079912863791333380) (lf 927851479636213832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 16375906340) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 819744752580083736) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583345) (lf 7600959361861928157208) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 7010393326728413020168) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944113) (lf 130854635290686) (lf 7449944113) (lf 7449944113))) (node (node (lf 1261021641035644936) (lf 1008900885470511148) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 7084324435803647606824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1744981) (lf 140753864032264) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 8560054953404329705510) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 1098981675117281330) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 6346391609265000529936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575607) (lf 7600959378354602573878) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 7231862345302922264590) (lf 1843421) (lf 1843421))) (node (node (lf 13624254603) (lf 3375485) (lf 140753864523844) (lf 13624254603)) (node (lf 59926403964965) (lf 6715326495137909162008) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 954876378753957966) (lf 13490512007) (lf 13490512007)) (node (lf 8121032777) (lf 103365502009386) (lf 8121032777) (lf 8121032777))) (node (node (lf 97316511015049) (lf 774708756708950046) (lf 97316511015049) (lf 97316511015049)) (node (lf 1071961176731336846) (lf 7379454321087469649950) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858300559) (lf 107761266884616) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 130857722298476) (lf 16846315699) (lf 16846315699))) (node (node (lf 972878684850651272) (lf 1008913531129298998) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719529) (lf 837761894768394280) (lf 106115288719529) (lf 106115288719529)) (node (lf 680007) (lf 127552744914956) (lf 680007) (lf 680007)) (node (lf 3178765) (lf 6936768498711723900970) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 1062953978012991550) (lf 2617319431)) (node (lf 26940786647049) (lf 7600815242275805528080) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 90169885884436) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731940491) (lf 711647910458277904) (lf 140753864867950) (lf 9731940491)) (node (lf 103915728511147) (lf 8264898033328603856920) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455614661) (lf 2097363) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 130853695766576) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 1008893184392585246) (lf 10403094675) (lf 10403094675)) (node (lf 12953460905) (lf 819741998700740638) (lf 12953460905) (lf 12953460905)) (node (lf 5436465225) (lf 1153011673687425032) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 8707628904894762926116) (lf 2023607) (lf 2023607))) (node (node (lf 12684845205) (lf 900825483422752832) (lf 12684845205) (lf 12684845205)) (node (lf 34638576115755) (lf 7822347321140702724136) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 6494019602851450667020) (lf 2023575) (lf 2023575)) (node (lf 3490073) (lf 1153035865225297962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 7674728343549600366652) (lf 40134926016521)) (node (lf 128105521160357) (lf 7600878292670588829712) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197695665) (lf 1008908579166224442) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 1098981673104015380) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431691) (lf 878307490117713936) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 8264961083723387158552) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 1062965523287736382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 15570763880) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 1089971177395601554) (lf 900806791993557022) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 846777894142705672) (lf 114912858284177) (lf 114912858284177)) (node (lf 208915397443644) (lf 7010609514903689986084) (lf 208915397443644) (lf 208915397443644))) (node (node (lf 10551960982613777399822) (lf 1008916280780783688) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7010609527555859234970) (lf 837764096744439852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 8560136003903971360780) (lf 15101272265) (lf 15101272265)) (node (lf 3309863) (lf 8560136023695180660784) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3440955) (lf 1153049059767681072) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 6198790635077291409424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 7379535399074901999670) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 93468018163726) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3506545) (lf 8781695118660283990078) (lf 7379382255801213173892)) (node (lf 102815948431499) (lf 8265042144118633463824) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111478853765) (lf 7822347338732888768584) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 12349390886) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898505) (lf 864780748853870616) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040419495) (lf 954846689524023320) (lf 16040419495) (lf 16040419495)) (node (lf 100344237589254090412032012) (lf 6051171642093026263048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315529777) (lf 129755526299716) (lf 7315529777) (lf 7315529777))) (node (node (lf 1261056275853262856) (lf 837769597188259894) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135802102669491) (lf 7822194198753371848744) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307415701) (lf 7010402336126691033100) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 846777896155971622) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 1153025970157371442) (lf 10000343173)) (node (lf 100616656707719) (lf 7379409277394614468624) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 927841584031563830) (lf 1581247) (lf 1581247)) (node (lf 778271) (lf 1098976175143141390) (lf 778271) (lf 778271))) (node (node (lf 11476885643) (lf 3473789) (lf 8781713142954398154832) (lf 11476885643)) (node (lf 33538393350181) (lf 711652309108768792) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 14161313828) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 129753781469226) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 878301993499017246) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288703017) (lf 8264898036627138740254) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 130851011411976) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706416615636) (lf 17181818990) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959676955) (lf 900822190994817082) (lf 3959676955) (lf 3959676955)) (node (lf 864792845495894168) (lf 7379562412976084877352) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 581655) (lf 17181016076) (lf 581655) (lf 581655)) (node (lf 3326221) (lf 6936777505910978658346) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 140751448506448) (lf 11208302727)) (node (lf 97318121824421) (lf 6715389541134645952528) (lf 97318121824421) (lf 97318121824421)) (node (lf 1441187619047702576) (lf 7600959380553625829434) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 756683906732064784) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 7084324427007554584600) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 1062946276331118640) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 103366038880306) (lf 16040943819) (lf 16040943819))) (node (node (lf 7748434236364146507923) (lf 774711505823563816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390276241) (lf 7084387480700872769566) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465169) (lf 7010510420318724866056) (lf 5436465169) (lf 5436465169)) (node (lf 1693419988264484952) (lf 6936768495413189017636) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14832607381) (lf 927848738507571264) (lf 14832607381) (lf 14832607381)) (node (lf 94905178124558541550665770) (lf 6863008545114027376684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 1153014972490792972) (lf 5973385289) (lf 5973385289)) (node (lf 3440927) (lf 140753864310826) (lf 3440927) (lf 3440927)))) (node (node (node (lf 84122371432583) (lf 3408225) (lf 8707800054874742849596) (lf 84122371432583)) (node (lf 128104984289417) (lf 7084387473004291375120) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620096901296) (lf 8265042170506912530496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437))) (node (node (lf 10671497359) (lf 107212048007184) (lf 10671497359) (lf 10671497359)) (node (lf 8707655931444491223180) (lf 837753098675372056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 134154378010704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906668716) (lf 2097336) (lf 15906668716) (lf 15906668716))) (node (node (lf 3691192343) (lf 837764092583575587) (lf 3691192343) (lf 3691192343)) (node (lf 4094058517) (lf 900806794946347038) (lf 4094058517) (lf 4094058517)) (node (lf 114912791167120) (lf 8560136001704948105224) (lf 114912791167120) (lf 114912791167120)) (node (lf 208914457788476) (lf 1098981674177757220) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 87421510402190) (lf 116559171977292) (lf 87421510402190) (lf 87421510402190)) (node (lf 9224218816401005428890) (lf 7822284272944942678060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761939) (lf 8560145011103226118156) (lf 761939) (lf 761939)) (node (lf 3244331) (lf 1153024870511509552) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 8560172052492199690288) (lf 77978150488493595035746308)) (node (lf 303139) (lf 13087211596) (lf 303139) (lf 303139)) (node (lf 4362575931) (lf 8265042159511796252716) (lf 4362575931) (lf 4362575931)) (node (lf 1007691) (lf 1153029266142167052) (lf 1007691) (lf 1007691))) (node (node (lf 110512261111943) (lf 3539297) (lf 8781695117560772362300) (lf 110512261111943)) (node (lf 8560118009301034123400) (lf 8264979093723850162192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 105561169952832) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 103365099356196) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892706443) (lf 89619862323216) (lf 13892706443) (lf 13892706443)) (node (lf 12819243179) (lf 7379562404179991855128) (lf 12819243179) (lf 12819243179)) (node (lf 5167996939) (lf 134155989573736) (lf 5167996939) (lf 5167996939)) (node (lf 16040911055) (lf 129754989428796) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282175639) (lf 878307491996762156) (lf 12282175639) (lf 12282175639)) (node (lf 169328817504276) (lf 8265069173412979130398) (lf 169328817504276) (lf 169328817504276)) (node (lf 680003) (lf 1153035862943596552) (lf 680003) (lf 680003)) (node (lf 17248936127) (lf 8781587017975575740452) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 872488965) (lf 3375425) (lf 140753864359984) (lf 872488965)) (node (lf 8412490009117514285188) (lf 7379382255796850196496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 7379562420672666271798) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 104463134605326) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3424633) (lf 1153052359242137662) (lf 1006739467)) (node (lf 1417261) (lf 79172890886160) (lf 1417261) (lf 1417261)) (node (lf 1026930679425286276) (lf 1008916275747618888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 129753513033766) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398537) (lf 1008895936929988632) (lf 44533509398537) (lf 44533509398537)) (node (lf 16040583335) (lf 8265096191712208519192) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 91268592222216) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657384043480219696) (lf 130855843250256) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 119309428007061) (lf 900819985864613942) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642841255) (lf 7379517376979811090472) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 96766418878476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3482023) (lf 8560145025396877279270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 140753864376370) (lf 13221601413)) (node (lf 1384489) (lf 711647914015047696) (lf 1384489) (lf 1384489)) (node (lf 12819325087) (lf 927841586850152502) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457348688) (lf 7674701296663068655630) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42332338626565) (lf 13087211555) (lf 8781713156148537688168) (lf 42332338626565)) (node (lf 59926672416781) (lf 6346436649659320827928) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 1507423) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108407095464) (lf 12349472816) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 7674638247921714299016) (lf 900809546275553310) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477609) (lf 7379472335485979164702) (lf 4362477609) (lf 4362477609)) (node (lf 1071970524325265550) (lf 6493992579054663139336) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147495) (lf 7010510435711887654948) (lf 8121147495) (lf 8121147495))) (node (node (lf 1532059) (lf 954870335869190202) (lf 1532059) (lf 1532059)) (node (lf 105565532782744) (lf 864783495485456424) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023641) (lf 6936714439023520940044) (lf 2023641) (lf 2023641)) (node (lf 3490065) (lf 140749837778986) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 134156257788012) (lf 11208417415)) (node (lf 101716168335497) (lf 7822194185559232315408) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744829) (lf 1008908577555447866) (lf 141300197744829) (lf 141300197744829)) (node (lf 1925351) (lf 130851816718356) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 819734301515366416) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318390243469) (lf 8264916047727113371672) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 116012436881488) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693645) (lf 130853829984306) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704425477) (lf 864783498371137576) (lf 5704425477) (lf 5704425477)) (node (lf 3959873587) (lf 837756400163045406) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395921) (lf 1153014972222357512) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007675) (lf 1153018272636338212) (lf 1007675) (lf 1007675))) (node (node (lf 120958896783500) (lf 105564055994432) (lf 120958896783500) (lf 120958896783500)) (node (lf 105016045559979) (lf 8264961094718503436332) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288921) (lf 6936777489418304241676) (lf 6510288921) (lf 6510288921)) (node (lf 3195173) (lf 846777896827060272) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 8707800048277673082928) (lf 1335429)) (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 94566053675052) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 8781713105571002810380) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325701) (lf 3309923) (lf 1099008064067829820) (lf 92919001325701)) (node (lf 10994736881380184383522) (lf 7600923328666862616592) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 127554355527716) (lf 15638241445) (lf 15638241445))) (node (node (lf 13892837519) (lf 878294296514854936) (lf 13892837519) (lf 13892837519)) (node (lf 11879637135) (lf 8265006119719660945432) (lf 11879637135) (lf 11879637135)) (node (lf 59928551710789) (lf 17181868243) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976913) (lf 114361960628286) (lf 7449976913) (lf 7449976913))) (node (node (lf 12282224791) (lf 927848737165393964) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1008893186003435550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 1153049057083326472) (lf 1728707) (lf 1728707)) (node (lf 140754267521214) (lf 1153051257985663012) (lf 140754267521214) (lf 140754267521214)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 140749837844530) (lf 1409392645)) (node (lf 10846928731713944436742) (lf 8264825971336519286800) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575611) (lf 8265006136212335362102) (lf 12953575611) (lf 12953575611)) (node (lf 761941) (lf 16375726094) (lf 761941) (lf 761941))) (node (node (lf 9597722763) (lf 3539321) (lf 1153049061109858372) (lf 9597722763)) (node (lf 59926672416811) (lf 1008885489422041104) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 1008922871206674508) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 96768432144426) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605734408) (lf 83570937323544) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071961176731369638) (lf 6715371534432717832222) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 12349145096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 130857453863016) (lf 16846332147) (lf 16846332147))) (node (node (lf 972878684850667668) (lf 927848737836482614) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925142) (lf 819747499211669544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 104463000387596) (lf 729159) (lf 729159)) (node (lf 3211529) (lf 1099008062591434790) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 1062952878501363772) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 7084306408210998558736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1564855) (lf 7379562422871689527354) (lf 1564855) (lf 1564855)) (node (lf 1153045214430691536) (lf 1099008060980822030) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9887797121270329483274) (lf 878285499884830736) (lf 140753864818792) (lf 9887797121270329483274)) (node (lf 59927477723149) (lf 756688305382555672) (lf 59927477723149) (lf 59927477723149)) (node (lf 99135754527523827993837576) (lf 15570985064) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315742763) (lf 114361021104176) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 954870333990141982) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 6863008537417445982238) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 7231862342004387381256) (lf 5436465229) (lf 5436465229)) (node (lf 2023667) (lf 828755800930730020) (lf 2023667) (lf 2023667))) (node (node (lf 12550627475) (lf 107214866939962) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 8265042157312772997160) (lf 34638710399003) (lf 34638710399003)) (node (lf 1728663) (lf 8781388846397831544844) (lf 1728663) (lf 1728663)) (node (lf 3408153) (lf 1153024870108856362) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 17181868216) (lf 13745036271621)) (node (lf 97318121808009) (lf 7084369458605781860368) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557171377) (lf 927843785873408058) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 1153018271562596372) (lf 1990891) (lf 1990891))) (node (node (lf 9961593089371192508422) (lf 878304191582781456) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304007577741) (lf 7379517368183718068248) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 134154580099132) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693613) (lf 12752191550) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268876933) (lf 900827139132686376) (lf 10268876933) (lf 10268876933)) (node (lf 133603213598867) (lf 7822284265248361283614) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436416017) (lf 7674638242969750470664) (lf 5436416017) (lf 5436416017)) (node (lf 16846315707) (lf 1062950678135930916) (lf 16846315707) (lf 16846315707))) (node (node (lf 34636696838159) (lf 927851487487967304) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399583387) (lf 837764093791649836) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 134152767766540) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 7010609521500759752752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 8707908134668730171440) (lf 1335431)) (node (lf 1351717) (lf 123156242038880) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 954857687056285740) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 81373390077966) (lf 1728715) (lf 1728715))) (node (node (lf 110512261177481) (lf 3441009) (lf 8560226103384309628990) (lf 110512261177481)) (node (lf 12550774955) (lf 900799095412162576) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115941660810297348) (lf 954873077803089992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 17181212708) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 878301993096364056) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040468623) (lf 7822320290746845429784) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162573) (lf 7231754255613330292744) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449747505) (lf 16376119358) (lf 7449747505) (lf 7449747505))) (node (node (lf 10330573011789929414664) (lf 1008913530458210348) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091763) (lf 7379472340983537303592) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544200349672429731908) (lf 78074720927756) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17248813248) (lf 8560081975002093977638) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 1153024870645727282) (lf 4630683653)) (node (lf 12282306727) (lf 6715326490739862650896) (lf 12282306727) (lf 12282306727)) (node (lf 106115691372703) (lf 7822320307239519846454) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 8781388847497343172622) (lf 1810645) (lf 1810645))) (node (node (lf 10403045515) (lf 3391869) (lf 8707908152260916215888) (lf 10403045515)) (node (lf 33538124898317) (lf 6862900447727854010392) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893165191) (lf 1008919574282502222) (lf 13893165191) (lf 13893165191)) (node (lf 8121032745) (lf 104465013653546) (lf 8121032745) (lf 8121032745))) (node (node (lf 114908697059465) (lf 774706001822973982) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176328683662) (lf 756691603917439006) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967751) (lf 114358336749576) (lf 131405666967751) (lf 131405666967751)) (node (lf 134706416615636) (lf 16376496236) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1269787) (lf 107214598504502) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 7822257249148155150376) (lf 106115288719513) (lf 106115288719513)) (node (lf 974931) (lf 129751768203276) (lf 974931) (lf 974931)) (node (lf 3195149) (lf 8707655929791062081578) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 1062957276547874884) (lf 2617368583)) (node (lf 57727649128485) (lf 7822176171160722800656) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260913) (lf 8265006138411358617658) (lf 35738356260913) (lf 35738356260913)) (node (lf 140752589619408) (lf 91269397528596) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 756688308335345688) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 846773492539424816) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 16376004656) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 11879653521) (lf 7822239229252087496734) (lf 11879653521) (lf 11879653521)) (node (lf 44535523123217) (lf 6272640657369000624136) (lf 44535523123217) (lf 44535523123217)) (node (lf 1693419988264484952) (lf 1098971778572959780) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12684845197) (lf 900827140743299136) (lf 12684845197) (lf 12684845197)) (node (lf 34638576115739) (lf 8265096200508301541416) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108004269683425430) (lf 828755799320117260) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3522841) (lf 1153049059365027882) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 8560172059089269456956) (lf 40134926082057)) (node (lf 128104447385737) (lf 7822239221555506102288) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194305118384) (lf 900825483691229248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 1153024868632461332) (lf 1990819) (lf 1990819))) (node (node (lf 87420906365063) (lf 900799095143686160) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812884109) (lf 819738703118647320) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 1071972722542493758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233580) (lf 15839199340) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 954846693886673028) (lf 1008913530189774888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089973376418857106) (lf 7600959365160463040542) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573265) (lf 1044936277747367944) (lf 123709085573265) (lf 123709085573265)) (node (lf 208915397312572) (lf 7674692301558441803812) (lf 208915397312572) (lf 208915397312572))) (node (node (lf 10551960982613777367054) (lf 109962102505544) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224227824150620029098) (lf 7379562415175108132908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 8707709956493916209164) (lf 15101272217) (lf 15101272217)) (node (lf 3326247) (lf 8707709976285125509168) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 8781713125362212110384) (lf 1597579)) (node (lf 95119098552453) (lf 6346364587667236257808) (lf 95119098552453) (lf 95119098552453)) (node (lf 105565801365676) (lf 837769591349788726) (lf 105565801365676) (lf 105565801365676)) (node (lf 1663131) (lf 96766553096206) (lf 1663131) (lf 1663131))) (node (node (lf 7379454313395251101828) (lf 3359091) (lf 1153049060707205182) (lf 7379454313395251101828)) (node (lf 129205167038635) (lf 900799098364952592) (lf 129205167038635) (lf 129205167038635)) (node (lf 125907571875973) (lf 8265069196502723313736) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 103365233573926) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398543) (lf 878307490654584856) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819193999) (lf 1008889885857775640) (lf 12819193999) (lf 12819193999)) (node (lf 100344827885064449117683724) (lf 7010402333927667777544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047094321) (lf 16376168516) (lf 7047094321) (lf 7047094321))) (node (node (lf 1261056275853246472) (lf 878304194132918326) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 105015777091751) (lf 8264916056523206393896) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771093) (lf 1098959682334261260) (lf 134704738771093) (lf 134704738771093)) (node (lf 3252619) (lf 7231970444888118886438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3375433) (lf 8560226096787239862322) (lf 11074084997)) (node (lf 12282290311) (lf 711647911062257680) (lf 12282290311) (lf 12282290311)) (node (lf 12953575583) (lf 954863182198439990) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 134152767782926) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3506557) (lf 1099008065410007120) (lf 13624500363)) (node (lf 26941055082509) (lf 7600770210677578252312) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 14161330214) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 130853293113386) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114910844559501) (lf 837759151492251678) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416605713) (lf 756691606870229022) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416656582) (lf 16375676936) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 134706416615636) (lf 2097396) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3959644171) (lf 900827140340645946) (lf 3959644171) (lf 3959644171)) (node (lf 105565532897448) (lf 864783492532666408) (lf 105565532897448) (lf 105565532897448)) (node (lf 974871) (lf 6125057699778824273932) (lf 974871) (lf 974871)) (node (lf 3293455) (lf 8707664936990316838954) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 1062977067757174888) (lf 13355786375)) (node (lf 101716168335525) (lf 6862963493724590800912) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028272) (lf 7822320309438543102010) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 12349243412) (lf 1925349) (lf 1925349))) (node (node (lf 11611021453) (lf 878294295977984016) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125925) (lf 7379472332187444281368) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1062965522348212272) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 104465550524466) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220629) (lf 878296496611885096) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 7379535385880762466334) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 8560036922513145774088) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307046488) (lf 7231916400593078714404) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14832607373) (lf 954868685058244672) (lf 14832607373) (lf 14832607373)) (node (lf 94905178124558541550665754) (lf 7084369473998944649260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901717) (lf 6936768482219049484300) (lf 8120901717) (lf 8120901717)) (node (lf 3473695) (lf 6936777509209513541680) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454791) (lf 3440993) (lf 8781587031169715273788) (lf 92918464454791)) (node (lf 128105521160329) (lf 7379535378184181071888) (lf 128105521160329) (lf 128105521160329)) (node (lf 1597507) (lf 900825486644019264) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 93469494558756) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 927820693310562320) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488486540) (lf 7600896311467144855576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 140751650029648) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 104466221613116) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 837764099630121004) (lf 3691241495) (lf 3691241495)) (node (lf 3422855189) (lf 927828389892030494) (lf 3422855189) (lf 3422855189)) (node (lf 123159329751184) (lf 7674701293364533772296) (lf 123159329751184) (lf 123159329751184)) (node (lf 17249034479) (lf 1153024869706203172) (lf 17249034479) (lf 17249034479))) (node (node (lf 104464276209814) (lf 116561319460940) (lf 104464276209814) (lf 104464276209814)) (node (lf 9224227823600260169882) (lf 8265006130714777223212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 8707718963693170966540) (lf 761931) (lf 761931)) (node (lf 3309867) (lf 8560145030894435418160) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p36094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1902933c5910c4549962b680731a6d498e0588022a4c3063c22690e2a4bf040c011525d8b76134292dc43121e1496637f8332a44b209c41788c3110a1f64441922503e54806900817b110e07cc3f1c8330fc5495e22190f0902b22a440a52558332494e43f925191521f42927c6e921a5493631a85a8a39347240f9520ba416116a925c8b9116e1de2923d2472493209c41788c3110a1f6444181f30c061912923c41108b5491622390f0a487111c8e152418c421e3291ec17d085248f291fc43f21c5485e90b87d8a47b179c31c81bd036a07ca91dc76b0ed219ea91cc6390abe190a3f0c7e12416117291bc76d08961e4a2d4c58d0b5148b6203922ca46b05fc8f85233831e438a2d2c58d0b4948c64428882a45f055c1b841b5836a0662916c449172548ae0bd91f0814b12d42eb40a38146002405252298eda107a913c6ff0e4948962d98644a44703a45cd84490e161e4a910c7050e1219ea90fc58502ca166a90ec7610eda1ddc2038b92a4371d9c2038776a3cb10448f25219836602bc02c91faa42f230c43d4437886e063c0ff521588161dda890c18d2241072e0e580f103f9484e31a81e4a3bf17842c291dea4234394907c45b241b220c905c885105d48260af81e4a40f073487883f90312063c1ba520582e20792901c443031e43c2900c5e70c8947fe461882708b547f60de87670c7a05fc1b3842907be206c45c87db03e547ee0b7816b004547e625884fca3ef44243bb51f5917222da8f9c5e10b0a18bc0b291dea3df17842c2862723dd47c631e8425037a07ca8f7c16523c147b61b38384a3d721a444288bf0eed47a626991e790c6210645c8840a3cb1ddc88490e490cb22a443251e38b0a176c8f0c59b221a43928efc59b0332477643188b90f9d476e224878ca3b31ddc3229109a21222da8ebc0e902594756213845b0c7a209c41488c311721f6445b90eb0c161dda8e9c8850fc147461b38edaa39f01b409651cd8eb6472e44188851159472622d91c78fb2230c41343af830e1d541d751c5884e3bba8e1c18321e1087601c821ca38317c431b85a68fdf01e43f788b10f5946fe35786ad0bad46f63b691bb8eaa1e328c3c2110d5e461a8dcc8ad236f22143ea51b58d121b028d9c68b0d8146c610980b305c20a928d7c6d901660b8c152518d842a1ccc1d4918d048946b633786f484cb1a2435582650d8146ae239841ea2eb08548ba51a98da246928d3c0610bad46960558290a34705dc31b81e6a3431aa427b519f8902146424c519d8ff21f928cdc2150e620dd28ccc2150e6a0dd241dc8791075465e8b987e4a32b1a4439c5193896a008a8c8c0a901a1463e10a801506e9463600a8378a1b31b4486c518b814e045c06551898be2175a8c3c069048944660259118a30b1cc41b941cf83a2073c01147b791661eda8c1c8c3114546063fe879f22811e663cc80068f371e6c00347d7833a1eae3d587d68453083c3478228a2ff1a548bec20f045145ee03285d68957121c2554223841e01141788222a2f31a64112c20f044945de3da80caa2eb055c8a7517391621fba3f9c20f009a1a6c114479f8f3e1fca448d1710d9e20043d2c65b0f4a22428b8c6cf051d45be379916d8daa1b5c311516b83220ec28b4c7310e71459e05482ad05191fee3f888b30ff545960e383f8a2c71a648b0c20f22c108ae107822aa2c30114115515f8ff21ed28aec487009a1a6c2534231841208c28adc20f0d1e08923fcc8b10ff1456636c86f6a2af44440f447bb90f21eea8aac5f122a718dc2d451518f7220e64508838a29f1cc41bb514d81520aec068514b841e088a8a4c20f009a1a6c11347e991421fa28a3c6e1017e0a928a2c7b501a122363cf888d0cb5450e31985ef0ca11bf617b86f98df2197c37e51418416015c119513f8f8244ee46187d8992b1cc439e4a99953215bc2b0913a9533325489d854f153132562b4855d192944f610a81c3038e0dda89ad135219d44ee5508555152d44e602a869f046544de5d086b9181144d6869870d21a944ce0e29131817e188a897c68b0e6d44b605d8622a257117c3d4c8a7115220aa363c6c7166a1adc5be47a7915622b43d387a9108a1f5426885bd033544a6455912791362112892c5f50af21942891cabb0d6a2b12890c0f722391b1e35c86b5167d1b16363865d0d89447e2c685ef0bad354612882491aa144760e081fca2371dc43b7867a8393072410284ff8396008a27cc4ff0b8a13e288cc4870b461a5c2555117841e1a6c11551158dba1b6c31151138bf206c2888c1c3038a008a887c5f90365443643e910b9172218a884c8b910f9441e281851ca20b14242a351039d1609b476651019b4209b46d3485d8f52217287fc5730962151287ec4b10ae6150287dc76d0f1d43e63aa876d0f2643de19183fa87ef1db439a837687df06740dac7d911861f320d5c1b50b9206aa05ec3ef017a0a921fac3f70c420fd20e4c1890392081287ac68b0d7d43ce201845aa1e307340ff50ef86ce0e42876c5ed0eb543ae21390e0a1d31c4c3879084a1cf06b40d78093077d439631c85db0c4e1912871c1c103fd43860bf81f2a1bf18e42b885e70c9143762f38640816302c405ac0b50c45436e339865f009208aa86cc20b079a0a3a86bc15706e93726103821c9a2f3724018802b1a2d37266e480271a9d) (ReplayFast.packedGroup 6 0x1dc35d819d23721d72970c8b70eed4b7e31e817b03e51ea63d48458a5bb057c0ca47d98b661f62421c8a910854b6e92981948fa31f44454882b08b54b6603b8a62a5af4b140ce52d5830602540d652d3a3961d72968c5930bad4b3e3aa86ff259b113c3c952cb8e921d72964c45123754b1e06185208b3316142cc52a7a54e11825ccc63d17311f6631e845f104e20ac46188a90fb2229c0f992c58b7e1d72961c6b720394b0625784d0a57f1c9c95ec8a71152225a95dc56517f11e8600388790f41480631e9200a57305ec0cc52b784923b1a95ac07103394ace0d592b1835a061c1df52af89ee174c0d652ada24e1f4a94ed29d115521a64428868a5571b1479947c990661f220cfc8830146067c6b94d639b16354c1268d62a5531f3442ac8c310a9067e038807515bd06560cf85b303294a9e0cc92a5a4a220aa951c6bb0bd201d4257855709a14a86443929f9062118294ec7251133226c44c51c98c7a472245bc75b075b0eb445b51c7884a05ec22d91c723e149768799215248f47d441450f9888a073487c91cca46b17b494e51cd831e07341024ac7888a2b1a8dec6b509992cb6203876723b12b1e3cb91bc92bb17948e690e4910725744418ac70c6a2cb43ca87550f1a194c79f87690bde1cea5d0d1b90eb52e7e216879523790eb645c88a487570eac2ea83ac972705ec8ef4ac797422e7c31c85e5158e2e4c3158645244721f445c88b7242b1d9c90a51ffa4ba1d5a5cec17123fd2cb6441843512b92b1e441895d086e2cb49118ac702f62e7c5d085e50c7218ac322887f11521f4420c81c70332057c0b281e50c6e2e72911c8830832257421683b72446470c31b836d0e763bea911c8830832071c0f29235173d47fe0c385f3035d470e309861507f1166e2c2859a949347fc8f848839492220c91183c723852e5622291bc9493491c5968b95174229245c9929b884a43cc413882b118622a43ec88a723e24a162d98b978b7e1d6a524cb951106488c5cb841114924a14949c34b08c14a1691188830bee19445cb8a49038e15244ae8187172a20a441688b91136218c3e2928503c606b4061806d069604ba942cba102be05c49424883973e220c92bc3c70f2e3bf2923c95d031e495a441c95d030e495c596888325262e4a441c63917422e542f2862b0c8a220c44288ad105e21f445c88b7038e491c20084610ebe1c6c3be5257a4ae438a949cb95084a2e842f2863921e620ac924928f915216fc453875aa48f488c9234b9983e6471c22f4b97974244945cb86c517321be4939c6b50dd23cb292bc45112b9488e5ca8ba10c26189431a8637173e2e745cc85e50b0a439443e88b910c6165c2cd848f172e488c0b28ac6a4472e84872887d117222dc90d8b930b0a1794431859b02be220c44288ad10f6230c3ec863912ba061c2fc9257035a2cb404a875b14921d0c2df91e50c16488c0f85219812a443a8c2d11103c52e6e88588a49723022403e802292bf07040fe912101e204dc8fd81ac92bb2e844ae895f17221d245cd9273080210645c983670ece47645cf9185165a05fc21481bd2515461690c83c31df6461476d51d98c72179431591d8a2ab16348aa527397224a4c596817f17364a3c5cf863525362b1c94f81e50f2a49ca94fcb91174217b43a4815f253b06648dc90eca5374a3c5cf863517364a662fb87950ca54a5e4418885115a4a3294ac43d08ed4a4e5cd928f173e4a4631a923f0f2a1724329528f9742179431c862b0c8a220c44288ad17224a363a4875aa5170e44409c3df1026206e45c881aa51316142478596a50f00ec0715285973a4a0e2c285df0c5e166a8c1d183072120464618810a503218c45c927f914a1d6a90cc6350382060c2fb90e3223a194c233846b03ce48640f252058c6e481293ec705243949ce5cd8b91038e2e4c214843d1e31491e0f2923582be2e842f29205173a47862c2862723c148b63ad9183a3062042436c8c310da170290ec74f0ea619ea905d23f087e47162ea878ca2a7109c8ff9234a1c316348a94b9ba1c20f145cd863523872e848e19125172e1b1435a8ef497372e445d08b9521c20f145cd8b2d238a2b1c2f6842702fe18f45cf9249245a116a870cb91172a2e6c59684270c7a43840db81c721d62e4c8ffc7d9080e47fa870d20b173e17dc31a8b91172a2e6c596865117421d24870875b0bd22e5c2bc83bf23854386213817f0c7a2e843a488a3114a229c46188b911521f6440888b71056438491a839108b6180c5c983650802487422483f8a4172e445ca8b9b165a109c0bf863d1742179492351e386f63a12663c62723c52e6e93d83c5198e2e6c8e1ca49172a0d8c9394cc797222e845ca927b078a331c56385ed173e18ac8e186451726220c211920a906320cc41852098802482293dc18308a6438a93cc8832417101c905485b9136216a5cdc63503822e845c88749224a2e5c2f49279228619445ce85c90bee161488e8ac701fe05f45cd863b095e170443688c3114643b293ccba10bd215242bb8b9b17321ad431d84af0a061d7445188c310aa14ac0728453040149de039819ca1df1d24877527582423b628e1cb950896073492291c3040217541e2923701fa0c5c524927386963b1a938c6b50dd24212937c5e90d6a1d72936c42d24d7106423b4437838210da934c5e30ad6)) (q (ReplayFast.packedGroup 6 0x1e329c0c165246946e69b891b925954dfe01e809ca6fb1c2c2a151e789a622ce8f3859690b31f7442c88b2a6f74dc48dc92d4a6f300ec0718013013914f688a853d0a154dde2588540a6eb05949965373891e4d9a9b8c17d03394dbe257852aa6db1ad48ff52bb8d221bd28b8d2bb22e22fe42b08bf726d718d4892418b8322062a5f5c1c717d54da6080814aa6cf189c872910da21a165a9b2d13b03e14aee5ff92bb22e14d8e32d87b4a6c3123c2cc851b26bf213c433535d902243ba9adc599221621f432152e98c5a123c9748598a2e345c4981857917f21be4374935a90bb217444e535b97ee300435a8f2d1e6e4d6634590f526af19a439c535581b607aa420c4cd1082146a9a9c13d230b18d48c253518312008a981cbf90df21e5c981534f8dd21c8a9a6c5e70c914d2e2e4911ca693123c78e534797f21be43748d3aa68b4c3c5fc534391761dda9a0c637267f169c2d4932f8d2e129a3a0cb9b0b2d1cee3a086610e7545c68b8932f15ba450c5fe8c01267b1784317927f8b36477c88585bf24fd4cee31a8650a2e34cbc8a19170a6731d242f085850c5e4b5445188a510da442c25f8596a66f140c29553358c1214aa999c0e503e14cc63408dc8a65f1e5c795532d8c4e4cae321910d0b354ca63d088748983130443653278d1a129a992d1dd032d4c8e37f823706694c1611b83b0a2d708f48b552e190e24b82961d2c30339445e0269116a587494496152e18d6a1d7a961c87f0c91492689d887b0c91489642188710d6a479626685bb0eb946ae2818528a2e345c45fe51a58096129a8cfc0fd235d1e763ce87b8a2e3059456e5167807a01042d351398322354602f85d68317062c01148c38a9e1ba428d85291173215442448b38c764c12448c20b112122c631592e0915318ac8f248a78c724922450c63924491e9e2f587a6913f0d1c961489b808a445a10ec6870439223e10491a491171a0c8cf488985da46aa442c24f1aa121e6129913890ef082c8b34833841645c20fac63d03e908be104822e8c9318e43244233841208ca148c20b05210a36105828c8527082c149428f84160a3a14ac20b052912562408494892f120424b449989021262295c63b0a55165e2c285968c8f18e432341f98c7a07e20f8c63d03e107de31e81f68a5f18ec29745298c7614a2296c63b0a5920864198820901f20cc407460d910a18323d1c8850f451f1e44287c6908f2214423479d91421e723d8c8a10f6121ce45988728f3722cc3cd4837916620da3e5c8b30f951f9e45987e6909f226c4274805913620123e2c89b0f89170645485c090e322a4453480b9152202a437c8b910dd212e45c884a901322e440448039172200a395c8c30e5520f646188709033230c40c4825904a20f23dfc8790f7d1ece43c87b28cb722c432d479991621e62395c89f0e55196e444865a90eb223c32d48739116196a306c8770c1921c6439860c90df21d430645c190de17023d1c8710b81001e3d180068f3b1e740034235841208d2934c63924d14c863458738a63f05fc0f9c63d03e54c762f386438c72190a0acc73102b20e6c1ba531b83824b8e0c181fea5ab1d2487650eb8c7a43aa917c5f925a9473610a922ea38316348e0518d8d5a46328d4c20b2351453e10a914e87ef08541fb44a3890e128a254c487095102f610980bc82bb164c0ae4227841e089a122c211048916ae2c685aa8b4f16342d3450b8916142a252c4870949129e24384a68973122425c42a584260a921bbc21506ed0de610a837886eb08541ba4371842a0dc21b9c21506e5435e10a90d6a35f110c8e65147842646ba857c213228d190606d80d5099f008c8fd81810359067e3208c010c6a2b7444186b7099e42bc530836300e20d240cf8d73203a17d4278864ea15f300444186b70c6a261c32991250bde2fdc3628bfd00ee363c5fc848f25c642ba267cc0111061adc56e84cf14c20d8c03883492636028c3628d70a63717b431a85f50ebe229c45488970ca22fe42a486e90e4d4b8e02084a4899f220c31a912517ee1b1460086b7099e1934791856117f1133e8928bf711061adc56e84cf25c54c660af81e2a62f030c097531381ca4c4c5a29315838211440c78204a62703940748bfb089e12c438585470c3a1e4a988c62723bd4c3e37c930d8dd23bda985c16503314c2689080d50262008c0c4911ca60f159437490c0a60b07c4304852aa6071ba479c5301802a05da97fc17d21bb179c31c819d24a64372836c5e721ca1f5e3eb8886a0c703f4223c1cd088e0802320c3c715ba2ffc3cb88831802179c31c862b0d6e418c837875f0d16229c36088a90cce1a9443f86f520da19043879068a5fb19a436052fb82ca477a97cc63701b605d40f152f78c6e07940f3817502da4bca97ac6bb099d4bce06a8022a5e31ba482752ef8962175a40dc81b0fb54b8e4418bf70d722ff44c38bf90dd2123c37c8f2d25c63c72976c8bf10a3221442852eb90d222fa420c8411095476e3b691daa5d3479c26652e797361d7a267c0770bda133c2df92e5833a1f563ea8885115a1d7a431c8630b7e22e43e7819a81ef03c407b8022a5af17b403b86bb25ad4b8e34684a28c8b18e432252e18bca4b82422c6bb0ebd133e2c685ed0d764b8c3ae85bd115622b444d8885108a1f542678195091a057c2d352e38bda) (q (ReplayFast.packedGroup 6 0x3ed41648dd4a9030aa415f82bd1bb151fe15882b31bbd51e6a3c8f5d1b860adc7a65479a8f237041618f50a8fb0aa416082bd1f9551ee15882b51fed51e615682ab1b8d4c060049300a8ef0124a3ac699045550b60e0942ca8e7002c00d81769727189c5c95409a8120662a36c5e528d906d60bd81b525bd51c602584aaa8df05fc0be8ac4a8db177c2f68b26a8d718b42cd44db89da136c2eb46a98d521a9c2eb54698c4e166aa33cb290bce32e2a32c62d0a424d7c2cd546385620af47dd54359f2250d484a545f8d2a517aa30c6b10509517e17a822aa62305f4988545d8c4e4c4aa2dc17d033150e678594391dd1516657b94071895515e77f846b1e1951562ef94538c5a4c4a2ccc48f0b3151469188642a89f1d6ca26d1cb0c85511e1dd8419038e0ed4219876d28220fec86b81570e66198433781770f1a1e4c01e804308ea1e54379870b0646050c2bf873b288d512e76b81171b7551262f6940ea88f3b5c79b871d1e51511639990d6a8871cc486b544186aa11eaa1fc4150bbe18bc2cd886b10ca203c45d838705821deaa1ec8bb0ef5501e317940723be05ec5ad543b8c5e501aa1cc37b1d2950de3178631196150d61bd9046a86718d43295431885e50be14b83fa853f0a7c33d542d83fe079c0c4942b808605daa14c5df284f18bc989542591764852a11c86910193c7e2478f1ea3db102c8f654218bea194aa0fc65308c617240ff5419a3ea5062a0ec1e508e2118c82390a907aa3f748d881e2916f22dc90a541ba076118c81a54198eee10040f254179b2e346c0908e1ea82b15c43235413884e05fc453845aa21f02641dc8187221d50460e39380a81f18ac9f48644a81b12740ba91c0a8174fdc27a52d9910601c496c5409a4a221fc872540782fa477a991c0e5264550168fa87daa807002c04e53618bba4d82a00c6ff0f1d001e41280068a23144441e53ff8172008a9fec3390e454fee37485208cb7196c41a53f9863a1e4a9fbc04109554fd62458622a7e74b548e590e4a7e3189c32153efa42e43929f6c0730d6a46e29f5c69522c14fa68e592d4a1bb01c486e53e790ea20ec24a538f862e14fa9c0c76d07f14c0e03893cd115a4bfe8db819ca2e3454424a4e4f81d24e3c29642a385460fea5fec0e903e12fee3a4817d27012fe60bd90dc97bf01c497f47ed904a1fb2292c693094d067e0cf852502e22f7a5fbc6f91e0d2f7e0cf93030a4a18cc2fb85a70b521a5c2c6917117be449424e8b4581c64f5c05844b98972175a45cc48f216514960cf852524f62d12292cbf917fa14940af862d033e4c0c2fb86350ca2152445c8bfb0ae62fdc2ee86e91803166c9b088650c0e22ec3b948b98c5a22e42cd85df18012fae45a87729173140c37488651176219c427819f260617dc31a86510a9214843be80c30802102c5f581e68a4b2ff45fc862d033e4c0c2fb863517be194406185250b5e17745fb857311722fea292c19f260617dc31a86510a922f7c0618bfd17f218b42928bfb0ae62fdc24786e914c3165c9af85228a4b067c98185f70c6a19442a48bdf01862ff40f68bf90a4a1cec883848f17ee449453086f901d21ba472780af01c6002408851078c5a441c9af85969173140c2a49303224a298407486e90a5622e429053e597361d5a9f1c76710794f863a493df8ebe1e8c45653a3a74607c29eec3df1043208446053db8fc622ba9ecd2310c894f5e3978738a7ab459c9a0c1710be64d029e9c76d0f254f46258853ea79f020c0c281aca79b1adc3af53cb8c0e14829e4c871108647929cbc6e9272e146a9e3c8bf2462191a9e2c09503554f0e0de93c18a0620f29dfc5c70baa06b29dec04709494eee25791aaa6b7189c2ed855f091e4d6a9dcc205276f040c0848022a76b1aec96553b390e21d7a9d8c09303554ebe0c181cb224247ea9d6c52f02361c92913c1f101ca046c9138546a6db210c438936ca7571a6c25553a98e9225729d3c1832239216e42d8880a74b0efc0d953a38b7a14aa973d2e70b354e7e21481bd263d4e560c284cea71f18240f850ef885243ba4afc18312bd4de62c685a703c6011c9c25347895a4e3a9a2c03d03c547a6247862d23d21662989d2810b3545c65ef85a717ff011c2534add8e6a435a4c2d2eb0ee5067e0cf854922e229842b8856f17fe4e7c5fb419f95ba067c2f68c00833f067c3188bf8833f26149ca8bfd15ba067c5fb931302be300435a87a70ebd21669288858a62718dc8b8937917bf078c0f58987838e107a0cfd39517fa261c8a1898522e229840cf8add0ae62fe437c934717f61ba427884e50a063cb48e0815f18024dec9a2819517be09e43e687551da6215498987150a59261e4c28add17fe3004321887f10e21d6c2df90dc930b4e545fe930315ba45c4530807317ee17c431b858d130a261c5fc86f90dd24d141e08755262638ac9c593a302ea05b48888023015e02ec8d192290c454e8e8e0849d230a02bc07153a18c6a079a9cfc6350bea19429cec18f089a07fa992c165264a4e4a9bcd379268d1b363669328a7371ba49ccc521272f181c3b9539597f21ba437c85950e763cda9c9c62f243d4e461e4841ea71f01b427d538d8eda1e323efc85b0fbd4e2e03080a4a6eb179c9ba4b97972e06629c4c6b109f54e1e304851ca3bb47740ca53858162038a9c1c755089e) (ReplayFast.packedGroup 6 0x32e40b29406a6a332e42f08165142e28640e0873b272621ac40794810832496c2188a0f03c239d40c68201082a02bc60c80e100454a0637889269fbf0aa47ef4109883a070421d81090206078487180e126a1283e0c4925a924f1d6c1d6877c9123059c0ee83bb076a224457a892715861d3458183bb02ce077439d8419038e3f347858613082a50c457349279252249c507928128762c0a507c1c1083210c492d81e10e7608040c681891cd23c2c05780230702011474a489182ce07741da941b1122507c5078a111716071c20c843124b6078439d8201031a062405780231e16038420a8c149123507c5c5889118e250ee39d840b1dd23c2c1b88463285b0624871542383820792a0fc1650e7639a2a0dc167076a05eca0d91f3283b31243a68c70a837059c55a81c708321cec3b68f0b082a50c460a528195ea0d9c58152418a9a477e281852c8e9b24ac3a6939ea3a70a5c1fa50ef831a4d4281dc0fd0401204e1b38429102624aa818c6f921a534362ef85e9162d31ae1ad86f88caf17d42bc8656902f1ad4799480d882e50c23d1c6e90ece1de2366c10f0401059e1dd81dd101a059c36688170f4524be9408596925705fc87748178e92177c31788b68f4718d47e685df0e921d6c452910b0f2a50843d1481582ca50ea3d1c62f2726165c57d848f15f91b3640681670e920774a0d86351f9a0eec1da86cd224a1cec40a8b631602317c31e817f0bda1ad496588ad0f2a195468685770f4612bc63548158e7618d4a0d8fcd06ce205c2058814902f18d423884630caa194c2bb85c3102e0dcc1b8866f0e6a006c40fc1c30a16188a40bc367285a10a481d46cd901a0774a0d86351f9a0ed43668b6306ce1e5432985c70e76102c40a84630f1a1da41b9942c902b079481a81c306e11b363ca86cc8e970d9c214840b20611b36406817f02ce1d240ee86351f9a50843a586cd18bd1d368e988168e9718d432985d9101a059c0ee8fcd07761d2c58093ed15091d2e406817f02ce1d24366c367037a10a41c8881723a64c7a0b3c80d03ba506c31a8fcd0776059c6398b29171a1e54a108653194a17643668aad273e01cc3ee925126e11b360b381dd0c6a506c4068fcd18e60ed43ca86530b8e2e34214836706c232c4a118463083a1e3437c87690dd20dcc81c416787760774406873b0c6a3f34a0d91df015905860e181e4815b1614a37892f12562c145628367037a10a431e862f0ece102c1ef881d103e2064405881523a6183445a91ed07060e341c881f90ef6059c0b0874b0e9a02b402b86850d9920361da880d18960eec57b816503ba506ca2c480d8f2a0ed40ee941b101a490421e9440a48318d432985c708c61cec92086351f9a308432985c70f1a1da43b583732839506e31a81c103ca11c4a0f480d83ba18d44068fcd838e10640f24a618c5a123c5304e619cc20dec72a480d83ba0eec1da873b101a0eec1da8fcd15d6477e0b28e689f9b0eec1da876708162ad48ef8fcd08ea11bc84a4fcd88160eec1da8fcd15b210747854fcd881618d4153941b03ca07ac7fd81c503860dc481a837f1efa0114a2f822b211e197c15782a51f99506e2388f3ea3bf39d4237841d1cda50fc56c4ab582ca477a406cb4f156a1d9c20581651cea11bc20e94891cd90776a4381dd101a511c1dd83b528da506ca499497169e509455a5497876a0eeca23880d2836524ca36815f23c2477c57a549581be0c0aa49cc49184252463b3840b23b1506e1dd880d28da077439d83b5288e47340af8749292205fc905941b0c5622dc91a8b00a83731c4448840b283552463a4946d2416523e5c58b63291b18ac45b542da85a2d8aa45c60d117d5226a1f8b40a83710a4a0d51df82f618bc8ef54878f2a521639d8f3ea907102c1b3903508de3f8aa16c367208d508e21e847aa7871d9c9e151eba3d6166a905c749285142d63b587928d7b166ca11838483bb0eeca23923f031205dc024873b076a473435e81dd28711c263f487b88d7b0eeca23843f0382080491f85d5031205dc02480432906012c01e8011001e1724406873b28e60ed48e6815f285a1004238920b0ca61d843b5946d054a1af485a862b0c5e30544488708a16b1dec45f88bb10d2202c2cd8385112222c48548fdd0e920f54610489198e20d9c62446bd88e2482c3b0923f0b92194c200843f038208042ea9483076a47344489485216a0d9c35e50b598ce1bc45f948919162411c8548e151f2242d47ee87450e8e0b34342848107aa2242a42cbe70de23102406c3bb288e0ed44068c2515ee312ca3fc5e1284b18bc9c9886528492036a2383bb02be2034639943b160920361b3880ca47b1bc43bc480d8ece1cec1da9447239a0eec0af947f28de102c4068b29171a06f4214923d07be32e440e879524a218d459486530bb20662406c40b0c5e47b481a880d08c621a481d859b08521784562547f877610fc0e0923f040217540c4817700860124a3f948386b6107417c81e70c260c8c3c9547f82be0eeca3f8ae91bce305aa3fc40b077648fc0c481770092010c01e8011001e0ed4a2391cd0e11379e2f0947e8e130d5435e8de71fbe0afc7b446bd838210fc10080fd021e0d5491f85d50b9211c40ee865324161e44384832924760a1435e8a990b024102a40d1ed18e951fe8f69423272551e6a3c948128fe)))) (q (q (ReplayFast.packedGroup 6 0x530aa99d5311f8a0b047d9553185520ad47f54fdf9fbe3da2a97c58f091254a63aa952893df54bc2a6855f13dd54be4fd855313d553262f994c89f2f121c24480950bf213da7b0cd471ae23d841258f96aa5b09c4a8b552b8c6e169aa94c1870bad549e4ed848f13c1549607a85090a81261631789850b354d3e2b4934e8b4718cc2d343dd8b4612a21edc3dd0c160f6a36dc6a50db619eaa91c3432a411dd63ba86010ef954863758722871f18d41c7532d8bca4cb2a8fd24903ed547634984aaaa37085410983fc90f3082443c551984260a943388022a9770114a5d55178d1e54560228226aa270c7c0a1422fa32e08baa88c1bd25bd540e3478277007e089a135c26b2a05543e33386f6aa1b1aac8da550b8cd6090c01155098d560912a83c05d00b20cc2a82cb6f091e2da2a81c6ab2a03017412254ff8d9e0a42a7ec709019553ee3dd80caa9eb0154a7a54f981560a4211ac055046953de368829080af015ca7ac6a1046553ce0578110a9e3015ca77c69f04654fc62ed93f0a33b4674148438f8bee194a1c6c38f0b7e0e326b4c25704b235a2066c033092a454406654ed855200ac6e454eb80623722a74c4e522b9539e0548290a9cb10ec81d54e381be0782a70c4af0aa614aaa6fc35908ed537636986f289bf174c26f81ac94c31774530415582aa02dc01154db8bc61922912c5e9244953662f9808902e606b2a6bc1710c6e17cc2d385a90d2e4be40f180d5094e02549ca81aca9ab377c7ae82cd1fed534e020868d09d6129aa68c6d90d2a0b7c37b54cf8d6e1ad45e754cd9e6a3b5438d8f2ea9970b7ca5554c982e2169a7a1c8991101356625d86be9a8f351c12b825104b6350a6a3cd4704b209346ac4d479e86351aa63cd391d4a092c747513791061adc89b40a1807a0282a62cdbd05923a5aa5ad4c5296a376415a8dc6a96b0aeca5a54c59bee3dec1598fcaa987530c15b82c91ea9530e6ed82b11b9953062f28565289d52fe50c86b513e952f635880190022121c4bc809b09f61ad44b754bb8d2a089a7e9c3d11fa552e6a27895aa657176c99554b78f92221a845c6b5211552d61668f50a96701148a554b1815a0f0a7abcf571f1a0abc7b250afa15e1b7c05e8622a89b51343ae4f4384a63d0a969c5e50d6e4b4c32254af84de452a9a8d35116b552b663a8367189952ae34a8224a95318cc2f78652a94f172491f54a58c52190aa51c62929431594321549f823638c2a4ec5e70ada01cc324925326e1001e0038496a9371ac44485499809201342d354978c6e1692a49c87125a9523e31b8fcc89a717b435a8073033a4ab426954898bda06629f6c5ed27d952160e381e6a907123426954818e624652a2fc3730e6a1ccc3c6525fa85a501c87181c1040205d40c6925ea8b31ce434b85a6a8af184c30a83faa88f14240115441887e11eaa1fc043008e169a9aac63702ea4d52a1dc07f286303e40a1541f8382079a07bd42d01ed2b761fd8add07e94bde88892f681ef03dc27fd42d040608040c684fea83748743c8540f81e603e401154078c6e438ca1681c10b92063410081e30b4e02bc0238022a7f707140e193ef811601fc01141eb808a517a0f0c1e10c2a07aa9cdc7670eed4c46061856927f549f61a18ed28f1f1e3493e878ea6131dcc06493caa5e7148429185050cb7196c24b527f8bce19128e1c1490296036c9844a139d8a3b241e88eae92bb073410048918b92174c27d41dda7de4c7a0b3c6811b92465c11940ad815a22441dd816728da284c0ee862702ca49fa0eec891142602b41dd816728da0ed40ee948508e211d4313873b12ba1d243ad88ad2462190c8e1856515f9470e313892c92bb2bac20592151ff622fc45d923110e2190c38f875e83bb077421e8a13015a22444ae87432719077639d843d1122284c31380ad0776059ca3681dd076a11c423a81c71f9a07848e180c306ca4c4497980df27361d6c45288090aca2b8420a8ffb07060b04493539b8e92159457853118c8621f443f884b23ea21c43ad874927362bc2979d3a915e2159c5104e838cde1cf2509c3bb02ce02b444883b5142651b4219843f29261d24a47874d281e2c02730ce831cc20dfc1be8e869d07397476e83811d0547f6191820494270eec0b380ad28da22440ee83b50e7618ac73486451e7e21f443f847123ea21c478592150eb610541c0874917ca3a54610876d038e0fec16e81e0925b1d2445b40ad815a0ed40ee8c4b125a284c639840b06ce47f4210846328ad47f6a1683711dba11c47754a138382284c50a84191f9a496c2188a0f03c2184c0c683f904020fec1ba8cb101721984337802301c2305c37d84150de23c1a496c0ad076a077439d8c4b171a206c6398419038e3f343098cb1125a10841fd8297182e39d620a86f117ed24b62198f169037102c8fe477b90360f7a056c3bb03ba2244056877b198e1cec0e384191f9a07843098f0b0702105474a8ae90866203e16e83fa8ef70774a0f410981b64bca056c8910c4e176c0ee83bb076a1cec0568165272621ac432880f117604249888c248213102c3b391ed1cea0e1c3bd846f083a39b41608be8815b2bdc58280ad08160424231846b212904260e08b0515ee24b449881ff040206241b89483021203f4574834314614d461b38b669123059c0ee83bb076a22446268b2b26a2) (ReplayFast.packedGroup 6 0x579aaf5c15f257144c63b6913107f557a63788774abcf1c2c28553678c621794322858526ce21f48fa887b0c7a18c40de8767107a143e2878772a61347d442586310de24c22af2d3d70e720db41fc55e3a2ba16aaaf0c0950bf20784ab78640abbf1524ac555dd8be655a2a28c54928a1576e314927eabb30ed41b0926cabaf4ae4929927eabab05c49a095d3a2ce06b2ae8c1c701be106c0f355cf882256acae6c3ad0eb1572e1a0845eab931ad435b8a50ab8f1044ae2c45b239220a430591f52b8710443bb55c188b2491c3ba52fb99e616fc97d55bfa48e11728fcc5f50ae647e23ecc1bd084a1f649e555bd8a0603a40f887df0a5556ee95f875cab730d1c1a08882ab6f101c3d195b5a48e1182ad9c403238d56c6207833f08c14f2e0de84251731180630093caab5f34243aa844f0f260cbc19a95af05320434ad685a90b4e1a5c9eb55af8eaa113c3c9832f066a1da414c8111002a06441bb83b2a5f718b497d55ad82da05d401155ab8dd21dd2ad4c5ed0eb9569e428889cab4b3bbc77683cd1d65568e1d68772ab43084c8c280b30045567e2b08569151550ae0f2942b03cd50be7b1947b1f6d3426224876d2065340e1a7823703160a641964cdf99be340c38a8d08a067071c20d942e9fa3071406c81e69f7f3efc7e8903907a241c27dfd0331f960f2c7df503387aa0f34819559d854a197c115559b8912163c2eb55998b1a51ca40fc01b0b26207aacbca2527262a42acac6ed0e451d062ef8740ab270c441868792a72b17249ca558d81f208fcac64fd98b8e17543aa90e69f73486c6304f579eae3ee416082a91fb13ee681082b51f7105760c0815ca56317e404a92b127895646309862103c5563e0e285090181563625a806aaa6f02544c99536ab1713f427b95898d1a12aaac3c6370be655b28edc79723b556162fc81ad035e02641df50419faa41041e89082ab07177c3ad55818bf253240b884e503592aa62b485650a9e2aa28efc5850c5a21ba42ed1df10ba1c92459c5e90c62123c373c8b3099912462b086e70922146a3acc7590b621d7a8f4c5610d6a47a2abfc62d0bbe4f8aabec74924114a762ef83470d6e4a749e6557b986e1d3462f53c38bbe18b49e193e38d6a123c3a0c7410ebd4f0e31685df0b0a18f43748411124e1dd43a488b5186a4f0c60e522d837a4f8a495c749245a24aaa6cd4c92ad253649975579830e024c1dc81b2aaef1d34538549b8bbe165c3af848d293555d62ef8984a60b113c3aa818707724c12882c107220924ee49d893d004555ce31e8a6d14ea551c3b381bd0a06522aab8c425084e29b2ab7c185010a06b2ab6d4c902e255a434b81e3287e129aab5c2a1052e038a9a9c5f70c6a1944044807d26a555a60b890e09d07197c74155678c621794321887d23ea212c996953d82be54f29bbc1010aea4ddaab2c54f0a061ba435a8cecaac71d543a78374a413177c49392092851514e2fa85730ca14966318848f125d33ce2f6816528a533b62f48631091e4f24426851a8c1b18f4281860d0b7216d46768cf303f214a437c82ed01ca4962ab0c631091e486c9758596aabf15dcaae85c50ca15576080870b0a8944a62d1848d0ebe44a4266555b8aee19442e285c90a82187c0fe45998c5a16620c6c18d02a6008a566c6b70d6a2b32a1dc35728751e8e31887a2902706f440953258bc24c9295ac5ed25694dee2f6937aa6e7178c9b955598bda4f328dcc5ed237114f6308853ca3d317748f452e98bba4ba2a85c2112a15539e15694e6a657189c99554ed84aa53b226fc5c509bd51ee154947aa8cf51b4a3353678bb64d9a965c5ed25954dc62f693708e57162439543dd8d2e0f72aabc6a5236952be01f94ae9a1b17b468653938bc24e4a10ec2070439222e019888aaaab060c92d45a38bde168aaa9c7e103e9511e2a28543096e511aaa8d2690ad62204aa7c8990e4d46262c69188aa9b12bc294554b8b1a18dcaa4c6230a7b02ec29e48c38a0618c44614fad890e19d433186371f59551e20387a2aa7f3bbc22b8ec6a077070481d54e583825392a4ac35f29291df624394c90cea198c39f953f083a0d7c06f847703c210bc3be5545885e11daa9fc4872992198c33886fb0cea1cfc4c69066aa271adc86449938cd6198c360498383aa074ca5a477d9306057c24394c9082a544c4e389930c5e166c43288bb0efa1bc44e1551382be121ca649513142a54fc31889feaa7f121ca649215117e48c4a9f8a112a871e541c7553f890e53242f286430a923e5c4f9855f13fd544e317876723d6264e2ed85df0bba28646c589f89307057c24394c92a26100420e899313061d9c3178777117e21a42cd85df1335544ea9f80110cc608aca8995418ce2198c379553f8cea00841bb9438aa270044331835f01be107417f830322fa0eec049951308ed54f631887730efa181c20085212a77030c0f0498d8dd21bac4c653818832071c2199380aa7347d43b954c98c6e5322a60c5ef0c6616927a5c48b091215dc08085409b17121c244866b0cc617d42bc84f509ee025c3604d639b16358c12982591e9542e624386750cc617cc7d6c7390b493e2e85b900d0e2242e27b0c26f044d3d2649886b51241362e6c58fad04963e2a6afc629298122166a38f61110a3d2412a8d5eaa6f121c24485f909f554d610b94b50596)) (q (ReplayFast.packedGroup 6 0x6aa23ec0ad06b611f29d5c04d27555a5e25293bd00960782b4ac65f0cce1b02b49c04922f913c627886c4a6d315d49b4569183860de2b47c04703d15a360ab8376974317b45d0961aac9f42449ac94c0ac9717bc926932f0b4558f62729167094d58b60e98622ac3717b40bd819aabcb12d48c45435857a3e3a9fcc20f04260be29edc37b1ee10a261da82888a47107437c451f8a3e17fc2915327a5aa4f6c9cf51b98dda3bda85ac0710d6e46e25e6c6b71799428eaa788bca123138c993483b847e0eca052c0a5290e20ea835c73b1df540c62ef859a95bb02b4302483b8dd220ec79b86312c36057c0528add0dd240c43b3906b1a121be2835d46d18e22c0c5dc859b208b2e6caac5031aaea1dcc5938bd711763ebe438955898d71d9caba4bcb838e1db41fd4add814a586c374815f0c6220ec56e9689015a51b420e835b08ee10cc3c38fed20d61c543ac88a5221647d42cd87730ece31c256ec0ad206211f463590d290771cec052d64d01491fae9b58577179514d629a86228e672034071460586aa11da23dd43b00450296b0d816d02ea18dc2ca86e90c6220ec052860507861ccc56e81c7085a1fac86981e72cbe11ea3f5d1192ce258c4af290b321223e3c34590cb0d6a1adc3f54add95ba434cb2b837722fe50d256ed6712c6245d4848904506f63e3a399c41d0df23ce2302c16d02be0ed4b16963d0832071c2198add0c0a434c37c965705be0dd4a1a4605ace2466c848904507f20dec9eb86991f1d029641d961b02da05d431b858d0dd218c4238846b014a18147d783c30eaa1ccc79b965720e20ddc34a94389f5f05d431b858d02be0ed4b16963d0e67071c3b683fb2262079c07182e31e6d1816052961b107611ac23a847102da05d431b858d0c0a0f0c3aa90b50c6e1ba479b87550df2595c83880df1fa20ddc33186650d2a079c0c582f90c424fe41d94605ac3620ec23584710c6e16341da8605038e50443b6913121ae188c33787330a163e3638593d28c0b20ec1da80a508d611c4b0d816d02ea18dc374815f06e218142f88fad0b4a126cb2590a3211e410c205837b18463e341c5825f1f5d592e37c86f301be19cca1d92f6814b586c41d846b08e205b40ba86370b1a1ba40af86312ce2167c7d6964f078658c43aa964b2d1e071ca08968d02b20292b47d1751e0e3b941bd8e90ac9f0ed48cd94112c5a58f6611963d160558b61da874d2c5a2bd2b25c6e92c9d181623584710dd218c431e964b0e9205fc3a58c61160617a435a856124de568c45188a50f4e1814303886d109612fc28d5069a0d259c4837568da82244c410a8022ad131be479b51ff80da17a435a856123fd20ee77d86e92d111fae01c8687092e20ec3f5841504395a2e36c86f2ad1359c477b56878d165a169ab86c0ad07199c37956819a82527ea4f8ed8acff1d9c8f5567d88163c2ab3dc4b5010e13eab3cc17b246959de31a81d30162188c07185770a1559d632f866f0e7159ce074852aace3595c8ca566f80b2026ab36c6e91e6d59563ca9653887246ea832c2e90df13fae7f5905f0e2a4192b0dc6e92ca6595439d8f3f0e763cdc23881e10e761be417a961aacd7452cb34ce79211e599e1c08f8ca063107481856658d2e598e02384aaacb7595cb13565982f62ff2b29c6e92cb2594cb2d8f38acc31d543c84beb8ece48b45f5565f85de1be2b2dc6370b1a595cb2d86f30e721b5c36a91550b564574311913d2869596631b96532caa07940e181e1291e11ac37496592cbe45542d58bff22ba19841bb8e60acbf453c7328f0706fa3b92b2ec76b0549596631b965b0de61dacb2c565b8d221a4c2d55659acae1ce4a6e90e10b8e1e4ab2bc6610cde1bcab2ad65303c24c3c3748ef705de4a52b29c6e9083a1be479c841d08e24c3ab28c5691e49593e36294cf1e5959363ca94a8ac970ed46118c392c934854b23c6b52b9948b631e922cac8b177c2f48ca2ac8708647b856418a9a5292b1fc695045558f60bf87492469568ead1875aac7702cc07156398a920532b1ac4152c6a58cab1bd2152c662b6ab1ac2191176202c1c356338de210543ba56318d3245f2b16c5ed2c595876205961cac5f11bc77e562da42a58ae45f91b7257158a631b95e3a2aa578ab13c6910e6d58967e78fbb057a3d62b11c4b70a8d588631b8622ac3f318435d8bb8ac3b10545f9561b9cd23a541c08f0aac330a5c19756178c6e5166a2c90e08e831aec316848f0e8158562db875aac270434011561185f6038ab07c41d29c5525620e9494ac1b16d4295560b83164bbab04c81f0045581e10982faac0b10d423b56038de2559ab00c43327194ebe37880c90a4148be0c1923e831b4ebc91740af8382438c10080af031957fe2f2864510fe21c49288b96abfb443c95855fb90e24a32afcc7490bca1d6aac9c16b07ee564a131c7550872061c1db81e1035606bc2fc8262abef1a4ca3855f382e257cc0f055f58962562aaf9d4c90c6e17ccab490b9240a011c34b93410e7255bc33b911084c700ec23b83b10276098c02e809e8a1f47d488586310bbe165c28791dea21b157c247910d0c8557c6ab79110abdf1a6439c55ed87ea0e64197516b876a45aa85ac1c72bd9150e38587930c3a150c2a384b10b0541c6a6e90b50de5413e827909108d641c2af6c76d22624f4caf3c623222a) (q (ReplayFast.packedGroup 6 0x2fde06c818a950739d4ad98a8317ee4dacb6896d2adab1044b4e56d3a5f62a125fbd5b325f65b2462f4a839cea16342f78fad17ee503454196d188220d2cb4ed5b52b552a0e9b595b30c6217b447584112d3a1ba4ae795ab2ae2249c45a88c10c9e16ec42a883115061184281854f0e2a14a25fbc5ef1cea56cc31a8bf70a4a1ba4b68834b1dee3b4c1e3834f0822107c78356d194fe5b2635a95ce97ef17bc7d68e752b6618d429286e91dee0f041e38bf72d925b3e35895cead930d7476980df228615dc2f794331e5a1ad438a89bd299a113cb04943b0efe552c1919111043e0bf25fbc41f08222fdab04c0df28760d5c11b863524ba050c19a82990536022c3bf9608ad8f15a49d756b38dda148289fd13f02554d969728c7aa0bf18f428180e90aa256f40f885b510de1f6a327c7550c6a4bbc25885730322062c32791110a12188c3bf853e9ceb39d482f863102f617b497d8c551522485445b88b5117e22ec2db91b710e248b40ce875f0a0601b403986b1191247e463d505f8dd217bc7d6863102f617b482f8a7d0ad24b94627936518a65accad192350eb6181c0af88a50b46212c246851aad6718d42f785730c9e12c4a0689b90b1a1d0c3a4911f183606440c591110a124f443bf8622a6cb18c40bd85ed01d25acc2dd95a30eb6182c9b288a2ad6703a428186312b7a14ac305953910ad4b962f680730d6a4b9282fc6350bde3eb42c6863102f617b40de892d0816485445b88b5117e1d0c2db913b245a46dc96f81f10a02140c0cc842101ca057c2d1924d0d2e4f5c39c87930c4619dc82f940d21fa4444b598c2aa0bf17b438596c69ceb39d482f86e92d91417e73a85ed0dd2417ab65c57722855b2606f936b0c6217b4b6687672d96057cb6481e0ad9b3154abf8c4ead971dccaba88bb25c231eab64d36b0bda18d4200955f2d8d417e31a936b0bde14948a185771f5a037cb6384011fa207849aa964f081626e462795ad0d6a417ca1d83c6ad8f18c449387750b6e22ec438875f2d8e140c5f586b5189d5b1e35a8c788a4b59c42d290e100961492b62c16523d539d620f8e75033d5b0e3aa844f0f215b061548f7ead7f0594aba5677ac9617bc2c686352cee197cb3a8bff0b4956ee35a95baad7b1a2435f47d98d6e1f623f7c87900aa1fbab15c4252c555aee31884130de2116c8e4924b9052182c92540fb81f6008ab5cc54f23555ade8db9488ad6b1e5c3c656b383225792b54d6a92d662bd40bf80a52d6a2c3ab59d6a9102605ec2f680a52d66476c68487432d6a2f9c318928188224a02b5ac4272d595ace2f680a5185e1d243ad96b1914a47d4b1996af9a12067ab56c6312b8d5aa640996a7814a2b1ab52d49310554af6200845aa4bb08dc1ab832c81f7062c11e807f01f612dc03551b18eb24af439050698a06215441e85b52355204e05286312d5a41a48d896a90ece204c617969d15e946c68d885ed24ba315cb15c42718454976212892d185d41a605286312d4a41a40af80a50eaa5ab431896a7236217b43cb878d0ec258ac3bb5069814a18c492e9069014a46c497d8c8f084a31c2b56c4110816315aa30c21728c15aae33286770e715aa662b969d160559ae34c93d6a3632c3c2128b02a0d3029483483c70c62582cb358797078e107cb5284010eaa07b43c8878d0ec21dacac887772362037c17580d905e222ec4388759046e1c2c19686b102220164142566bad4a59aab53c0a50c624972b35c63703ca0784b3590e10b56171c2e48487008e2ffc3308665227a444411e83b2acd718dc0f281c303c2550c8a7966b0386453c31b932f0b4e171c2e496a30766084488856a588424972b51c015047a06448a783b2a0d302943cb86e920d1497692e8b0f18ae5444a029214a6af19749ab525dad3a4974581569d82f6571ab05c5f12382455424d8fad2cea1ce49eb86770e5a5034b0581c522225a6e0c595e4ac1750342f886370b1a078c31180b12c16142a9eed3dd2429550e33186750e7139e67d6943f2221029605295431cf15a0e37490c8acd701147305669a37e0912b33c65d2d055876331866b0d7d460e332866d0d81410e2ef93129cf35a6c39d8f3f2d3a5a6c052918307760edc235873b2086071c374876d28220fec73c90d72cae3cda73cc73b03c239e417182dd2cd139e639d86f92cd639e484780452ccd410eb4d80a523060edc1dd86312d3a1ba4821815f2d465072821c3bb076e1cecb0e81e101c25a940f5917d1cf2423c330837d06e6410ab52d43906e6595cb34450f8c7a06f43b3850ea3075a74b4d873b0dd2460c0e3954508661db41fd8f3705b21be28c1c6e92d361cecb4e96a5084210e4a0e85df2d3e308c3a4817f20a21d6ca14837d23055a9623b873b06a25872b51c5df130a40c43b3910b17725a8645293ccac3b1be4b0e908ead3f102c828475187620eac3a88376ad3b5a6c39d85232cd95a6e05295f32d420294b4e94c90be655a434b873927ae1cb4b4f94c90be655a434b8637217205c40d581af00820614b4d56a1814a57cc05294c902e25a742f995690d2e18dc85c873927ae19dc39694d7038607145c881ab2d3f118c3c6569da99217ccab4869702e218dc85c9699281a55bcb4e93c52be65a6e31b841d0e724f5c33b969aad3b11c4af9569ba2224de2b4cc17129924d04af9804108e2) (ReplayFast.packedGroup 6 0x1db4311854f119e232c2fa86310822573c3ba86b10d6e22fc45d8a1d10a2202c28d848d0892168cb3d815f2b5a0e1405f836507fd16d62a786e90a0618c431e81bd0ece486c5f588b5117e22ec2d685b50b6e16242c5885520d2214443887570a561c0c380851b0a421acc07580ed10ea00cc3d0486f87c250342c680c726d6233c46585f51506193c510842702fe454cb5d8a231a12287a3edc74924b116e607485030c6218f40de84250ece07d482f87db0b7221ba566c3c11dd90f861f096d11505183643885e90ebd0f863188a83018e1ba41f090550c1a2bfc58b8b150b0a140c5f58afb19f61be456f83410e764084ae7835715992bfe68686e90c621ad42b090ff15fe33ec5919565091e33b457193c90c0e104c9a14b239a1a1ba435a863116462b94150923495ff2c04ab28afea1ff1ad437486312a8e55841508b22a0ab34343188a2d27c6289a306c6352abd0f8654180c720aa450c1f0860d038e33ec97c86f92c9e49cc9b28ade8c1b5b2c374863115f62bfc2f486b5054210443ba43e1a2861524b6586e90c6218f40de8425080e1d9caa388b5117e44ec40c885507c20a2c8338b150a0620f42d6860d089e24b457750678d6a17a43189547117621c445a913b0eae16fc8f85055ad92289a541c0c70c620e6c51286e920aa473c58685851506067c87f8b0b0a062fac83350ff818e0e6c5129055239e2c34541819f21fe419a883c15f03d143fe2c286e90c622fac38591e69507177c2fa856901920d0c9848a8310ae1f0c44a86b12a461bfc8f390ff161603a4883852b025212349a351cfa0aa031c1cd8a250ad218c48e7819f244e2c2c28180e920ce485445a88552c1a48b2913c0c70736289482a91cf033e50342c685f50c62247448f864f15da419c8fcd215280a4e7a8e7c569018e03241a1930915061f0c44a86b12a461bfc87f8b0b01d204aa87fd0ff23f203948e751e78a02140c585857327a1415606386e9073628942b48631160e17a435a9055161a559424788b319da2c2c91291e7095a16f430485010fba225c9135055818e0e6c5128b070d6a2a0c0cf905520cf342457c5055818e0e6c5128b070d6a2a0c0cf86e90ad218c448e891f03da485445a88bd2276226439087270dfe0ce41a48acb20aa4e7c57650558bde18d411b95ae95071ba42b483432612225439349d58aa214aa1cdc0c70c6218d49b58b070bd21ba435a955f16160a8490a8af919f658cc0cf42a1895e140c2b088b5117e22f442a8851108e2264295852125821c9c07280c300da0ce40a140c795064974063839b06960a84541876d038e18d43aa84450f261bfc382870b103e4154230840113aa50aa82ac82d11324d3a1cdca83018e0a849b5839b0782342422486e90df24154213936514b90e6e9b5876d02f61d5422287930dfe3424382870b0df21ba4833839b13a9419e9b292fb14cd0e6e2fa81c70c6a16347d686230a16007405f959707fe057ca4491431dee1f4c2a4839b073222649fe906685432a0c150925d878234249874cfb8c6a5742150ca830eda031c0e386350eaa11143c9925d28220fec1b586df2a96342438582a10df21ba42be8a990a1633ec311554b838e18d4ae881e72856036cb3b525d8eda11143aa879302f6100420d86f924ba1c2c2be8a990dd23c9292ec6f90eda11143aa8793038e18d4aaf870524ba1cecb36525d8c6a163497c954b0c46592c285815f017e522492e92512b7220ac23056af8bde4932b3cc1c702f618d42c692f90c46592c285815f017e52241ff87cf06ca20241c255e98bea12c42b984f6a32712248c9559fa3ea1dd2acbc58d038e18d48aa85a32cea4d5c24d867b27ae1cc431183ff0542142aa8dc341081e11829ccc563025d4d961a096d4a46b104caf451b9ac66491cad8506787660fb41f48623065a14f41974207909647d49cc40c7818e2a0c103873b20ce0f0477d5067838e18d4222941106d650aa429c12b0f92214a063ca83040e031c4ea83c11a12067c37c91b893ab18d40e3876d0b1a188c245940d2a3617d43aa84450c9e1e4c89883fb0dbe142a4e8c15f2469196e98496ae818f2a0c3b68207038e05ec83380c72db64bec9b240c78c6a163431185012b2e057c2ca959f02f617b4b5b92e5033227544e887cf0f5618c4374884b23ea22bcb3c851b0a421dcc3af87470e8a031c3b286b30cb55adeacb815f15161ad4b5b8758a0cf1db40e386352ba2079c0f2819f0df2036c37696770e7650ac833815707821114a085677acee450ab5bd6b71159565e31a81e9100b17bca1f964a840f17b4541841b033e1bb4b6e84bb080205ec31895ab116a22fc45d88bd124e21548db885110d221c440287430b761d243a3874527261d7c35995970ad203241a196c7033a0b44242806f040e4bcaacbc76d0bea4dac47888f52b2e29bc2c6940d088a193c3c98a8f0dfe5ae2b6eca830836067c20096dd02f6567c37685ed0c6256ac49388bf11761d1c3a291b710a221a443893930ebe1ad43598a8b13aa27440ce80c900de4bcab6ec19f0dda1db42f686312b56249c45a88bf11761d0c2dd874910aa21a443893930ebe1ad463d8c27228611142a485770f2631e437f91aaa81715cc25885f5281647e2b6dca912afe2a2ab6cd57f18f15b5e13d83c6ada71edc3d752cd9056117a73ac7552599))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc0b885a9136626d47dc474180ea154461c85e90fb602942478aff2216219445288bb0eb61d0c8ed8cb280eb5a9c8f287db00ea4c1494d8bb880eb154411687db23ca091c1a2885d18c2587c2b185e90e8201d43af8f1f18e12bfe2ef862d0b2d15463ed855115fe58ac687817f2d5a1f6a8aad29b18e11f660bf87490bbe18b498987d90eb5343e94d8c2295ff2bfc2a8822d0fb647940528d091a1e4a7419f8c15299205c48aa91db09361d3c39c529d82fe109c3a4844908be2e6441388290c06182c40891f507220d94a0884010eed2bfe3ed822d0696177c2a8822d0fb62bfc6848d0ea2274afc3af4d0fa3722f9a2a8d6a70fb6479494e855125362ee463881712225154611687db068a154442ecd0f0b664f2a2a8c22d0fb60d1494e96a70eaa47942fc952f030e2724638858d29924624977849b095a12cc636923b01d21544281852b10be20c422f842110ba1e4a94ed6a7045a1f6c94e91e49a1f1094687485d868a1bfc9638569084a1c2c42e8c6ca53b4a6c94e930517714a763168345253a39d43b084112b6a1dda94ec6ff0ad24a7242ec6b701d22172963c34508be20ac940c871164549665158622a0cf53249a0863702e25a3a687d3cb0b7e2b7a647c2dd2c751f6e0528d0f185e1d243ed89e513c647943a68c5720ce323cb589582a0cf17e4a6495690d2e3ee6b3a921d23b5343e8f281870fb617e4052822d1a1e2b1c62b4d0f8c62485445a875510aa3ee4647873b0b0a48b42818c8b25de1e5c6874fb98b1a462497784ad23ce322a3edc22d014a31f42b185e923ca3ee45e287db185e1d243a6875b24b2315c4528c8f038e4c2431b85f302e24d040cf943f083607a27dcc5630bd201d435d87410ebe323c78fc8ab2992449ca4149018eaa207e22293d28fb74c148f247d9914622bc408883107220df422d4395868e1f62116c0a5045a2a4c318881f1556177c3ed8a59120229e43a4842702fe0e545438d09250229a2480c0a5045a1f6c52c881f0eaa2aac48091db150d24062ef93b28fb708b440f8aab0bbe161431891e50fb617e40528a930c7a02649828a790e9205fc3ad892f1146123443684ad2d9e13ea1cac749080e486c45a88bb118220444388831072a1d641288458903f02941168a9323ca1f6c40f8fb914f1207e2fc956929921a5c39c8731120a2404b3a921d27ae503431b858d030e57949779111103e4a6c3118023150e02fc22283fe99db1a4c2514bcf8bd233b23edc22d153a029454991e50fb6296435d8bcf0e822aaa5e7ca9d0bd218dc2f98171268250fc3af88a523ea49cc54381c703d2100420d87750de229a23edc22d153a17a48f28bcf15564c143ed8a78979f08b454e85e9014a2a4c8f286370be605c49a0943f22ce06c453c8749084e1d6c45288af23ea20c49398a87038e4af40f441b1830e0ee40d848458bf205c4a06956f2992121c963422d845a21122d6c749124d08b68f280a5179e057c0b8816f1e3e17e404a85750b5a4d1c8f28bcf02be05c478f85f902de02542ba85ad20ce10448f28095221e31243a4842702fe1ba43ba95c1116a22ec19c8811101621c41ca83870eb208b4a3045ad8b5a18b42ef859b10ca22ec7ecc4112b5532ce9398c228b5b18f46388cb30c621d9c0de92730a0622d445d883d10e216b4b0a4f1f979e057c0528f1f1fb24d1ea2a93438e86476a873c3b91df53f6678f91e5179e05c40af8fd920cf2f5cb1a8d0918293f668f28bcf02e24c146248fb9884e05fcb564f1fa3ca2f3c0b78171094a591439d815f1fb218b42cd886511763c7c7dc4fd99946419c6384bcfa3ca02947ec8bcf0bf202549e29227256257f4873873b0f2e060473d91db261f0dc4823837d06fe42547c8841f04ea088410f84ab11212f3e05291e51fb24c3c8ed964526862f3cabf8c60979f1d349a392cf2ac22f3c9d9c50f2d414d1eab08c38a6875914651941d18e24b3c9398bd711761aec9d9530f9fb2532431b85f329b24d04ac3915d02f2061ca1f916726aa06dc31081c7035658ac20f83bf06ba050c07281f90fba21c43ac86b1050a0c94b5a4845814a18c48f2884502be05c4647903110ca22ecb199215033e342462b48458c6227944f188450bf20254ab792272bfa19046478c2f03c2177c3a486e90802249a422c63118fa17a44228c57038e561c647848f0b2e219445d9633033e4bee20d94e2908b17a490a892d117630bc43892cf108a2f122bac4b10aea562a889c18701320ee4889433b86762962967c3b927614b1e88894d6a47b18c4209923ca4e718c490d525d838e535a913d4c90c6e17cc0b8956921721a5c39c8677281a57c4a6b51e78a0603a44ea51e5814a031cb5451cf8f3e1ee2895c0db03c1214e2b480c910a65b1a87fc1bd084a100caa9505585f60be437192c699db165c433910b224e22948f24b238d6e1d6257fc749084e2b7e895875a95071d245754a2b8eda44c4464c3fb10eb1b84285486f9dee59c477d47a190624a4a1f0c44907fd031e54196d107c24dac54180c70f4228b42ef886f145618c437488cd119216d4511876d0a9e10443ba8927116a16ec3a4885523564b3c510486f87c21e8454186e90ae612c42fa96d52b9e1cec358871f217e502c34984f48f430f849b58a83018e21bc51586350b1a4dac46688c90a0616d451181c70dd2) (ReplayFast.packedGroup 6 0x15dc2a4849b08aa1084213860d182a0f0467d886f0dd62f8a60ac4110eaa4f4c3b687052cf118363b68af1162633ec3068e7515c2225c5eac6ff0682548253ac70b1ce921761b2880b0709126e5ea84550c62104453a84210936179432291d910fe1d84438885d0eb5180637880c90c0248f2602c1170a412f5631f849a979b1c2c2be4bbd8c621de4303851a97633b646a082551d2d2e9e322887f10e24d0c3ad4a9b884e570253ac4112d5a116c4158a518b664a3a4b5c63f158d183635a860c90bb1d0cb5a47078baa476a2dac455158d154677d8f3107721b12250c7612d690a862a69336814b1d24ac14075a3ca01d42fb82a102e2532431a8651249a1a5cb1e81ad030e123424d8549014a1284402956d03c2071c20085510b6a489445d87a28b6b1d346134551989e56ac91288ba894317dc0b894c90c6a194492686972c7a121c2c6940d016b17dc0d681850c6a02d2150c49b0aa201d48f280a5054231542fb86310e9a485461688bf1176061c423887116462f0c88783b918f647fc0d942a1814a126c2a891e500ea17dc31a86510e7618c425085790aee33ec63d8c89033e17a435a86e9054258ca250c49b014a15448f280750bee18d432885491522128461687490b6a31ec2f4875b0cb622922daca910c6218d4a298c890a0634240cf96c725da58ca250c49b0aa202948f280750bee18d43288187094231ec2be8755088a1ad437493d30a6e1c1c2eb8f312d7a342a250c187152217dc31a8651221e2f0c40f875506921adc67184db2035126e2da80750c6a47942fb80a510ba126c4b594c9268205c4926956d2baa14948ae8047008212840f09357036e071c0bc86bf0802107c51591c92da255c2515c35d050a050c18d82fc92d7126c2da855100ea18d44b58a2b2ba25b24abd4a2b94560d04376840f2b9e1ad4ae08427186d28aeb648c0492d716d42a896d5069625ac515496d8bd256ea24dc85d23ca01d42fb86350ca202644b6858d281a53240b8924d2b0242e424d93cf016b4f5c39c867722224e5405a918492db01d431a91250b6a15444b696d5069628ae53b874d150925b62a880750c6a4494b6a896b86960d0446ecd0914cd21762da855123ca02941df885d0d8a23643f58ef491b353249a08171008206aa42ec0a50b6a0efc8f280750bee18d4328885d299205c427281aa90bb02942da83bf20d5207e68483628b6b01d431a91e50bee061c2da95d50aa25b4440f95792d922a6a40fc5b523ca01d42fb8635030e57542a895cf0fd71ad45e647d9a3ea3f622dcc755088a3e322dad1e500ea17dc31a8651030e560488791250aa216d43f58a568b6b479403a85f70c6a19440c39581221e514c2a887d90b6a16e45db87eb8d6e573a3ecc0a523ca01d42fb86350ca2061cac0873b221e08b63aa8cd3045a175a2dacbd5068a5b522a8c0a50b2a01d48f285b50aa218b42ef85f70c6a19442a487d9103e15e43af8c270dd224b43a487eb2d99207e31685df14de24b4374874914fa1fae0e392088fb302942ca807523ca16d439d85510c5a16142fb86350ca215243ec85790aee55e4362875f2db22ef428186e90d6e2facb4196cd19f61be23ecc7550c5a16542c285f70ca2152437496db221e514c5278a8f0d6e140c8d88beb0dfe207c53e45b58b2a01d48f2873b0bee18d432885490ebe16d42a8862d0dd21f643f585772786177c37488dd0ebe18b431a81c719f655f437c8be1174e0d041ab90208fd755dc5388a7f038e55f23ecc6e90b6a154403a91e50c5a177c2c285f70c6a19442a4912528a61f64ab987490822249a3ecc6e90c5a071cabe920914ea1d0c20895cf0fb21bfc38a93d3084257022dad1e500ea17dc31a86510a921d7c2a886e9030e177c46e88d910ba16d41dc9579035e29fc0af8c6a8b6b479403a85f70c6a1944528896b12da2ecc2da87ea90bb23648f280750c6a15442ca873b0eaa17dc32881c7088a4f4c37f90e70a921ba48d885df11ba1d7c31a95c910ba1faa46cd1e500ea17dc31a86510a92177c2a886e911ba449488794531456236246ec3470d6e444a46cc8d911ba29342da8a5494571ba43aa81c7088a4f4c37f91b10d6e295442ec4110fb318b490487750b7622d442a91aa8ebf18b424786b5179d15462a896d100ea479431685df0b2a16142fb86350ca2029439d957f0dd21d7c3b38beb2b46140c3a48c2b0ae6309a3afd57f0dd21d7c089862d0bbe165403a863523ca17dc05281ed18365b343a49453262648244938c5302be07140e1837d01d255bc08883711c791d7e31691e500ea17dc31a86510a9202940e3875f2412215c2dd8749184e514c8f38c2a8ebf071c2ef910b261251ac0cf815f0e83106c0f24551814a165403a91e52da21cec3aa81870bbe17dc31a86510a92334c77d85d7077212b41168551037a143c45287590eb616fcade957f0d6e2ef4a298bc08aa3334cb668bb109b614f635b8f30845b334c3aa8113038e1db4222862327a61b7429e85311c5e28ac285841b01620d8ca2540758aa208b43ed91e500ea1d2421387410ebe1f642f4875b114622bc8aa913b10624c7c22d81b70802419a3ecd29b18c11d7e68481c70ebe17a456f875b067e22bc60a8831257a419a3afd1b9180d1d0621387d880eb15443ed91e5014a01d43a08c491a1e53249a084a10c6e)) (q (ReplayFast.packedGroup 6 0x4ac49e295850f2e06049878e7a95e718ac96795fd0a1a314463b8bbf242a143e35d95cc8a1b161431585e5221a313c90a850f116a22fc43e922d10d2190c2868afe95a718ac2f28c5519061d3490a8c2d117e57f4918923918f5217631585e5299257742f992270d2e4cbca6c88d917fe02249aa8187083e0efc1ae814d0a92190c0f7887d0e9247d490a8c1a85131d240f740fb816a03ec3ed8b1f016a03ec3ed828915a62174657816527264c4c88595d9114a2c8c5e9485d81f602d43ed828915a6106431b948f2ba2057c6068415209e1bac210877511762174a084ad3816a03ec409c7db190903ee14485e5102603ec20c933302be4f8c5698b1d2506442c4528433279a4e5c23b80ad159d2b4e31585e50dd21594321956710fe21c49e6928d15a6576457953e38512204c07d933302be071c20c86372ba2079c06193c315c21054375877511761db4219880b07f24f261b28384a78718ac2f286e90aca190c103887ca6670a2440980fb0832583ca47873b0df24ccc57084150dd6423a999c6e90aca423cab3841515c903ee4098289016a4ccc07d8b08a77722fc576d23121e903ee0af80fb0aca4cb458640fb82be247c48e862b0bca071c31b92f902da57440cf9633117e22ec91888710c864a342a4855f0a9a2bb45838b0b0962549407d963515954cce31585e525f6067c58493332c65204e2f282891026106497a815f2c1e523c0f0873b01b63bec78580ad0702495e8a58e94902718ac93f887d23ea179414480b528924bd40af92fb033e58cc5638c2885130a2492b8813163d4da631791eaa4af0a2492b881326d14ed630f81e6904320843bc53b3a81e050a9b4c62b0bca2bf490a88bf117648c4438864324d22c4c9cb93cd0ab22b3c58d809726d14e5e1b093cd159d0a2640985ed272e0a246339425195d0a269cb92571026319c205874d18824ecc3aa835902be17b49da8c0d0dd61dd445f88bb236e202c438961b070e1d649e6806d042e1ac41448bd2a76b057c5018a010c6e10747e8960509420ed464c8bd3164601dc45691b72c354ece633874d1882102cb078c0d0dd61dd445d88710eb21ad4b058c9887df05ec1f781f0a72f495c409862b24fe21f48fa85ed25ea057cb07921517de46e620a91b8a72b11bc2398efca68f10343bc5257902602d492b8b08a66f18bcb625257816a204c64280b518a22a0e315922324fd204e92b88130bca18c42b2864310fa47d499b9637083a0d7c43f8871268e4854541875aa68f58141da9215279a2b2299bc5e50c621594321887d23ea212c374953d25e9495e40985e50c6202d492b8af9242a4cce45f92312941495e40985e5016a495c39d87971e7d495e31b95db10fe494443d913b10fa05ec97a819d02be01b499b819f2666495a99bd1f52c654cce06f835d03c6050c0db9332a34f01948d352018c56480298fc54d18a54c4e620920b195d4bd631595d6a09f303437c86eb209d4b1e3189396a57f177c317928d075a486a95ec5e927694a7645d87749733109c0bf8b98a51f09ec788513fa27e07d2940c663004549763aa844f2d694936acf887ca47b20c422e522588020782904d2a508c147fe37f8900a3cf02c428551e582be50a28dcc6eb0ee91f8624e9167287e526402741f38fc207ca8aac54b2775444e9108e74a1eb17943a950eb8d761d62873c441078140c63ac862f0bd22294455910b224e40c4960815f00da06b2833cc41154a32bc3a4874d0bbe18bc9898c67124e057c97d86eb1819406e49784bd27bd3ee63d487589f1b4a0445d4f1f8c5e486a687c62f2c91342e362906099671adc35a8bc898d71124a084c2b880e1d9cadf8776982b0d2c0749552979b09cc1114ba784fe3c8a250d40d2d3656b224dd28d114622b489d923121d6180c32240b5816a126c208886f2536108421384a09383181c2ff95c28ea718ac32245518c5607ba250c4550aa2319c60f91d90eaa12822a8c455158e31042f2862b174d07be2f2944e816b126c208929b10de109c05a81ef0a4a307c9828bb48a4b2c8c1a384d3a53e22ba0f7c0b510de109c210929b0822126c22a8bcd03dd08b60b2933c83df2bf44e08c1f138605ec2f692b90c6a47cc0af8c650b46582c4029143295217bc292848d22ba316c0f095910a924bd4269841f1cea2ed4540834f05fa0c8c3859608816b21bc21384110936115405a873b1e163bec0f785f70aa218d420d86510df23cdc3758a6517c6061c1dc822c8c1b1d5441d455199f64dac37c8f370dd62f8c60186b50aa107be05a873b1df61044785876d10de108424d845507821d549e981c70c6a106c66986f92a923cdc71786eb03de2b848f98c0a816b16348a186330c1a42e43a995dd299205c4a06869709ca02d23a9c6330bde071cab6460d8c1a18cc2f7858d10de109c210841109362f343a99453182a17b495c815f0b46493424386970e7219dcacb4c158eda2c6c5148af101d2071c6848e752a922b8437c86eb1c551d4e2088bcd0c6621bc21384210ea617b40e392b902be20140f14bcd8f9e49443d591f5105622bc3ba84610e361d623a9c455179a4f4c3aa875307822bbc77d86b521ea3bd25e6cbcd22851836319886f084e126c30690b9182a26ac92e4c15a28615e42f7818729b121be208845b105621c494295c70c064722306d1430af2) (q (ReplayFast.packedGroup 6 0x1d45704c33859a3b4a22ec8a108b92fc62b5864897cb01d45e94bc9a7b220ba5d9c04922952ea66a08e9704963ab2589c17f084e07da3f0c5f902e61f82295c143029a03942a4852a9257177c4954aff862e39d2579c07516252bb638b8ef28c1b0644306449b8bca126a569c081032256324fec21504260fd2409c0492c611f8e1cf878c8eaf03949be42898d6e4b9a07dc289016a18f407d88130fc62c2464185850bbe4dac63b86b513fa30a40bf87490eae228c43684ad095e32042bb955c93fb1ad42fb8187267617dc2a485772062320246cc8d9164526ae3aa844527a60ecc18e83fe91b3229442ed1f52b55213689392c0902703ec14480b5228615242bc85770fc62c2463b8c810d6a17a4257817122511f8e07d87db8c7e01d23eac84d11764b1a199c3330aeb018c122455f8d261a442d2450f83364ab496044bd90be1f8c0f8439b86a6050a144c0b5051212f407d839b0aee15e42a480b50bda05ec0638c7719021ad4257912902be1f540cc40c78326031a249c493265112f655a84bc8a1b17b49f044bd80ea320a1cdc0b501f6450c0bd839b23e6320a1cdc19307350a2631f828888c7096474b43618852480207dc463016a0a243ed80fb14020d8442284bd278a48640af8187262512f650088451406044c1db931302be5784200906686c3118c05a82890fb603ec64c84bd11b232bc39d86b50a1a319c20c954506c2342a286c62f0bd21d9c205921523d622ec0af8871276243ac5e944bd8bd2118c05a82890fb603ec31e83b7077631045e9874902fe1d3495e86bb18ce22ac0e3889910ba32bc98985850c5e24bc0af93df2c1e12f460686eb067a1c9a231c0b510260a2628680fb08c6071c42e850f0bf20254144855f18f602542fc8419076e0eec5f895370e9226acaf0815f02de4cb42ba855918790a2607d850f012a17e423181c710ba143420c862b15a627fc4fe95e102de15d46548aed2432174c0c3958b187e15241444aed8c560edc61f87490ab207ba569c1c710ba106431585e50aca190c43e887f23ea21c4b198ad3251a48640c38bb295a71794321887f10e20edc1dd81ef0e922c8c5d5450f81f6118c0e3885d0e76143420c862b0bca143c5698aed15e62bfc6198bc90c864cb443f815f10e24ec48758ba895ff1d2457f942920a2057c20a960f18052f262b58c3295e757643628cb320c12bb620c83b707762bb41dd874915fe50a45e4815f2c1e078460180db082a08648a58f7c95db30cc5d490eb15da22b2569c1c710ba1cec31585e5221a2bcc56985650c864cb4b01887f02be21c4b07928d17c12b4eaec926d06be2b4c36291370df25a0a579c62b0bca44341db8565265a580c0f7815f0e92583c5f0450f81f6118c0e3885d0a1a1064b4b873b0c56179431e850f192e2f9462d8c3f0e9205fc94681ef19d62bcc82c4c5b992e18acaec926d06720d7c65995510dd6302a5f2c62b076e30fc3a487eb8ad607ba287c0fb08c6071c42e873b0a1a106431585e50a1e1fac2b2864310fa21fc8fa88712c664a345d9cbe506be55123f5d5d924da0d7c36286f90dd21fac864450f8c5617941db83bb0aca190c0f7887f0e9221c461b90eb1755118e28680fb08c617e404a92270a1e2ecc62d8c7ba78a48640af816f0ba6577c9964c5b8bf218ac2f283b717e21d2460f8767081648548f588bf1176057c4348871293606b25f8c5f90c561794a14892f03de057c2468549255d2ece287855f8aca1ba4ab3450f8abe0edc2878bf08abf02542fc862b0bca4f1490c816f0ba6061cac5854918f5143e31585e5076e0eec287874d242a2eac45d88712799143e1db8c210e92357a231c50d0c56179407d84630b2a1cec2af850f18b62eca57fc5850c56179431e8afe98b718ac8e2862b0bca15ac321932d10fe057c43893b121d62ed25d9cc5b17661d9c205921523d622ec0af880b0872583c9d883af18062f241b282190705143e31583b707762ecc2878c1f20360a22287c74d242a143c5d4501b8b0a18ac2f2863d183e2ed43a4817f0d76406a5d9cc5b0e9a30ca2afc62b0bca44349b389bf137a157c5d9835f2c1e037c0af816b265a15242a6814d18ba4ac40a44bb397da58cc45f88692506057c0d593b101122ecc8a596428abf0edc60e87490e9a4a34a2a88a502be47d4b07963317d9118e286862b01f6157c23188d9192e31948e2d215117e48c49344463876e118c5f8cc3f0e9a31922afc50d0c56179407d855f11b21594321887d10fe47d443892152c664a345f88c2106be1074b02455f8c5617941db84632af6157c63dc64303de21f43a491f5242a3082231c6370be62174af996992baa188423191c48a1b03ec05a850d02be05c40b7923918f64cb498785f9012a15d42b2855919014c3e2b2856b18ed4ac607a8b9098f718ac2f28c83256231ec2fc80950aea32242a6864310fe21c49468c2d221e4b3e5918bc2a56318ac2f2855f0c8621fc438928d158e30b291cc62b24724cb49418865117648542b28c50a47318ac2f28c551906485445f92310c8615242af854d18f632242fc80952be9143607d80b50a1a071c97d819f10ba1cec3cb86f90dd6434a57fc74902fe4a340f7892f15e7228c25e886c95a71594b01485da44e561a286c0fb016a21745698af315fe1434827cc510e9a30a257fc73b012a) (ReplayFast.packedGroup 6 0x395472e8e570732385c7324cbbab9256ec17995d91cae32ec732c2651cc932ee65d86ab2bae0c447338cbb2bbe1c3c7314e17861e385c65d86ab2bae09aca848d21060a0c440288e591cce577c15a8e63023a149c07755d9ab920bcc11295d92bb61aac8d955df89b61b12aebc5c90746575aaedc37f1d295636ae98eff07960f5475a550fab1a3a5a176c2ed0d12543c8da55d985e65724112837f1cf919a6334917caba70f2c1e88eb6852702a43678292844b1a3c8be8225008a0b940f042f3ab923a64ae995d907320bcc76255d98d561a3c122800922f90bce34782f322f9575e8c3824500ce175aae9ce5b1d023a64ae495d307320dfc76255d38d5609141e194890d861a2c76b55bbab92171c2ea95d3074a56ec0d683c2aba7572435386c10d163aaaae4c27b04d23a62ae3c0130016027aadecec904923a7aa61c1191b4d52d6a5a94c3059e0ae46e055bb874a09aa400d66f00b24c6c08847bf835213cc05144ed89da1b12077c0ab235203bc3df87fe8fef1fdc40095b58466001414852778c4208120aac5eb24ed02360a6814903ce0784046808102a956be317967ea8d3057ca3455a3831e043c1014d358b2a123cb4b8d34a3bb05948ee93928a5b15dc296559f8be62114a6c5597889a4c6aacac171291d296e1a580b514b540be1cb83709ce739cc1bf902eab1b39ac1bf8eeaab17007c00880e2ab0f1a5c5ff50d18e2a1c6c868557d82de05aca075539885e54e2abdc5030b0a522aabbc9cb136a28643a68956a89b1794a2655738e921542a5bd4b70255551eaa38e84a3fb112c0e6938d21f617548fe556f851a1fec118401d803e007400992f6a2ff45fc17f914aaad322fc91893f0a503083c940917c82e717cc0b995d2aacf1cc41b941f9837a05fc21481f8aacb19fc43c8495106e1fc2a6ac55b2979371ea6a8dc6aac3112c0e692598eda4962268c5b30b7a134287bc1cd0eda43dc91b53dba05a4f6c828555f999a188aaaec1c1261d44ae0b7912aaab70edc5ce5551807e08a2aa5c1c104015356aa594d5057a0afc6fb54d5aa96378416494d4aa970b2c16682c11bbd371eaa58dc71b860b3ca6a4dc7858a371aaa5cf631b9a0b0c7bd55479d8e095c77a44b9a37e12e2a9cc351082e11da864c855227643228a2c6290ace191a324c893113a215491886470c9217fc2d78528941f18ec31493c08feb16342c8873e8f6707042188a0f08323f34a15941f02ea02ba30ac7550f2514b607f955b0c2218542a085d303f912f62ad852f10f614b425e479b8d164d5c3614669801a00241ba866904890bce0268ecd090201146d3803f1a56012472d8025041a05441be8ec71dae3b2434c879b1d5e02a43d98225054e0bcc76986cf228a1fe43cc829300a601541ea8e1f1d320c9476547b3808a369c0248e5b1d8e0df47648ed70d321e6c75780a9009a3b3401f8d2b004a091c13a825f2a723b4474c87ad106a132433f805500f6059424b479b8092396c0a8820d009a3b340228da7007e34ac01282db044a091c13a825f1da23a64264867f0d3e015411984810fe21fd441b879b0f6612540628078aa7b003400583e905b60a943378376aa7301347668481007e34ac0248e5b004a08340a88ec70f32097c02a8e98a28b14648a25525838e468aa90cefd1d8e11cc7765511906243ce21190f2a5bb4b740f154e386964a84a0a548d8bca523223cc79508f148ee91d91128a5f215489d852e897b191c32485ff097952f6315864683eb07dc43d81f4a96318ac9365249a4925442a50d4b1078151a62ed9468a52f176c94b549b8bca59122ccc5dd0b3152262fc956ea75b15749d653798c6e4de2a41c48929794c0e2f69302a6db17749b64b978bda2e5a99cc17d267145160199144a5ef4d5497b545d8bbe5172903c9fd240d518631592230ea55156315941daa7221f23efc87d22164e4a0fac0e90ab6507432486030bfe16bc0fa87df2ce512f62d984bc8a5b180c32344bd81d212f4296544f8e165012a25c60b115148f691e8886a84b156c0fb541d8ab6191c0fb887aa80b11249e953fd882247529fac2ff22fe0be29d1c4152745371e1638dc6a7cb18ac2ed91eaa7c700840088176a4ab495486f53d98b2616441ba53c58bce504a96fc7cd24a244ec43f927f0c064b7a9d1c6eb0ef14cd62f392f483ef215489d80e903ee07d42de9334a72f05ec0fb537d8bce1d4a9b3c5f92a5d323e0228c8ea68f179495c53338b920eca997d21518a14ca637f9520a627109c22f530f8b1e4fd2979c17b27954b9e2b88648a5c33d647c782bb1ba14b0e33186750e794ac63b0925ca55f44e404f52ada2121de294bc6270b2d49b63b386eb268d49a631f91daa4cf0cfc1a28882a4c7215489d860b0c0e4e8a91cc56d00e64b0a5f8c5e517e24b8443f5227891a4b1a90cc1072c2517462e8806a8a5f03a429752018bca4a5c3a951c586865652727c6e90a3e1204979452f9c9e16f429751378c9221f48fa91298c564852886c67b2236499a864c0e927452e4e0b28b929f532e6c3ac4f85a7e2472c8754d859b0a3e141258fa8a0cf0d5c9d95059a7ca166a818c61f03c5406e2e7818524c50a262f2862705113df63218d5fa3962c8a685c3530a5533ae1e88eba98f7189c0b295fe850308dc1404c5b856a3ad21eec04b07b908f611e806a987b)))) (q (q (ReplayFast.packedGroup 6 0x47ec01181e3007606b229ac06901060e3c3ca85f70c6a39949b5809312be4dac0498e650aee152425c89e9190e31fc64686e90c62140c25784cf1922177424788410e2a230a267d36b0c6a17dc0b8808f29ae3dec0f081c7256628ac20f44b981f62db45b58b690a0612bc37486312afe17a435a8b6f10821234a644093801e274c4f389d9268255fc4ef40699cca152480080690cca083c10986730cee1ce4aee809326d61bcc0d08999131226443af898a8343037c17e409380d2020c1a58907016a49ec4694069a4f6020c034834b20020e3c3ca8a5b012603ce29a8a6a81270d2c0498d09260a03cc0448f51147103ce05a8a368113108c04440938696291c2088d09260a2a24ab88a7b0ece06f41b383df103222d49398aa681131d9c20883670e92022430195c3116e22d42d9935c81131d241ef928b14a22072034c5f70c6a0e3c3ca8083200239944af80891cba56e4abc809301e6002400a818501f250ec5558e6d00d6172c53b8069066903ce320814301e6133c8fd8f65130e0782044c5f7071e1e5406f81a1260a1d54a97844f0112050cabe92b28113061c31a95d101be39942bb936b0bee022409b807d26a639b40b581a523f61d4414c84b90c2e03020d0c0df01060d1c31f85f70c6a0e3c3ca936b1cca257c67680931ef6022409b807d12f239b48c281a123f60a6406086172cd20cc43c3832c99db037c9b585f70c7e050c07c80f319da4acc0b891fb12f33ffc4b889792afe25d2676c6352ba24dac2fb863f1456013c2678fff19da03ec4e789b7084650dc0de8e6699db252c4ad957f129d013e06f936b002205bc10f804f094633b48374a2b81be57749a094992ce24d64515495f83824c6c4af8781261d40061a080829ecb05bc06d81e29cdb07140e18023030a2e44a0781ad03a6050a72ec99b016a24e23a0c7411665296e1a38a5b069628ca548c77f065d1f861a48a8c8e832f1c03a8bbe8107020c047901a8a63071c3a0408f8c6a39942fb94c91f5a05c4aee943f2c2e561c33b872f15225602042cc8300ea2dba034c7870f0a1e042eb80b10c4614c428588750ce6008c03480650661020e0418e5d0fc1020e1c780850fc2400404780830f2a18d40f181e1038e070c20f8e6d230a5684332820f0ce61bcc17e4e6d8e7619d489e8e6d1fc63fb4139837f1ec9400604c8f7a8fc302141c787950bee18d480d8fad02e25774b0b93cf03c60784b388677038e444420f94990fc20bf49ac828506320c74800506f8d1a28aa801ca3b00ea2a32800d3bf2b221e4a027c04f23093ffe4f589f900ea25227a8c0b514fa1d345374ce39b4e04546954a778efe02c453b862287ef3ffc801870d200102468a880d0810b17dc1c78795010a4acc0b8901a810b0e3c3ca85f70c6a39947a8815f20de4dac26e809109ca470439d808503c6484c1fb8ce32a510fde111873b02be56141df85cf030241f41b883f708364e12042c5f71ea2057c732906f09ca470439d8091010a13741c787950c3607140e381c3250254a41df837120fb40b47b8c37f1ee132ce03a8cb2a0df3dec80dc73b1dad3dee31a85f727a93d4672d8e5d834a3b1a5cfd1e70c4502de05b81c102212ab615d8f4c952318d40c28a9123092aae11c805d27492a8e0b896170cee061cac08b9d02e2567c0b983b9255e06b2548c18120352a163bf95e694ef4454299850a8a6b02d451a41fb83f614d2533ca6721d241ec386907c94cf41fc84387192119295e52b947d28f63ed252bcf5d1ef60abc7a84a4384e2456a11ac02b046a465c6e44a2d85ca52ba46ec685059a53aa20bc043015d0cf6542833d082a237219ece5d15222a143ae873b20de4254056846f082e295c813833d14cd1d7672e8a910eba1e54555475d8eba2ab451686b714ad28b672e8a91015a4cfa3aecaad0bca2a145168a770e921d7445291f51a1253e2516caad150a3974548933f08e228b47e681e10c6a030c55593c3154528b6542920314864f74516815f173d4cfe5428e5d267e2a429eeca851cba2a441db933f8e761064a9c8a67082a41425cfcaad0bda2a1472e8a9125ea2e7c55551818aca191a878d10929492a168788a43150a2ab4a488aad00ea2a8a878d0f11cba10dc54850f1950a43c45218a770e9a2ab2878ca8514ee397454892912301397672e8a4327ba11540e0939d267e2a14383c44b0e0e43c2a7cd1b914cd5236213886ea7bb4f7472e8a42a7bb18d493081c127ba2a149f3d24508961db42e785d52a9655243c953dd954649cc460883121e629da5e4c62b0bce2f24879533f94ee46065558aad1dcb1d24a464e9b8ece4f72733c76706ce102c9ee4e658bee4cea72ec0b51559110e221931a9c2f1134ad14cc5ab7e49ca65fd167267d32ee31991672c95283e2a694a5141e21ea447c48127cd1cf6a9f8eec885f10bc15244dfa302223a179c6cf29f1099628984c509290896ae495bb05e6089465d8e1704ca1cf41888cc50d56137c74995d72bbe1c3c74644df998a1aac1c08cbf078e0efc0c383991dd21a2c26f86c2997f11bc73082ed1e151cf639e8e9a90671fe441944df8bf2137c2eb473d997e3aac176c6c50d16056439886c10d5217c439e42659c2e08941328e7d1d4e0bb41c08e9e8def0a9c37b4cc5998a0e649ec426584ca3b941cc9509002a466c79b4e17844a) (q (ReplayFast.packedGroup 6 0xb5417282eb1e6e3b0474a8dbb0d9e2374054919c899f020c049804f00d20e3c3ca85f7103e1db40e38d09260a1be4267873b286e3cdc9fe86e9188512fe3b684bf0c45166e789870d1e2914f684790930e1a422226fc69f0d9e137a29ac6cf015203448af8290897f11243b685cd27b24f4c18583fe8217085410983fe812712e4049804f010601a41c787950bee18d408581c7103e104429a8171097e55b229ad2431702177c317930516aa1d24a14892702be1bac2988b48821712e4049808300d20ce429a86351cca17dc2c681712bba023cb0b84bf03c61cb40e08aa3021514d629a84b9012649ec5b045358972024c29a927b1702343c5ba45358972024c93d8b810bbe18bc90a88b711761d244388b551646443c59b44cf82e24de225cc0b5010506ce0bf93ca82172d845aa8b750846101c35a8fb8810b042c06180848363057c8f5409380d2020c19c96d4810b18b43749583040e2292027c08300d20ce47328549071e1e542fb8635027204fc0a0936b0aee4e9c0428179030e06c402780fb012612e43a481b289732d5c3af8b52836703ec0858b790dd225b2085c5df0c5a1ba4a14892702be4892049cb7516fe2e045aa85e90d6a12bc31d858527c1013e2fb838f0f2a06c431a8e650a9201a4041814126d615dc09c93a7010a061c0c2813f0672042c5c28a05140e310c21380930822057cae0918525661bac0278c0e83634dac2fb8fad2682003c267410b830e175419c81b102be1ba40858b8d196a3294625842708221164413882910aa47d48aa92730dfe5014639410b82162df461d8411153506c60f181e1036e071c2008339097206c45c68c4b036631ca25ccb89188e31bc0d9c427198906c62c286310c76140c0d8883d03661d9c5b341b38a06161431886e9245a318c2ee848f095e0d5c42086b9177506c631886e9109222d428d9273091e318a042d4d9035a06cc0af816f010a024c19c86e90c6206c46508ca516fa1044281858517d61dd4ae08c631176109c0e3876d101630ec9e489aa83631ba419c810b171a32d420881b110ae217c42a91f51062224c93984590e4631cc21386ff1202312a0d8d1550dfe0d4c1ab914b182e0efc3628bd91202086435c841f1ef1042e318859926c2219430388bb08221de2049cc9b19621044a1b85dd23d6166c3b3886518d222ecae891b9181d021607d808516ea2e0435a8fa92505021619c86e90fb2225439383570d8d020e0348e650a920e3c3ca85f70c6a021409c936b0aee4e9c25c8082810b01a47328549071e1e5431a863f012615cc08584bf010a2a546438c8d192250dc37485030b0a06c40cf853118b22fac5b981c103064e74ac244bfa91217dc7d6808f281a585c33b9184810b18fc2fb838f1cca18d43ca8069012615cc08585490e7612fc03a85352b0a060c5b68a3b16a2140c04285df0c621d240d888b7033e14c45ae4535830e1d5488781ad09e2137493d85d70e821adc68344bf8bee1cec049863f071e399431a879500d215cc0858c830bbe18bc25f8c29030e443c0d684f10a7a2efa25fc749251a22dc4528c5123ea12fa085c54902be05c408585350b5e320c35b85df25062efc885910f114a4a3461445af80ea190432d85030b5d196e5b68c890dd2490caba876718a5190651d833d0dd2490caba876714f916be31885af117e22ec428886910e24ebc941819f069e4b3a2d7d27b0c6201d404286e92b56177c90a840128ca2d7406194848a6b05c40af8a95190e323464894370a0606c40cf8535242a342462c45358a0622d445f885510d2166c2d7967324f62dca0d8d63301924bb4b59410b82e20ce42a4927b02162a546438c8d16e63244a1b86e90a0616143938beb112a196c62c410b82e2057c04285df021651ac43386e92a9d042e2ef862f250641648858749114a30a49e6910f177d024e2fb838f0f2a01a419c8e650a9218d431f857d0126042c04186410d6a06c42f4815f02e202143af862f2506416443388650e92226445d8c290e4a47fc99741b18bee18d41c787951cca1524041863f0c821ad403485350e7602142c285df0ebe2dac317863d179e1d440d8806d26da22ec99784bfa37214c40cf41b19b1a06b495981b1097e05e49f08c288ea31b1413d827d0355190663b807516d114d62fb8635071e1e54034808f1ef655b40f092b3038e0d3c20f4083990e31fc5b986e90c62020c1ef8c912baa55b40c381b7038e30c462c84291ccd0f7e31885dd091e29842cb80c310ce21940f0884f117610045de40838c62057c0b88c910bba3002034c38f0f2a01a4041809307bd020e29a8069010639942a4838f0f2a18fc2b9927b0c821d4403a8b6d1476140c1a183490dd218c40cf8b331a124c145ae8b51081648543a488b5117e249c42a88510b5e30144ea4641952a2dcc6468343069203a40cf8bc71a124c1462c8c310ece102c0de81f908520d9c3bd43df8a6a01a4041838f0f2a17dc31a8e650afa042c3208a95190e2dcc1a183490dd218c40cf8bc71a124c1462c8c310ece102c0de842906ce20841ef46418a6a0e3c03480830f2a19043a8ca8d0fc22dac1a18bbf033e4c14684904e8c8318fc1c7879500d214d4041807514762da41a183490c6217a40cf8b331a124c145ae892d16a1042e0e0931b030607f408287850f0207ec085959b0b26) (ReplayFast.packedGroup 6 0xabc15c807b0dc60a9c0998a611e023b241369148826704cc1118db122024522111d16104461a6c8814133826632f46d087191d1a077c0eb870d1d2e29dc74941698bae0e94b344133906e04cc6d08e8f1d163a04036816904f611bc0ec875109ce4aca0b4c46f2dad04ce0998ecd1136369a055c8dd05760abc03d82a713121a740b4827d015604cc6d389d51da104ce1368a43044636d2055c02d0d061b3c7408da11d1e11bc13d8a9b1d1a099441a87f906c604cc70d80ab27220a5254dc13f06c509f6555869d1dea237415d86e3054e09f4521872a84fb0a9c4ea41698d3a262446e82bb055e0a9c0b4827d1a563444a968d3884fb0a9ca818a2d1da105a603d8d2500f61a7474782a711ba26241578e810576368413e8168906f2d5c7408da11a4a11bc13c813b06c51a764c488dd05760abc03d82a70d3a12ec26484c3153620dc5abcb570446452c01f8d1096af09b41398d2a906f3a046d08d25106e09e401d95c701c52d162f985a495372aac34e84c9131223741578ec7145a34ba41bc13b027e34da34ec98911ba0aec157807b0d3a20dc74082231b4d20de34e8989106e088c46e883705761b8c54d8dba906f01ec41b8e7d06221c34749483780f620dc5518d24906f01ec46e82bb1b421a744c482a702d33a1409d81688d3b262446e82bb00f61a740168037180a20dc157826f168920de1578b571a551a7646e82af00f620dc34f8c01106e1a7c5e3807b106e1a7c34e8bce906f2374157807b177a30045de8bc700f620dc5de8e1b061e39f241bc247106e2374157807b22822faa602cda103b239525f5c70d17d630067408e9904be3b1a5f5cbc7179f39f41888e92978f09b412e8e9c906f1a0c41b87f0977b2a8c46e82af00f62d145ab826f04f22aaa5abce8104e63b1a5a2cd251a5609b4697498991ba0abc15c807b0dc62984764898904de09c412e8d311e0a3a7c551c4c9005a1bb4ab249898dc601ec4c48a6094b70114528c2a72295262615394b31311262e153911691bb01ec73f88dd131601ec73f82a722f23b0246ec2a700f639fc371889311ba1caa4eac68f22c10fb6153803f229501ee37182c1056a0b346d2807b1a520fb4551480180b6068c04d47cb862620021f6ceaf04f204ec1538a2b02d311bc1b1407b95460ad476086e305820ad47578a2b08de01ec1668da51d861cec3cb81d90b45053ea64873a80f70ad41668da505823abc3718a5b14560a9c0a7807b0326077c759846f1d825b5c0b48a50844b12ec5ff41698d2e011c38c8eb9027e2d120a7c1d9044901ee15a82cd1b4a1b8c51589d5056a0b346d2804700560b0475786e314b628ac153837f15463ac4760846f07da077c03d80b100a6387409980e280f711bc1f68159042a011c243806d03be02c4ac3966501c612ec2ca813300f61ebc3e58169029e466c0849193073201aa1f6c3ed083d089612c824b1d7608947594aab9d0a2a8e15a8eb295370a9c8bc869922c22a6c449826d1dee0aec7594a9b8e5609b46d54837906e1bb424a4989931236b46d282b91b6d298673f8e9105723a1a52dccc1056a3342528cebb056a3cb2515ca2b0596316a515cebd05623c1a502c279034a0f1a4eac1d91cb126ae01f8f608e7f19bc348841f0e7e18dc0e3916c93233aec15b8f04931709b4759498993123af415b8f0693130b3c15d8eb4930f45b437d4979897602724b6c2a70df1257e15388930e56230c4af8ebd05523a4402294751e6d257e15382c1055e39fc46ec04528ea3b02461c2a711261cac7578ed3056a3a0402294751dad224e44982c705763aba449cebd055a3b4a395cda71b6e0abc6d244d189a205521b4c74906d21caa433d121021121862f093368e8310940de874090bf1a1c24b87ed8fda0872427c63703c521269bf809d0076078a3ecc7d90b31211607e9314908343bc2eb43b1876e1d541d848218a064eba3afc1830ebd1f86388871b1a091f66430885522a91dee95281948ac712ec24785631b664ef478d4779a96e191a3afc0fd22391d060b281b48dbb1b742854725891e196e3788f1c8c83494496645f78842497a2d7c62b242a22d445f913b246247c42d987528a7b501c20b941e899f21149a043ab842a08441d544bf839a1db422583fa88b31a8436895b487af00b468b43858d121bca10dc453021e1e4c30e86210a8e174c10240d1a76e0c7ca16408fa5b61912041c40708262fd2034c427084a3092027d27b0c6a0e3c0348083009e024c068821b08220ce473285490f2a2e145238b670dd21e8c45e8899269e1c9c37f86b1097e0e1431081c3011e0d3c73a873b26a20dc41df902c870b0e3c3ca8069009e020c20886350126034410d8b85148e0ce45b387a3117a22649a786ff0dd239942a487270d6212fc46088311176202c45f8851116a1d9c3188b67170a0ce473285490c6a023c1a78b8d0d8e16142b98459171218ec281883d0a420f5c0619319070912fe37c841f011e1cec29e421b88220ce40e39243170a291c37486310eea22fc45e885111324d3c37f89011a1212fc5a685012d8d03460418069071e1e54267838f011e1cec2088f0b1112107c16a82e505d63cdc15385af1d823a546dd86cf043602a414887ff0f761ba4068408f8c6a39942fb94c902e25774047869703c258f420f834f256516be1538f0b1112))) (q (ReplayFast.packedGroup 6 0x13cb0e863b0022006404e81f524c2192422990e30b9205e4a1984cd119e24c448b840706963d242118fb8899b1334485875d11d21ad428644cd80e634e469984230d6a26da0fcd11d2a9617243c0943283eb013c0088019013a58740d88675003e198c08886490e6e07d4ad9895b11ae01cc35a8d8c83eb19d433187372c3a233c48680e91e92392204ccfad1421024e4f4809313ca17940d884cd11ea156c04c8969091218ac321887f10e2210c95189d703ea247c86e8bdf02f216fc4d087552312560c4f041f5a4f607d2049c9e9012602644b484cd11ea247c03889e90032004404d81f50cd6198c93086c1078a1adc6bb41f5899a23d404c896913d206c44a280e904fa247c0fa89e5097227a20fac0e904fa247c2c784890ab607d40fc842910fe26844219529254617e44eb427d8bda09f2266c099141a2794674896913d206c46c588450d6e275c4d085e9095e155495e88ab224e4b042668077123e263ca934a0d813206c45068ce9928a03ec4f44a0d99d2275ca9b891f13ae27a450689e11b8b17c47d64a0da4c2276c4d0854d141933a64b489e90aa6536c43f8871257a49844d041f9890e4fc4a6489e0813306c404c891f03f227942ac89e917db179489b409993d237144d0817d0e922fb42f68193013223d40d8863b1bae58744eb84af27be0f046744dd793d206c46c589e50ab218aca264dc5813223d44f4926101f625126d8c5a328ee53025f6c09911ea27a40d8848709121ac435a89d71b16025c4f284fb0ab217c45f64a0da7d24fc204cc09903f2247c4f487670c9227844ed86e92d7d19262f78fac83f3024c4f4409993ca06c424380990dfe07e44f094c9123e437c43d913b13ba251422987971f5a171c3c841f993d227942ae93f110f621fc89d887103f2247c4ee894508a61e5c96a9661134107e6982927b1342251407481f8813327a44f281b10aba044c24384890c9227849f8887b10fe220442a8843113228344eb8db1123e02642fc857f09ed36c60d8855d13ca19245f6d37513c119264f489e50aba121ca64891f21be192443d887f10aa210c5068fad0be2275a506c55d0bd21ad42578bec94131144964818f24ed27ee77f95d31dbd27760de9658938b54d4a5a443b88764b8a4d7c17b20bd25368af94fe9143228422d4925a4e623f20d8ca0d03622774492894d13f627149308089135d27ee68b8a08924b27ec49281b113ba2824ad989c51a2f1db4687c635038e4c3a505c5e108224cda504cd0f13f624945068a0b0bce18ac3a9887d23ea282490a89c4941327ec492876d12e618dc63d8a089a1f28340d889dd016a2532676d583114a47d478f49fb93f6013c50549fb941a06c44ee80b5129a4c6c0d889dd016a25342259261138a26bc458c4070ece1d2445841dda89607724b9c1cd261d06c667681b1015a25cc50686750cc61cdc338866b13f61bcc3608d078dd2544a676cd07036333b45058a0d0bca06c424394c91f5a523c49285c902be4bd492d894c9a0f06c46768a0b0832341c0af89fb03c219d433187370ce2551437985650dd242fc09f857e9a0f28246768cc7141533b653281b0931f18cc85c41b1938a06c450486750cc61ce450684872982524450541b1804219d41bb89c5002219ac33180190b2a4b0c0d889af06ce40b40568973048a45f47cd8f6b049208647f18351131d06c650685df004219d41bb89c50c5e1d9c2058ced0362165496180110cc63414115841d20a134168168f711ce133b64e2840b0ece28342ef83b7266e249265ac2772aa129860b2817d281128ae5158a609913063cacd4c5b8a923e5c4f74c478c32175a602cdc51bae0ad46f64c0385b60fa4ace4c0184e658c25f7c62b2ad248524c8c9911b692fb69d692c097d7045c6884be39a5234b41e88d3087df4ef41f781e28c8305f403985eb0c8206725f0c0730d6a15bc93788ab115a449c8db84d0978f01b40ce44c182fa1d2496584c126e114362c2850c95cb114c81d4ae18e925172532c7952c02171ca194a6381fe447242cca3514ca01d453545f7a9161e8a079c04f01e6300c0798a63168e17dc42c819f20c621145f68be124e654444604a638bee03cc42c80fb181117de07986e90df2298cb28857d181203cc42c819f016a2f1c70b8b46888f043c22340f390b203cc488891315c217d40cf863526d6194450f854906961ba45748b5724c22b643a4808515ca10442fb95c081e721640794bcf862e0c54aa54adf81ca1084aa540f3a6d61be456f8a650dd2067c0799261178d2b7e9b5863528422b7c0cf834b0df21ba47698363048e2f1c1c482371d4e3bdc13d826d04f23cb47488d3b0d3e1a0411a4bc787823bda56fc19f069618d460780b5169207049308be315be1084211954b03fe2fbc08185cf0baa2ef654293d295bf1d242f68ade96af02d4559485990b217d43ca943290b321649488b4690b3302431f80751805155e0748557095e05ec42c815495575264a3a4a9b969a1ad45a346e78bba123c2a584af0dcd27560af953a93133b6c8f18eec91bb05946f3489b9cfa095c752483784aa39f23a8c5930b1a186ca15469d807a05da1f7c04b09490f961bd8ec4852b01dc604427d80e206f41f742238bc21d02099d4a9015902ae1f2837280f702ac03d8aaa815701ec055898b1de101ee05588dd0576) (q (ReplayFast.packedGroup 6 0xc3c1a886c308fe12e42c08559044e361223fc97512c24fcc4874377a94249aa0f7cdc5013206c421b8377122e18ac3a489230a9a07ba1bbc437013206c41bb89b10e9218ac2cd81ee86ef11fc04c8419086e07342f281b10c4e43948f0887d10fe057c42588711f9a078496a861306ee030c281854d2d6620344bd447f8132024c48d8dc5138e10dc9f9899e874307d404c809303620e841e9891b08fe02642f280930c56191443f887109124a34876899f0e86063c8c4849198f6271a23fc91b137e154ca6d887f24a221c443d85e50c76121c23f9261133d11fe9b892cb0982132466543d3a4f607d21d0c63f0e0d0dde4d6892327e627fa0fac093128206c41bb89570ab202640fa80110042007c00c890112761d241d041f583620ddc4ab855901321bfc4a581f507410dde0498d17128107d62a686290b6216ec321885b235503b690b94bc81d71ae496040998132024c4e781f506ee490c4ad80eb13f2112449089b72a6e490c4ad80ed07761df2076c9e9084e1e5c78c40eb8126273c0d88099140e07d41bb84490eda28642f184af097618a462d8503118e18ec243847f0af6528c286887b10fa21fc37f87030e02215442589010f26538424889b70e8603b4075817f0b8216242c5849319f10dde0fa80991b1627e450384870ce2198c4c786f30dd24d2450a41f5940e06c404989cf013207d450c89310bce0ddc4fc964110fa442c498848707a647049c98a1487a7121c00886750042198c39c88c102ed0dde0fa8a19140e00443318377142a18dcae8822b1336071c2a686291262179c281964110f621f443f8855109649448aa86ff07a610640f380c32d650f4e33a89310bce008448089b706ea0f04a2d83cf9db60dfc742437783ea2864503935b140e123c24386710cc6057c97d899b0df6196a0faca07090e19c43318cfb26d619244cd86fb13f21c9450a40998126273c1bb81f50c92106404c81c70c6a0084a15437783ea024c4e78099126227a468787610c92282c50a41f5813206c404989cf1432242c49881c70ab61db49878625263a281c43e850310964ebc684899a8133242c04989cf0362121c010809912b603a40fa8a190ab6532450a93f110f644ec29794250dfe10848ff89b7162627a4a0284192ac650420fac1b1121602644ad80e90032007c08886750cc6192439b8e2e8133024c92189ce812707d41bb8a190ece06c42438a07012606f404c8931299228542c285db141d0266374862b0ece507493f409383ea1d9c1bb8a190362281c28186e90cc619c4379867501260f2431d802112b610dc04c843f247e0de449885c90bce3eb4b208a1510fa47d48ef87a3079e0f4c81c437783ea024c3248a150c6a19c43318a070de61e543748487284222e44fc41f58362163c1bb85f703e912e635a86b712dd0dde25c80930c920f2400886750042198c1bb92c327c63ba473495db1df602b48be44b983ea024c243866b0cc6532425c877d07761b04a9b92c3112218fc6598f309123121ca64809309721df41dd9537076e07d40f683c9036255dc4488ee5136122464958961135215647c244b983ea07b404981b1003e0064088848729920f2425c874103da0f2496195770ab22244459c0e91c5d22465f7833c8e8319d401083b708720ddc1d7459b8a9a27fa0fac09303ea4a4445981f5836207d44ab858f8ab22fb21d0c5e50c5652e20fac093086e02640fa843f1f5a0e8405686050cea198c39b83c900420de4008841d04564f8c68243a18cc619ac36080932a8210fc91f81f50792008433a843706f2121c00880190742026c44885811532163c84b90b7207e0f2c4c6841d20f5163e35b94828743539404941f5a94e024a04cd22f0127233c2c781f5012602642cd81130e8207b446b93670741235e03a834b09724bcc491474181321d0493088b3929619c433a86630c921cdc379966c8e83026446787408b370264467858f03ea166c3a08d8b24c2235a2cdc0751406362c47e4099919e163c0fa8093036202642cd80751406362c8a988e88b3706f421284071829026646781f5012602644da8d8b11d20d2cadb89ac8133024c0fa858f119e24942118749128a0d2c415887124a222cc2cd891f2b06176404c459b8bea50cc93d86352aba19c4331877f0f021bcc7778ecb0b364a3c1e248b3890e12244ab85f5009e243496588b326e12496879882923ea24946c59273140525161a5845e925352949f889fe924317e4abc95368e8349844ab43a183ea0e842f88a11012624a42c785ed0e82255a1d0c093120a06c400f80190eaa3224acd8957022210940748e230742389a48fd0f32bf620aa467c58f165a024a460c5f1292d22ce03693888b1f163c50c81b11166153450348b38b1e28640fa8dc517de28522c7c58f009e24c22c7c0930b1e22d4460913b106248ac4ad926121e626da3aec9570bef01d4501450da946216c8aa41f5812607d43cb81b10a1a28644fc855929b621f48fa858fa4e6281a286c767080e5874aa190cf23b252fa0fcc7670c76140c2fb41f5812607d4027892113f217b432489f32b663c7c4a488bb24c221c494689a883eb024c0d884af03ea07e432485550a1a03ec35a894f1166252a286c63b12b6285450387670c6249cc0de957a899b3e3c70982b31fb507e631a955d01fa07e20fac1b1095e) (ReplayFast.packedGroup 6 0x21b6244848b0a7e024a15cca5710da0ae415582c51ea90ae67b182b91e9921b652b947d059650ba42fc0b30549177631685dc855f217c1578a53055a21b2529c2af1f960b0c6ed42af858a0b1c1578dd893ff294c4ff44ffa76e13fa4ffc9ff1eb525de2b0848f0a3d124e03d8ebc857f25dc2498e91057e36da4bbce811866369a429c85312ed190e2f286428b4b2aac2d24a9985520afc6ee4a0f941e3d9a4bbc97715320b345564a999b860ad46ea4a53aa663d3c1578f6e942339cc7b94a0f9f760acc6f24a0d9ba23d9c1568f5893ff54c47d949fb8a06156a4fac70513e71a5437949ef8d6a00e21d8c4390761272e692824d1a4d03b62b880ec937715c4a5b90de936315c4393400d9312003477d91751361003600689899dda3b6c4c4837d1cbe204c77d49b787ea46641fd49b19dda3a141c08e5e935b15c42b28a52801b3bec8a7800d2c6126a6024968d0cc245f2494c9fb2b1a24a41e68eb08cab18d432a4105820a43ba4d0cfe904aa3db24cfc62b24e615949e3498f92c2255a4c2c1c125f125ee3b683fe92ef214c7b18fb705663782034c06916b6108c5b348938e1e1c5c769472b91261caa4bacc0505760b347a7444d831e11349dc4973a9824694b57496f88e23b624b4c683006612524b0c961023e049c68d49619a56047470f49579d9e34dc0908db2929f14ec2be494b8d0209646e447ef84a6009c3f7494980f636dc75e82b31d2124ee34782710d8124bea33946d0bb61784595492b963e236456a476b8ed21dac910941a9253563476e4921a0e6248481b49258422084c197492187aa3f3a48fc56521e21e8a46bc8d71ab5243e7c69128921b4ab432149058ae22fba1b0c1bd06c123d6346868b0b49143e35a850e91af235c7d148ef8bde5162474c5f328b1235e12c8f44919f108c61548c78dd2428c93948b986ce40a2459c25129e1224612891cf29e1196632c94e6904b53ec3ff47bd904a1ef4069487584ea08a2051c4bb01451a760d2869c8e8313243a045918b221634897405380a6046c03c486d855637da42fc85f10da375415c8dde90db0b3c15d8fb490bf37847db82b71fed214e42982bf058e0ab47aa485390a637341548dda90a70abc1608dc0905f457440985a4904317844c248178d221fd2406c58d2c4117762ee9288900b20142b485651539201654b85711931144e2898e072156145c85945138a26430428a8e128a27144c28c8e0a8ff71b4405494f50ff60a423dfc5d52bad1df622590f68e8300b4ab247338bd648e22c4c62f0b111c962f6945a807300e442f43b1830e0ec2383c5ef19750996341826489331a1c24c42f3855e0bca1cbd53d180502ae1cb80aa87af01b41eb470384fe1efa373c72d26411836227860c8d9b3d2c049465b807e3002327c2e72a5917de17a94ba817f02fc43a45c18c62393a2d8c5f50c9d143e2f5850e8b370d0c429458f8c7641a22c5c4412bd916262ef892e8b0315a48e2457b83a244c22adc62d26c1154e31792148a5f18cc402449980721262286c3b708ed11760de862b080e1172260c34b1732117c301882f2462505225cc2752c610fae31b84aa845f0014001822f1b91056e1f5815b229d124e16082c71b410dfe1bf8f90892353341d0c3a10e221c5479643a19da61c3476840af83820124107942d03fe4b8c2e48177234602bc31b8663090e4c3c9eb85a486ef3cf4795870f1e71086e33092fc83eb49142ea923683df1c2c10d41b188a61b32049c09303e902660af9346812706c40498419038e07bc04c83770742523c31b8fad02be079c2f880c313de1794315864310fe49449a393c312450e8604c81ef06ee06c40498419002200841d089ff2786030ca9281e087431064008802102ee078406193c31726248a1bbc37703de17dc04c41b186ee024c04c81b12b2a0e843be80ad2a6e12445088a0312ee27d431886bb0dcd1246049959501320ddc1d0877d015a54dca4d8c5b125221fc43884b90eb10e86049959506ee10640e381ef03da02640d88011003e006408883a1120a0cf42ac932d02be3f340f086130e650e8633a86632b2a1cdc45943779a2e024a0fac1ef013207d41bb807513b507d61bb809903de07d41d081b10c5603ec47a90f50ab621f4425882113b50e8605a819e83eb3424049c093036202640fa83a10f2a124c48d89cb0922024c04c81f507421e544e58fad0be22fc44df4493939615642f2862b0c8621fc4388741251a267a1d0c09313760dde0f780b5013107d60fa81ef013203ec1bb41f58132024c0fa83a102be024c04c81b1090e19d433183d31396156439c932d1182271a1e9c5f528650e86338866306ee583c37d898d1e710dde0f781ed012606c400f8019022223bc0748e3083eb26fcb0e881683df02641e9809306ee246c2f681ef139607d40e086352aba1d849ce8649133e271c3a494270c5e560c0af941911490dde0f781f50132345c1bb843724b626d42e487491f5a28448f281f506ee106421886751f9a184c90343779a2e07bc0fa809913ca0ddc4da874907422844ac188a523ea280c91a8d09132d0e8631b876d12e50dde90181f483df07d41d0922f012607bc1bb891b137e10dc4cf949d29ca23ba23fc74902fa21b21bbd25b0b923eb4218895d20c6480c0f780190022027431f8099036219ac331837706aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17243284f4b8c5e1dda7a4c635269619427a1cd3b1a4a0b346884d7b96162db40638c80945328a450d47e3815200aa361c4bb0d851cd63aa87e2874b1cd46bd43a387460e92721c0df0df135ee83d8d7b099241d271dcf431c8638ea2a0c03f22f91226244848b0a813d0e7a18d9a9c7738ec08c8ff29e87377c08f8df29e3b004ca014e43824a045c7214f1981664a1a78ad5bd1d0d3b062b38bbe9d633ac47ae8d6b04b23fd26a8cd511a6117462ea85d09afb01cc69840d381a63b226bcc4bb0b0535466d681151c49235e02d8d508caf19d42458c030cad20162b788048e6b1cd483b84cb1af11cd626184c51af90fce46b83f3049a094c6a543f39ef235f41258fa286f343bc88e4205a1de0812069cec11c49033e1f9873506f1000e067800301a53bc605c8edb82223b6c8bd4eef804e01e276fc1251a6d3b760e181769db7018408844598ff21162760c11b1a6105a602e803b027a05a2758ceb11a96096c7bc4eb184ae09546be4e73897615f232bc4890cad129e25d84a69ce31e7c43c47099ce21c24a754e71806246424a5c001046502860d280a0805700aca7e894a9003138c8ae44ef9e86528a1d2c3a50bad05a6400809f09ba13bc0b44a978ae22a5a72ece5d2da6014a4d5c69505d226aa066c0a7019925a68b880d2819b04640664495a33a0872048c033012212523dec033058e14643de89689cdb0a9cb1f4a978aca2a5a733c611276939960d281e0819b130c28a867f01992a5e2b58a969cbb029c08a80ca9cb32bcc55d433ba4ce0cec53442358d3e08d272ac2a701c5393e15383629c9315845524af395e62c62705cb0500ea2bf25f2cbe517b5381e6208075189932ce0de8cb29bef2c2403a8b10945328c403a8a289bdb28f435a8a469bcf00ec9c24cc5884a33126edc6e916d5376662c80fb16b9375ea828b6a9bab01ec7834c899e0e322474349878abe261a6e8c2c71b55370e1538dc29b9b19848d64aab8be6445c5558b449b87371ca3c855f22b1370697591b897c32f842df92e4853f446c14f4db189323bc26c6c4751e1929e6235846d1fcd208e3748c86855b0a9c15482ad1d0e4fac6d647639b1a29e2215c7650ec610ac3a387590eea208c33e888c9b1b02245434d8589b61afa3d4c7a925191d6e2b7936c89a7134c3ad429f853e0fea2aac555095e4dbc991852888bb109422e4235849608d2218d555086125be43694468ea311bc4b7460f8c1e1d423dfc5cf0f7d0ebe21c83ae839b1db40e6494b8056252a4b4c51912d1099601682649ab7011c84847cb826a1f2a2b1c5950ac534d625d8d3488ff17b423f40d18426034268dc1652085343eb2387a299c702d450d4beba82e338c08d8bea959b11545664d058abe41c267dd1171b6133e611b8357050933a63ac871b0ee9332e5ca8a8512012e462818b9099772e242578b7c8f1f122424586568ed71dac3c74cb3884a07ca658c4d9013d130621384c086670a5c1994b918a964dba42dcb91276515362a6885b248132be2c6855f22dd216e42d86468a8315040494bd18dd22f42654c5eb0fa13266049940e992f18ec9e04c89859a36b2198c6a506610cce1999618990712bc2a592e898cb4824a2d4c5b88a613fe61f942d012613fa61fc45303df07bc08785d504051e463cb8790839b112c0e683fe98673a6476882531a55305617d8bdf05fd302e8fb875298071c2c049922081d715540754bd18aca1c8a3e8c7d128b516062c095a72d8d2e0635b92b50b7e56a258ec5e5123d0ebe1db83ae921b1c6c79148ab8e263fd21adc35b2529213631587670816243235dc5e50d75203e203884c8efb30cca0a477982423b1a381c3430ef1195e2a3809288fb4ad42df92d2871f1df4200847d170222ac641865718ca0e3c6578cb10c561c0c58e927f10fe4944219876d268e105439d815f0702302c0e381e1101e3a523bec47d170222ac641865718ca1cec20c8f0a8e0732c41c78caf21ea21fc4389201187e2c8c601465799620e3ca488cae88fb195c23e46bba5ce48344a24657871e32bc658865718ca10dc7728c3e8caf112c23e923f083217543be895c871f0e3c23ecc1519050e3e1c7929117010e3e23e8b1d18b60e3a23eccb108fa0cf462d8657192e1c0c5e886bb25551c0e4558c83015a316c77e447d9156320c3818bd108fa302c37c86eb06860d5476947039962044c0388c5b0d6e50cc6a08efd0e063cca23ec8ab190610741a8847d17a20d2462d8ed888fb22ac641879508f9316e4558795190530ce1a5923c982b22ac5c08c1515ca0cf2615c34b2541305665888ab170207040d88ca9182a32bca6a8887106256c46058d092922319260ac8ab170249846028c3f18ca02246584c0588961db40e0863521c607d4aa585cf2a91300e9828bd0915702d4658484d8bce483c3a945e986060be42af968a80ef17a435d90eb00ee213445548f58c6617bc9ac88f512e503ae2f5807701d5300605f8622905f526441796312bc51fb633296ab12e51ece2f796710abe25ca218c7b3083210c44fe44998fda12625f6c6730cca1bd25efc0450451023e2f3808e92eb25d47e28c0505663dba596d0271f2209546ca4b1387764ec2556c4c90fdd295e52b8aad05620af47574aad9d020aac73f4a579d0e3ad41548ec894a7589452996c11ff9294ea3182ab1ecd) (ReplayFast.packedGroup 6 0x2de03b87950c7e2a6c03b8795016e071c3b6841b01fa07640eb85ef26f1075e0cf86eb0e761bf479b40fd80ee1e5405b841b033e013c0e386eb0eda18d407e85ef19f6261c93e8ef707822bfc1ef40fd816e071c31a81e300ee1e5420d819f009e1bac200947326021dd445e889903ae044438580fd20d5075e59a88890782240437f9523023a046468840b78f2a01dc31f8a9b00ee1e5405b81d703b218d420f82f705d6036407086e50bde14bcb57961728a659d43b4850b10191b9631f804f1bee18d439d86e50bea194479b8ed719a61c4453b8f3a8dcb1cec37284a51bb6375a13ecc5910c2324205bc04f00ee1e5413e83c1078e107c1a780b68dcb1b9403a8be118ed1b964118f5518fd02de31f8a9b0eaa18d45f586e50b1a17bc4a7945327163bc476d80b7046e1c224a7d14317d61ecc47a894f0921222639d8e2e8e1302ec2278a910c451b9639d8d3f1b76048476b427d8f2a01dc20f82a7009e18fc64b8a9b0ef22cd444482d505ca039477b86e90dca376c4118c5104fa36ac74287091d65325e31f8df6982f1ad4600d5cd1e95252667d894897fb576c7744bd5863622124a4c94919a20fc25abcd2b1da209647404b559d9636bc0908d3287bf3d0c1ef8db6966f1de41898b359a5e36ac08a8e2295e3321c07d8b6a9537400c54a47799a5e1de46d549878b1a261a3d3c56f0d6a01cc3d3926e92bb0c8c4ae4a7396d2343c5b549c1a2aa25d642e885690b3524c41590f283e71bac1a095cb03e6180c9254851964202d455e4847960a02d455b47e3968602d45fa45098dd21bac5a480b5181d0f7e08a8e2a83fb1e8c21195be81fb24041e0407780ee142422a87e301fa107a0e5c1c101be078c89081fd039604e41ef47e380ee418c284c45500ee013c0e0939d078241ac22a8077009e07049ce8c05083e0f0431a85950bde32bc08281fb0a124c3428dcb2115fa022457845098a124c341f7450988aa107c153834b1dee3b1c69786e905ca01c477d8e85223236c20fdd40d228617bc324858d038218d40f196af2c2e168c06c96ab0e9e13544204105a28619240e086350afa1bbc3f681e302ea07ec87181052a9507ee2c681c10f0220340fd850906f10fbe5408aa7011229ca03bc04f0a364dac22a863f080201dc29580fb15e62c841f7841f160a1e8c45a88bf10aa21a43f18b252d96177459447e381be155628184af1a150fbe03b845526d614ac07d8b210dd2106c1f784d08a572af456291232b9d0fbe20d86f926d6115431f80fb15e62c842b083ef22861cec85f43ef88aa03ec590863f26d62bcc2b0834108361be42bb83ef26d604fc377873b20410fbe22a80fb16422c94281863f26d62bcc20d86f9038e18d40f1815f0ab62ca42c68cfb11ea0fc44ba8cf9078101de9b5845508020fbc20f80df09a601dc8a1814d0e760d741e386c51ed901de2a4857700ee18c4374855516fa2ddc2f68fd911b2249c28188b5166a16ec42a835d0a551556b648cbb16ce2e243d18503116a22fc42a88470a5603ac1ae8b3e80ef3d8c5ba8b7f16c21ad403b80890eb22cdc5aa88a3114a0d74227885523ea27042aa44d3a6d618d422a80fb2b6605ec7b18c6323e61ba463988592d9623d43d9882910ae31bc79684610e2a45521f7d36b0c6a071c20d86f90fc6214437584d322861cec1f78d91237242fc85888bf098a21a49c98b7890a32d245a68a9b2b9d1f8e20d86f926d6115407d817b23e61f8c8a18c17071e32942b0882c8fc7106c37c81c726d6044c31a85490aee20b46078c170dd2163467d88f50dde34ec1f88e911e5a36dc3f18ebc87e30fc460045ffaa36491c8dc45bd99c628c228dc63f080206fc514834b0a3616dcb4e8abc8b6f02d47058cc51641146e0df841b09a21be428d91430e761bac79b451b837e106c26886f909a7152441644d196ae2ba20dfc63508aa10042de841f054e13447b080b50bda234446a8a39147e1d9c93986310dd2282c45a88bf1176249c19e885510a221c42dd85b70e8e1d148a187590a921acc6f694531482140c64b85290a3614840df870100664d8c06544d186961184414910b272617fc1a58461105247d4ad5834b08c220a442c882b24a2210c43891f5104e21547b185ed09a2134c4e087590eea1c345ba85bb0a52514c5bf4859a3ea02d4ad58f628b7b18d431f840108361be42de88592a3620b441485492216450c9c9833c905b1154375951b1dee20b41e0889917aa24022dec34b08c220a488593930b7a17fe2a4856922860e3a2dec82b24a2210c41491f50b7a46e407984d1169916f64159251105247d442580b502f6055407986010b7a326ca298cac8b7b03a42ae8827105217fc89d926323ea16f47b58bfc8bff03a4413882910aa498c8fa85ff2ce53db636390608bff17fc9d14f6b8c064e8a07ec0df01f90f7e65795ad041e084c0d0439b82be0f7a07ec0fd073507de2ae81f69ecb11244bd4f6398d2471c5c24f619512471c5234f5d854e107a7aac0731a7533e667c83c68e4f225c3934f5183824f9a268c6b500e615bc2684cb382f632ca6ebcdd721613d3e6958ecd09923b42430c76710c11bbe0ec852e8b2f18c41c74163ab6220ac9288871105247d488585ed0c5e4cf4ac18f4b250a1dd491a859702c61d1c3a2876502aa1bbc4474df79bee2ae27a6c63521c6)) (q (ReplayFast.packedGroup 6 0x1d345954851a06e473473b484990920ed41dd8af490932b541db8bac908728741db8a4a905b057c8f648179fa640f2402ca310d6e30023ebc40b21291dc67fd96871fe91d462058750853b494c3a941d196ae1dc4692825b1d1d006e0e8801b05391f3e5228b8b0f9b01c48ee47c197ca2cf23d9c5e51ef91dfe1288d268ee32d5c12b82551a711d461a482f68e9f18dc2199381271a558c0b685b6886318dc92d84310b923eb239fc5e702f61f5c93f46578126040432b4709a402307a23ecb6708fa2cc2383cc470f25195e33186568e072adc63d8b6688cf119c82946ef8ae21c0a372c3490c031d4417b45bf8e1a40422dbc5c70e9e516214ec29d136d0bde6c68ec883eb07d44ae84be84cf153c17b416984ce05a2244c4892385165e01c8eec8b1f044c402423d832208f2233c46714f1155601c87968a9b18cc3d940af88d602ba295c8170e7d146e314854c8a1f00e4764450b8c6623ba151c7710545134e2b28b20895f26044be888c87e3283c54c8a0c87df37741668f5887bf18ac60543ada28a44248a2856710fa212c30041f98c6207e21d0c07b1e710e6e3698614870f4eeca5842f78686032407485030256166c3e08603219109f62f0921e81d71c2cb61403981d600e20eacde503aa408a100d2ed0a4107f66c18d190a32364a0eac5192015072ead98b7e80731cec01c8f3e837f01cc9cc4195ab66291a094c62f2b060eb49cd40eb807252a205bce53022e409a03bc84301d500e605b80390c6a1e5403b863f009e37dc48e81c118b600ec9a240b7807218d43ca8077080202dc9b5819503da03ec578882318fe18c42b081bf19225b2c8a187070dde23d43d98c8d028207540948dd90ece1e8c0de88b503f207f42c74195816e4dac01c86350f2a01dc20081952d96450c38386ef0f6605040ea812903962dcc5398b5c83971e5403b80b7032a450c0a0936b0dde5b2c38381d50c6a1ecc094841f02be152447a81930bde3eb401c806d05ee49840e58787078205e47f588230dd231dc2878c80825300e431a879508360fc40cf40b7832600e431a879500ee01b431f8401040207b40bd8a9b04fa18c403a86e913ce27a49928c910b1a17bc8b380b718b21d9c0de881b135e30c464687550b6204a205bc5ef007218d43ca8077038e106c3b68caf033e032405b427d82f607b40c9863500da321c4ed89d9264a17b49bd8be1071e06746148c770b1a17bc8b387cf0fa61eac2d891f50f8a22bc6bd8ce907bd080601c879500ee01b4200819504022dcc5b58ddb2b5617b431888bf0a16249a100c6350bde01dc8b381930aaa450c27294c12d56316a0cac0390f2a01dc036840104022dcc0ca8b6e840307ec31a806d24c23d4413e85ed032a31544968c2c83f718bc2cb412f81924c243e1812e832b17b43178708816f33446f38db68073065401c936b0c6a01dc31f8401009e02dc2958851016a2bcc374856103f65b2c3d9914311ea2174592814110ae12bc28183a10a5107f6680871519b907ee1cd8b28837f05940eb4195816e00e49b5863500ee10040ca81bf0bde5b2c3d99143197e1bbc47a85490282075424883a10efe203405f872b03f6134c20d8c091826270460741fb971232ec5c28975235506fe0ca80b7007201dc0368401037e134c20d873b0df2142479b41958f2a02dc01c936b0c6a01dc036840101f607ec2c685ef2d961ecc8a18cbf11ea15240a0815f03aa12441d081950efe1f343e7862310aa21742808b752a9a2dfa0fdc19300da1cec77d83c704fe477479886b516f106fe8ee8b8c816f2b9401cc04f016e00e40df81e38c7e28a205bc039009e18fc200834b037e02dc5628b210ad216dc20d86f9105a2ba205bc63f009e00e40df834b080211842ff8829016e47d420d8fd90b6e2af20dfc039009e06fa0bbc5ef22ce04a6372809c8073013c31a807724c2155425d85f50ca23d4427280390252288c5188089144104a603b8635009e155425d85f50ca2139401c87951ea2107c93083c1038201b420083ef0dd204a45448a7b11ba0d9c19e81fb195e473481541298c6a3d4493083ef0dd218c47ec85ed117e249c8db88690b7e066c9c9815f03f60cf201cc7950c6a3d4420f82a7009e49841e086510a92070403b84010696212428d8039160a07f457b40398dd20d2c0e0806d1fb2236445f88bb117a57043e3880b113210849a7942d03fe080437f85d501ca1e4c09487610186078c0af803d2aea0e1c0bb8039195e415a424c34b0c6a01dc0368401252620ac763925105d64b721cdc39b03ad1c260b2939310c6346a1f8c58d19f60fc442946fd8532563a372c05b00be447a2aac1c10aaa006442445558382212478e8009002e01641bc450b8b7e4bfa1efc55d23ad0bdeaa581371e99075e31885990ab62194303943c820b18c40de89ae816f30f45594077816e1e5403b810515ca4dac37796cb0c6a2bc437487b303ae071c20d8949033d075e578936b0dde5b2c200841f1bb21e8c45a885503ae03ec53941d798fe15546464105809e1e540829261078241aa082c0770f2a02dc39d804f0802041457886e903ae106cb4441d79bb209f43b3936b01f62da460b8b6e820b2c4407d8ab881fb057ca0340b7816e49840e0804f0f2a18d403b8c050782107c83585ef020a32bc0fd91cd1dee1ba462891d11851) (q (ReplayFast.packedGroup 6 0x17547d68caf2c0e2102014c077005202341da83b701422cfc56b817b23e659345ec40a180ee00a404683b5076e107468480b9083a18d41af80df2c1e59349b593f903ce4f8c98086c522220284024814317aa0be205cc3b701725934076840b28fe1b9419e40ed95121f3463940b9960a28c41a4964d08161cec07687d680ef00a404683b5076e342403b8bbb17b62a0c56b4077805202341da83b7083a342405c835f01be583c307815f06e21d9c0f1840b05ee18dc9aa801d03ce4fd41dd81b7051611f436294951d621b8c050805d086a03e4786833502921e0c38585490c1a44e41b285d907c6213440e8ca700ee32da17bc3b7125e51fc2058cb9123e0e3a0f1cd09011a0edc014960f02be0dc43b3835f083a0ed4595840b27ca2ca49aa801d0776134c23e8b19292a178c371884c817302e40f1836908160bdc1a48aaf0bce247c553436996ce05ec1b441e3960a1d4451840b98172078c0b2947f06e1078e19e8cb9171a01c42b8862b17f102e65828b29146224145954029817200a420e80df03c6023205cc0b90052583c0af835f083a037c9fc808d076a34241c9847b28fe15449aa83bb0d8a0f0c3639335299d15465eb9335167511ee5dc933516610e4e05c80292c1e057c1af841d01be02341da8d09072618dc9aa801d03ce4fd4310847d292a1adc23d447d82da0ed43f99631250226a4a4b81910b8e10d441d447b8bda1b8c21a86150dfe0c8c0a1814900da1524390889d112e46dc43892c503350f0e20590892a8645d430692f6877718dc06f85f10bd21fccb1888c0872702e4014960f02be34241c9840b28fe23641c7439387264114941439398e24cd45b140b98052037c046841d0172078e31a81e70c42595205cc08d076a0edc68480b915aa2b242f2840b123e2b3a05cc08d076a0edc68480b90816243c49540b99606179435b8759115a48c4a518afc805300a4b2680b9011a0ed420e8d090e7659f40f18b6314721f3459841e383c608b45db41e382f64c0c19e955917364e4a05cc029011a0ed41db841d1a1202e450d8ab715621d9c20583930d6e11d460094a9158102e6014863f011a0ed41db841d1a1201d405c94a908ea2bf40f18acf07271adc1a4840b0ee102e6014863f00ea02341db8d090e7602e457e863f00ea0ed41db8acf083a0d24205909501db11d47fd40b9876a0edc1c4833d1086288c2058767100900a605c808d01da342420e83b500520e4c5b28a45167a102c37243939a120ed420e802900ea05ec1da8aa526061f02014c5ed005252443158a39053a11f2014d33502be078406194910c5649fc43f887121da1d1c3a2875910fa212c39f9335005216545f895590d66258c5da89ad0b8103b604683b70712107468480ed145e21243a88b0281db342404683b7076a52442f28ac91abe1d4a05ccd09011a0edc1da80b901da52441c987cf16790e4ea3f817b067a4c0c5eb40eda9221d9c1db838910922c9c35b888c817302e40768b630e062d92076c17b01da2a1c9818bb881db05ec99a8165067a4c0c5db40b9925e2c045118b031592189c2b88f7c811b107468480b907760234076835f01be583c9aa801d2c9a4fe40af816d239a0dc41c98af716b64cd4626439387860d9c205885108d61d2c4ad847a86e30dc463a40ed811a0eec05c8d0901da30941c9964d18990e4e5418af681db0eecb26808d1a1203b45c78a4716ce18ac2b89223297903b668480b9011a03b4a3783bb10360da663a8a8906e2179c2b8815f0ea61ccc43e8c63109647d46349227238103b65828ac514622cac076939e811b0eec05c841d1a120da41af80df2c1e0074b2693f902be05b41e1808d0aa217b42fd8b59169e24f4315912927de0e4a2fdcd0901720da41af80df083a0eec00e964d27f2583c0b683c302be02342a89335136a50ec97b455195d6245c57a912927de17943158393917e51440a6408d8c6e4d5404683930e9215448f68809114a43b22a8cb65128215449f7963887271d2499a8ba12aee01b4833408d8f66216c3a4874d0aa218ac48d87eb0a92023457d4369877659341b48d0907262d64a488b4e8727342405c8369072617b41dd85fb28c2381a2fdcc2314da2fc499a857121be30740af887d2382212c8fa848d258e1c221c9caeb29222bd21b4c3692c9a0eea1b4c7491a120a9c42e817d0bda48044308b6512a22554522876710c6091c45b836708164a342fd86030bfa228c452847f102220641b4880923ea0e4c1f183830eea1a8c36787f70d0a1e92431d0b5167921869008d090e9a218a42ec0b91a1248043d9485b9dca2ada3d9c85d16050eee05c94a086e32c1499a8b668173107405c95dd299248140b896ab2a861a5c0f080e117fe0586a4491108173013c05c4129a39a05841b840b987761074684812910c20d7c06f960f22564fe40af91cd02d606949fa8143029a02e42a4885b0f6623bc5f78c4a91df0d9c39d840b20691ece9968ee5175618ac3d9485b91de273c42d48efa65a55cc61041299a1222240948c4d295a2e3c65c840b037a10a43178e9a8253064c094884918921adc3b3888d88163002094c74908161d340948b8a91132d94434cc7510c701d463348618e761074b3e873b077634244308a8917760d2479f84751dad21861dd8d09240229b45d1862b0ae21eca42ecac315ea) (ReplayFast.packedGroup 6 0x4ad420e888283eb020c21b819a82f306bc0d5819f086e07d40bc85a483eb06ac0cf81af086e28d449c89350106179c3a9887f24a221c43aa843903ea2d1c5a692f725ae45ac44141f5a81a10dc49a8939146a0074b4d92f6835707d40d5880f01050d8693c875283eb11541b081f50722297a0fac36102f606ac04185e7114e14f20d5c1ab084a142452f81f50a5e221a29ec411252514260d5842508aa0e4607d8bf4835710840d7923303560d860d79261168507d69be8082835f07d40cf85090a7a0e440d7842708462d0a0d7c1f5035e142429e8391033e020c1b0817d0106179c96f88a7033a117c2e0811b024e547a2e0ca4914bd0e460e3876d035e07d429e8509033e1124a0883650b82171c3a1817d0106179c3a9887b10fe2044928839128b6109c0af8b4d26f24fcc2d245c1810618fc0fa91da8a7b14f425f91fd03ea020c31f87968aa70f04143453d83ea067c2848083179214b69008bf48a1312245ee80830bce1d4c43f887103ea18fc5f4934321d91226541808288cb010c62d41af83ea06bc2328bdd09122b945a04489ab66067a232c1af03ea16fc5a080fb17d106be04185e714c206ba1c6c209041a0e32218c215042625fc3b683fc835f05f404185e70b4a18dc21881c1035e0792218c431010648045a6443183ea067c041841127890d865e48b42853b480404141f5853a020c0fa9201010652445ee429d97d20a741b08637169a26644cd843f0a790d8604185e714c2169219dc17d26150a760fa8be901060d845fa41f5853a020c19d843303ea48045a0433b8106179c5f4875310fa21fc885925106760d8e9c985a4867705f404185e7291e057c0cc429d8106179c3a9887d10fe442c92893930b4a57aca4741af82be0a740cc41ab8106066ea488b4c81ff057c99a40f7838218dc2c781e703ca244c488816d10cd02965a080a5169903ce07f848881e31044287408381e203dc0cf8083009e13440798b4d033618d401c95b30fc6071c22289010c1e1c2c92c40f381e6142405a957f1691066e02784d10336142405a862f16821d2468d419b809e03cc26885eb0c6a00e45a68be92b66109c3f181c703ca057c0c6c4110fa1020e0278635007230140e0926101e607940af818d17ea2fa4041842319522ba20c6c5092506482c4328bdd031322ec78f4179a8fe2d0a07bc0f12c9a521a078cc19035e0cec0c68ae706c603c4036815f0bda05e40c7819b17ce1eac457928c81e30cec0d58a69031a2b9c4ca8997031e2f9c3a480f10b8216946798c0c81e3063c5f3836302be03c490585a481e310040c78be7132a265c0d58a690312219c0c68ae706c644842f689852b5a03dc078842102860ce423287a9033d0d8e0d58a69038206345738995132e303419d8189031e219c5f3884f0e9233cc2d2433ba4c248fc9228be7033e02245f9418d835629a44ca89970bfa07040c693a729ae303460380e501fe16946088b9110ae442c2ee41af8bf62d2a0d5c1af0356067c2188bf308460cec5f341af8356067c2188bf3080606bc573833b17ce116cb528c18835f49ec0d7433ba4c206be0d5819f08622fcc5a58403035e2f9c2188bf30356067c21281bd0a5a044c22793050676554c0748c110e16185491483631fdd06be2188bf30356454c0cf41ab88622fcc4ca899703562b9c0d78be7183217b446e874d251a16945a588a5087e501c404882c835f10dc2fe41ab835648bc5a541ab88622fcc60c874d0ece102c5f383b72ab6061c2d285df0aa64da445d815f035606bc03685f90eb6301a218c43115ce1814aaa85fd8bfa2d2a302cc190c0a2b1c5f346058c0a2d2ca46819e8c0b10c49218ae68863044c0c98605033e14b42188c188c0b106421985fd03ea2d2a2fecc190bf701d46064431969649845348be717f616942f68431251a067c457852f88221e82296cae70a5a16d4ad98bf28a5b11540f68be71696067ca468c188a131694284852f0a5a024c07984bb00721fb42e0d12125ed14bea54852f0c6600e42c688e111c607040f281e702ea4e143c084168a13169407984bb0072593437c88f5033e1ad42848411210914be31980390b8217ec85c85fd126a05c403b852e8bfb17ec31980390b1d17ee079964d0b82067c5f08ab3180a498456d808915b1170605a964d033d14be29781e08b7f112c0fa45a58e760e3c37c966c88fb0ce423e84988b1f05c4a11455189a6403480b870f2031134e26987190e26407a269c5bf201d12667c587170e3a431a23ec7150e3e42f223dc47b05960b246db447b9b420b3c748447991860aac2494435886a0af41658ed2886b3a041628e90883b0ed430243e38a3212621cdc9870abe18841cd86f487870ae46e380b3054a59743828e748777445c2d2439386160c243c742cd9d2e3ce41668dbc86e3102c45c4101820232621b7c58f152e392454e43698be61fcca4c963116890d7ea34826286b703845fb435181b21bf217bd25110e22e5a14fd4911471078e4bb89d50b3102be0b2882080ef01dc9024029805210741ad80af083a00a400641618e323fd2076c01b2236073c01183f906de0a7a05cc03908f102be014953881431cb42eb408d8c52189c1c7407782e250340b04029883a00a49178351288210740148437294218dca0f80e1038207947e8860f08d6438c05785c90ba6)))) (q (q (ReplayFast.packedGroup 6 0x19d43318737002219c4379801f025a00a400e898d211e1b34ac58e1102120b0c11383552041007e33186710de6008401c8093090e0044245801f1b1657a42b990fd281621b418b8323132603f413b9610825b27a44f0957f13ad0086010812d0356276a096c0210f2e198c33886f30cea1cdc049848b025a409c869834b0e361ba486788fd26ee5872096c353025a0bfa1a9c0210f2e198c33886f30cea1cdc4c690d285ff198c33886f30cea1cdc1a783531326237c4858d0711f904b61c9833900421e5c33186710de60bfc3158571282a21fc443888110e220c43e4889906be0a9c1a783630dd24d3c4cf89b11fb61bfc368878f051e0c3c07287fd1f6239c40964363940e2c8c4b8435fab620072180c4ef17a10bfe5018021035719d433187370ce21bcc3cb924e80430084071c6790cad0086014801f0022038c33886630dea19d4049802100320bfc0d595190e164e04480837485ff00a433886630dea007c00880e3131a0bfc23981ae85ff19d4331873721a506be0d78108816f02dc70a42f38382066a157c75d14310ab61a9801c853b221c208929e852b18ac20894e284c70b2c7b341af86aa089a0d5c029003a0044331822b10a5067e23c8dd4833700e49d041999a120072084c01d01060e4c6e340fd855e0bfc00e408d811a191a052c07b1e0e3ad41568ec881070c044e2801d81fa02940cf801d076e556c835401d814a067c07e801d245e020a00ec01d014a067c20c83628107020ca4883911699029622a80fd003a020c08481990b4a439443f8871083e066c92180a48337020c00e845512d6107a052cbe9016a02920ccc0fd2bba05c431b8455003a020c31f841f11d21cb48ed4109810604242d985e501fa115400e84010106107c315810b24862d32085c4272b890426041801d0802504c07e92010ea6221c418845b08424c6c5a640fd803a042420f8109010606bc04185e70ea621f443f910b24a24e4c2d2810b033652444cc899b17d20e440be8b4d033210fc07e419b82120d8a085c01d0106179c3a9887d22164e4c2d286370b1a21fc43891f510f644ec0848401086e12245fa8b43087243b40bd87470e8a0f7c3ba87590c161d843b2867d03e2594c30a84af08e242bc3fe952105e63aca084c76d010618fc00e84190212067c1e4840109a2042c5a693c524ba2fa2085c19f003a100404180b5126e24cc07b41098212020c2f3875310fa442c9c985a5038e1db431b930f0896042c92f4109803a1064041863f15d248045638ad881ef179c3a988871062116c43f887110fa47d431590ed2b864804215401d8336098c2d28637003a163c08480f7146a24d40ce4109838e481207bc0f7033e066c04181090b5e297a084c2630b4a0074aee96ab033903de13185a5003a05c431b955b02520a5200ec2630b4a066c0848083143e244c48880f715662ba407d92f7002a06ac00e86370b1a071c63584330e9e558c5de426384c604240cd8a1f0106176ca308adb0b7e2acc663815f0b2a2ba439d920101f63c2c77d8ad903c20e041da80db24ad098e13180830bb616540cd946114be490c51a8a6b0e76480405a8efb14ba0edc0cf42638b2a020c663815f03c2036c39d8f0b08220e040cf8e951626452a0ced355099d066e0cd927b02122ba40848083033a480456c419d8212066c04190f90355066e084808303360a743aa89010dfe0ebc1d890f510fa442c1af84bd033a098c041435f81062acc1af955b0b490ec60cd829d0eaa49a404143af83360a7448086ff0eaa020c5a684bd289e304a14ec3b117d20a74089819b075e067c213810915d2071c041920503ba16921d7c10915d2020c2199595075e2f2a1d8c29d0336044c04180b5033e48042198bcb038e04240418ad9240a0ebe2d2873b198e3c2c0af838103c2323c74a429d969a0a745a041f5884625120cdc08303ea066c5a141f5810607d41b194910723206c5f44363810614b45ee4295955639820fac1f501060a543f1819f04c7098caad815f198e169214ac0830eaa4c142278883069211740cf8263075e0ec4ac9850c83eb042404181af95d206aea488ada833b513c5714179ab0e0782084c179035e11145e58901079204240e38431035606742c686370af60c2c3b6930f010618ac3aa8113291e11dc0af84a1076a4b64047419d833a020a0d5c1ab010506768f785a48213067453581af02f2467c0ce80830bce2d3408486250c6e19143ef85a4821305e40e383c908621db40d7844503264c3c0848013001615ec06a959922ad04260bc876d038e4c3c041817b035e24042228bcb064650441b583c908622e542f38a85063a173c2e5858d0b4a4394836887f00da494403592b90212441a0cec083033a06ae0bc896b035d06760bc81af085a24045e5830b0356067444141ab885a0ed423b419d8106179c3a98faf10fd05e60d780830bce06ac0cf84390ea621fc4388179033a297ca6f8bf5076a2c8c441419d8356067c0d78179086e2d0c1c88bf482f3020c2f3875310fa442c1b1808303ea52440bc817b035e06ac0cf80830bce1d4c43f9251087229ac4cc899b29be4bdc1da8ad3033a0a5444141f5835e06ac0cf80830bce1d4c43d913b03ea05ec4ee81bd072207c4072811301061d5421c863f0a86304a1c8c17b0106179c0d781ab033e1d4c43f92510872) (ReplayFast.packedGroup 6 0x31a22fed37d08aa00e4a2a876124ba15422fdc0b518e517a60f680391111177605a8b048b8302d463a4551821602d4612410b8802109c0bf91c90c06042a24cd48d18e9119e2f3924886f305d42c6842d06f20194233447d8aa211f438d84988b7f0a6406045b3a49a43921a8c40f03310a9e153885e803b0d4400e43c3854e0f0a1adc35b00390e6e153839a87770a9c1dd40ed81da00722d8d1d30039006e00d801c805300a400e45ab854e3c622d2c2a72a29150e1538dcc86670ccc00e453d982a0072298c2a722c514be1538bb28a570a9c295452da0aa0072291c2a71485143615391788a1314c400e442f854e10ba0d0c1a1003913be153947489a30a9c95d44cf854e58ea215c42b00391336153959c897b0a9ca8b44af854e52aa250c2a728ed122e15390da85eb0bd400e42e985d2007210fc21f003908ae153822a85cb0b9400e42f185e2007216ec2dd00390b86170801c85cf0b9c00e42eb85d60072177c2ef00390b8e171801c81c3038400e40bd854e02f216fc2df00390b6e16d801c85a70b4c00e42d985b2007216bc2d700390a6e14d801c85ab0b5400e42998532007206cc0d900390a9615382a486070c0c00e42fd85fa0072110c22100390be617c801c86bb0d7400e40d781ae007206ec0dd003912266e185e90039121e014801d082a3c3223dc04f0f2d05e601c8077abba53240b8807702f111e66d382c51b6d11668b9845888db076cb164435886a3c1c74382c11d910046008886680ef004403b435b80220d6a076c01101d911ae008921888d3004491d4467802221021bcc01106f108160088204889b0044226446580221daa230c01121dd034600880d088bb0044889445b8022443221fc01120cd10e600893fa886700442504431802216c220bc011082d10b600895ac88570044681418b8022062a20fc0110db5107600894d6839f00440e7441b80224bda204c01124bd0fd600891fa87df004490e43df8022455a1eac01122210f3e008911a839300440e443b7802219ea011c01100450ed626692e1056a0fba0f1c84b2216078a1d8c2591d090a5e14b801c80c300442e78061039e44b401143af879e397a1d5c69119290e4e3cb90fa8723004487790e2871711ec64443759e060b3c6d9436386c60dd21bfcdd11d8d0dd62918f3908e2148c77b436f8636050a1b1c0290dd600721afcaa906be15642ae8aa486bf2aa455082fb8ae232aa03dc07b1e49073643d8752802f0bec00b89e7002e0bec1af891d039a083c10a96ab0c562ff4aff435f802e0bec0e696ab041e0854aee89df17fa331a1a9c1c712f50bee20881cd0c560bec17f94e311d60d4c4ce835f12321d7c8ea893e86bf4f14572893e86a70bec17f81cd082218aca7188eb002e2114b5589cd06a624fa17fc1c7042608547b242fb86be073417d82ff080e18ac572927b0efa232a17fc42305fe49ec48a42fb880e179c3a98361110e20c417f846106960bea1afc1cd0b5e0734a48895886b330ac9734353841e085407d88eb28720d3e20094e285f71084211903b11c90abe17f899c839b0abc10a821305f60d3c4a981cd13920bfc4d98089142d0d3e1098215069e27240e38f64869f10944378a1685ff1d54108821508a2063c1d942fb802e278c157c0390cee083c33282150e7250e2113c34f0039086631a8039267604fca4241af86fe39ea0d5c6730cca1bca096c213041e4fe4a3c801c80e30bec15c801c802f00a45f6801700e211c42398029003a084c10789fe80e301c401486770ce6199439c86fb00520074109820f1ead01c6b17801780520074109821500e21054339820f0cca04b400b81ab035e3da415a86f51f7d01c6014801d0cee084c107821504320ae4038846b232a4f6a038c02900e2007210cc029003a11b4038c41500e104b6014801d0ce6084c10786650df60ae2038c029003a084c1078f7f1f9e294c154846908cd005e0968213042a0fd4014801d041e003c108801706b20d54475896504323dd47a2838b133a0eac1db8919013601c46a5412d842608541fa8029003a083c7de8f69025a08641aa8964835f06ac014801d08120f54824847520e506ae014801d0812084c10a8fc308ea2482096c20f042a3f7a071cfd10039037e1798465011d024e819801c811f18d401c94228043037c00e401f8022084c9ff401988360072008c0e3003e121ca64801f0c92008400f8797011e3eb400f8487002219ac33180190bb217c404e836f0d7e160c85d90ab1b0e21b4a5f84c90dfe23e44f5834b0601023e01087970cc619c4379801f13ca276c9838dc50b050086010801f0c92023c1574021804243d443e91f5003e121ca64809300520074b1989228127007c31b8021090e024c43f95430b5604260af82f6812743d4010408f803e529c7d64021803e18dc24395430b56057c3248a190c563eb42f889f90b9253244988093266a023c4ad807314c6242a00fd5410042007cb0e40218212008401c86750cc61cdc049940b025a06ac3748d17211e101c4df41ab804204b468b8109004200e424381ab080e1ba49389079091e28520d5c9cf2afe271a096c6630042024ca058109007219d439b8a0713d61ad484484071a2e270a084c109004200e433a86630e6e004433886cd13b61bcc47e8029003a0d0c4c6958b035e4082084c0210072)) (q (ReplayFast.packedGroup 6 0x5d40bc42a588d6588c01141538c7e2a6a030c06102a6491210cd5ff017101863b6844b248a0184aa5417983c239e40f24013a28618cc8929355002e106c009854d04320054b2581790bde468c244882f087210fa10cc5ef0c66086409f83bb298225cc8ae865f054a020a1ddd675054a020c1dd835d105d0a9615282ac8bab005c62d45bd878228421e2c3c51dd916ee235896e889b0704226458788922f2a294cf211e6635043a08eac89db38c408c8dbc890b094c7a044838422542c22d445588aa3e541258d6488ab09641268d56872f0e5c7d3824b1b010e5e12c8396887b09641268d60886f10dc7c0443b84a639f221bcf4704a6353220ccec1178901a620c806916e610a461844318cc2585a20cc06918b10f4e02286be856f0adc76143878822102c62742318dbe1b4c03840ff817203fc8a9823110b2291a118c2f307fa023a07fc0b901fe2394ad98a37026719ec17940ff817249840998767080e1d5422a803914160cf42f780ff292e28fc374908f0d2641c207fd261007203fc51f967125e103fe2c69261148e02e42f688d111a600e407f83c7048e08dc51f96710c621e8c3748fa5116e22d445d85bb0e8e1d1442a887104621d643f886b31bda21cca068505086229042a787010a5104cead980b98172289451888cb0b7a49842298a210812438c3a4833d0baa18bc8218ced02be288c04791da817310f40148387145e00e43ca8a6501721954a1983d3026628c451184ed144e103484543878052105421e8029070e1db420c81c707f628c4375843715ba28747c68774886f071c31b8670870f00a451183871461105e663833c8543186c0e6c8d707a903fe15080ff11e602d448440ff81fe23b420b89090bca0a842c384850c5648b40e640ff882e00a407f84812b2a0cf46e0929681ff10dc47988cd054203fcad988ec81ff0a8421b88f30216105c46681c717260cf431b80ff03c910de20b88cd0bce00a43a9887d23ea46e2150c8d5054249ec46642a1882e4df443d88550bbe23fc241843701ca0a8447d4437886e23cc20b937d10f6235421d88ed17924c54473443b882e18e42c38483235e242423f88e6886f23544848417086e239c0e086390b0e120c21d88cd08fe228c96a45df987e235220bc9090bbe23cc48188c50c7a2354179808f24c2105c473844b011223b22efc9090bbe239c21b88d50c7b01d447d45df920612042c384830c6a2424b26833d0bbe4a4494c879511aa23341e986550c7a11fc47b8549107e46f2366c3550f2d083606c802284170824105820d1f251b1e13d91b48d7f08ac014419f87325402052c19f014911d60598a2a86ab19f41aa42b19d723c0c1588e8c86ab0d5423a44739dee3bb41678daa86ab0d5423980290a5e296c0f046b5809201140f042cb9d1a3c941658f02824b173c2e58593024917162e285c900d5163e7428ef705963bb223ac475067200a4742858f05963bda351c03d07a919f64b680288cf7105c04742ab8db210ba0cfc19f0cf60b0c15e82ab1cfe07ac6d2467b9d5e0adc1588da703d63a0233cc46b1de119de0c592d1004519d67868f3905963a5a2ccc59926be25da338c1e503ce010c267466b8db21bda32bc629230119263bd845e82ef18cc0bb4601a2fe0be22c7c6012a41152e2a589fa8677178419d452b8a5617a200ec1070039143631b858e89df13442f4442f885e00a217cd47905f10ffe1ce9444854711044fe83cf07f20a8c1b683b683e7104c0f943039b8e0c0a15cc665041e19cc37b82b887fb005c20b4397849a3572092c06b0045047e02c801e822f045c08f8d97024a387a08fc11f29850dfe4b08ecf1c52046c69b414f9a4e34ac1248d24817b073c1fe400b801611c4af787310e5e3d741bf814f017a439c1ff400b88e23d74286837f04be053c277800b131612841cb83e70cae0f042e3933288e30dfc29884710c92198e6de8f39058e3b621bfc5310c920dfc77b4657aa561cea0a7c98b029d02f605e86498a8657ba05ec5312cea02f439543ed84e60fb2323c5330db90b267818db305923a32312c7971e7118567c184c91aa517f62fe873a8c1b167c39d460b8242032a0ffd4fd1b9105660ac873102b602ac0ff460580722c3457c8bef161d16d64d085b504b23d6a2fec171078d17a601c80290f2e59c479f45dd95722d74a3f8b6e8b831d541d941af835e411a2dac25b1341045e7678db3022e38a22d9c5650ad22a4a1a2c039083a042c1a285710ab2290220ec41d19161574549441d8ae215645474345883a15741a2441d80722e1c0858c8a869f00e45c1810b19090d1601c8a451526042e085834f037a1094200862b1141042e1a7842510de0d3c01c841d0072005c0858c4d030e0d14acf834f084a1cec2278f16868b00e40858c4d155e16cc1a2930517b516ce01c8401069e10940de8455155e042c626955301d232dc01c8755089e1c2c3c8441dab662caa1d6c4012b5d0d3e1a785b5075a0d3c2ee80170032071c20e810b0072100405a8c4d189616cc3788c42875b042c01c83ad016a31321d6c34f0216006405a8a7b075a310a2a8c17111d10d3e2e085dd0216115400b8039016a0d3c2f4855118e64ac445445e9ab3e061c612434f816a2a242e0862b069d170601c85c08bbb17742ff80188b6b00e42da45dd8bd2177405a85fd0dd2) (q (ReplayFast.packedGroup 6 0x6a40508bcd007603cc1d9950f19aa0e7446b85d7013e12c426e83451e5500d60508555179a03cc00583b3048e09e413f83b91d863b647998e6b1d2e543c01a82a92662559c2f487e5079220cc79c40a181420ecc6de40b780160ecc05b40f380160ecc0d281d901e60f1c014846f07da0fc2079c00b076609e413980b787e203ca050c00b0186028405b80290bd20bf41e18a050016030c05b85e901420bf41e182790aaa00a400b83c70e7606a42c696170c6e459c427872d039902de1d980a10016030c1da8363065a02dc1598e9681e717a417e40b780160ecc7ee40a1876628b465a80c3007e02842f48ed91e721c6c79940a19cda1682034c2730a8100e619183210405002e005829706e600e498d80f306e648cc01cc0b7007218ac050806902160dcc1d984010e7618dc3aa878d0ec21da43bb8551117e48c49be8ab7158a2c7455e4039814201a41b980b70e7616540858039171e002c16d85e905c20b540148017076659843aa86ff0f1a1da415c93d7113e1a5c1a785130dd215247c791b113de42ca05bc00b05b617a417082d5076602da050c06902160dcc1d9803901422d645b2842306ce517c81e40a180d2042c145862b00160b5401481a1070501a60d7806906e6002c01483b3080218ac0508c59183617942388777117e48c4a518c5088e31d848dd40a188e218dc2c681af00d2002c2f480290766100423a8c310a5616dc643891f0bb2178c2f38c7f16225774a648551030e135405045b790464302295c565190d11d6a4881ae88e3002c16d85e905c20b541d9873b016f434c7c886851c2a409c38d87110e3a433c86a90c50646394c05b80a703fe091c2788b2c885f029c0ff41af801600a401c8c9300d230bc1b983b32cc20c8c504847516e101a61b9800b005200e40348c57035e2c3c98d8c930e9a2dc2034c069035f064c1c480f3801600a421740698712002c014806901e62be47728b1081e70dcc0058029002e0ecc23895dd29921a5c232406987120dcc00582db00520ecc2ca80f326361cec854806928be2b840af81ae81e7189c2ca838900160b54014801715f218148fc85490ae215642ee815301e62c2a1b9c3730e7615521b9c00b00520ecc19096c306e605c4217c3c107850dce00580290c6e0b6c1d985b70f161da41b988e90b790fa629590cd21961c4480e43e78066222c8a880ca83ff00c40ff42bf8e761b9c1e3879b077e53240c384d72311002e00583b3057e0f9c18590fa857f002c9ca8f5c8017155400583b3057e3bf2005c55500160d8c7ae83e9085d16861d986628aab0ecc79f452ba1a2408c386871b2049012602488748a533fcc4558ff88943199433986f3087d122e01c804f0c6a1ad423b447981c610b40bc447783c23b740f3443987663ce2217c3b32a1d107e70983d38e3638321aad0c121761c6c80a42b98d16107a155c213057108ae052879682c3337c3f08cdb0e1a3382080c65f0b4902b6056871d02c102b683d871b1fe5029623c8355076600a405281010cfa10d402280b3015a11dc217865f045502b6022802907a61a64b1480ad14a104061aa802907660404250852a820311e429480a506aa0ecc33e80b3055611dc0e98043042600a421a898b0a5e1334056825f292e05b421685c50646040421c42ab80520aac217848b086914a61aa8029076614a4295c67d086914a6052847906aa00a41d983ed005202cc23b842f0cbe00ec11540a580520d541d980a488f30ecc01483550cfa0b1e1638f071da60b0c6db42c7858e0b3c23c42c79d920b1c6d6442ba27a07940ab942a87ef0fdc215871b0e224272215c42b2135056e0ad8c9489df25b4395409d8e621cecb5194590be202720adc15b109d10f6a638d630e1a10f474844d18bce49521edd393071d0e0e315810b148e2d9c90d88bf246245145c2428b8bca51849008b4e834317a4085840100d22d9c9a8921b116a22ec40c880b07b60e0c1458217034105ce7ae85e880bf061c2c681710c6e53245ce85f32b3e54a40b983b9035a017c658447580ea0d3a238cc9118aa3b94616444d9aee35a46a4436f860a0dba215c71521410f0e77e83b386c615520c7c451031d0e6e013860a831f063c2e040138f2e00e4009432d8a5613ba05dc2bf002e17f42c584750e760f042c685a102ea05b43aa844f046e11341cd8587065e0cb48ba96a30e16040423883d529e602ec17c966b0c450e6e00b860d0bfa11d42c583c10e7616340ba816d089e168415f842b02020ecc250839b06060f0c0e980b3199510ae00b860d0bfa11d42c583c10e7616340ba816d089a113c3aa85a1057e19e41d984a10736133c18143b3846e113c3aa8199085645d41d944758bfa09b411382bf2cea13441c585fd0e7605d4113967509a209b41ab82bf08ea3952238c18b0b810f8e2bf835f1e550b360c583b2857f59d427781d9059a00a42378471057d0b360ec967509de162c88c873b00721e5c1e381750a520b3412387970b2a18946de8f2107c63a5a294c3c1046e1e5c32d88750c4a36f479085190a51162e39d9119299112266788cf70e1a33d221fc20f042601c221cd56b0b1626da21bc8c90c450e5e1cb843686e338046fe870d1bfd054e53788f1087200e402786350782054c04782f30086018453e812906e110e65498a6f24022a521ddc6370012) (ReplayFast.packedGroup 6 0x1afe18e8070878b02945d283c5165e02d45d743c5814a2e941df8411078a143439d838a878b02945d2841107890ef605283bc8d6b10440ef415582f605521f3c6130c42079a101c15f03a907f635a81fd04060f9a0fec1fd28691ad611781fd204514a62fb895e8017002c29443a580160e92056c00b01590aae00582aa858f002c16344a18016128223cc00b08f110ae005842a88ef002c23b43bb80160eea21fc00b087d0fce00583f2886f002c21b4231801608c20bcc00b02f11ace00591648b0f002c2c343c580160f12165c00b05950b2600582c88d0b002c73242a380160a8a239c00b08e5163e005858e8cfb002c4c8467980161ad205ec00b0179038e00580e286eb002c1ba41e38016078a33ac00b14250676005819c8ce3002c6be412d801604b232cc00b1ccd1436005850c8c7b002cb4f463980162f2a094c00b025103b600580ec8b63002c2d8462780163c5200dc00b003518960058e3a81a7002c069462380163542307c00b24b1182e0058dd48c0b002c566453d801614f2300c00b290917f60058988801b002c00645e98016180207ec00b01f9178e00588b88bbf002c49445dd80162f8a2e2c00b0c1d14b6005852c897f002c25f45c18016299a2dec00b1a6916de00595608607002c18145b580161cf22bdc00b0af5168600590408b17002cad245558016515a2a8c00b1cc1106e005841a85f3002c17c45418016504229ac00b240914ae00591a287bf002c1ef45278016374a289c00b1be9131e0059080897b002c6774487801637c223ac00b1c8111c6005904a88df002c7f8444d80163c0221cc00b20ed10d60058f9e883f002c83a4401801641fa1fdc00b1ff10fe6005908687e3002c6fc43ed80163c221f3c00b1efd020e005808287bb002c7434071801601c21ecc00b1dfd0f4e0058cc88787002c67243b98016335a0f3c00b03cd07a600581e8876b002c1fd43b380160fe21d8c00b20f50eb60058ff4873b002c844439b801641321c5c00b20a10e0e0058f0a86e7002c7f9436780163e821b1c00b1be50d3e0058dac868b002c7bb432d801638e217ec00b1d3d0bc60058f9c85d7002c76442e5801634c2170c00b1dd90b6e0058dde85ab002c6b542c580163912160c00b1b350afe0058fc88573002c75a42b380163892158c00b1fcd0aa60058dea8527002c6ba428b80164122131c00b19b108d600590828467002c829422f80163ff2105c00b20e5080e1608150814b029400584868203040415341fd858a098a0eccc0303b107960058f0283c3002c15841df80163c320ecc3ef0f21075600581e0839b1a7c3f4879f12964cc20d7ca3910b228da0d0c00b03c901de005807682e70fd40ae40ef84da393c1734001a3521ffc3dd80a70a4e0464065800101dd056e25d83dc82b312f416e415180163c1a085c00b08224202079cc57263e314205bc00b1e0902ae0f5853100163c2c79b82c51dad02860058a56813f002c1c5409d801619d2048c00b086900d60058a2a805316d422640259dea0ec4697400b86c600940ec83b31b7a00941d9800b0033446479f400b87663cfc1d98f21076600940ec800b013e00641da80a10d061464014809101523b0a014c3b3004a0764005809f00320ed42c58029004e02dc050815f0992131c01a8fd72dae3f1a01ac519229a1ee43da88390ff2222c1d6829280530ecc01281d90016027c00c83b5005236546aa91190062042a00cc029076635041d9803505ca49d401a82e5014200940af801900160ecc2008f3f1d863b648ba9119015202747758f210f7a0f9c26383d926d1028621c809f803205ca012c02900160ecc01a85e901e60b940ad81a1004a364c7ed90231f62027c12780550f721ed43cf87f90cb208ca012c0350bd203cc17882e502b606841e180a10fe606bc0559631004a57bc3988151057e05620a8c00b04160ecc7dd8e6f03aa402c7cc8fe501524534240805502a21e720acc5e900160ecc0ac871b1fad05660138158835f17a4014800b0766359c69181fd005e14d2050c27505ca00a41d980a11ae61c6c6c740a185ca0ecc76c827500160ecc38d80a11fad068601a80f305ca0bc42f483c3076637940d08275083d068601a80f305e20b941d98de50bd2384c1e180ab057e0f4a0adc3c301e6097c1df803501560eccb358734821717a4014800b0766359c0858d9282b302a4a7f85350ffe07543dd809e81570b9417880aa821707f429a40f3806a03cc17585e90786006401483b31e7e3ce46a08e972a1e1a14ab3815b07120e643458ead046a3cca079c3b31d2e042c00583b301e63b0a085c3b31db103ce1e180350aaa17a400c802907663504a878bb12ace0e241cc8ead1e721a14a7687e50ff208bca7f40ab8bd200a400583b31fba36548138e1521a60286054894d013f02a41cd40359eba006601a896d003100d601a8018813b02a40138825052500d61d9800b074100a61d98efd01422f3401a802908de027201ac0a1006a04ec5e68021013b002c1d98ec302163a5a01ac0350aaa027c0ac83c7073a02840ef83b3179a3a5c0058ec30e6202ac01d80f304f23b6415480190139056605083b3179a00d42aa809f1d2e002c76183bd2ace09e400c810b85523b6204fc0a107662f34079950e806b02842aa8bcd01e60ecc01a81592a1d00d601a83bf0346))))) (q (q (q (ReplayFast.packedGroup 6 0x29461446e5814a321235ec0a513b119ee0528a948c670294537460f814a29f22f1c0a51519176e0528a3a8bab029452745b9814a32322dbc0a51781160e0528c528aa702945b64551814a322a2a6c0a518a9152e0528b0c8a870294616450d814a3242280c0a5166513460528bc28983029458444b7814a2c4223cc0a5159511ce0528c5888cf029460d4443814a314221dc0a515f10f1e0528c56878302944dc43b3814a0f1a1d5c0a516e50e4e0528b50872302945b74387814a2d721b2c0a51571019e0528c3080b7029402d8067030a154a15bc0a507810966a63825908750a9e15b8dbc852b06842a881c3038e453a133c63708f1082e2088382813b18dc0ed81eb0aa20eac1c18e95070239a201ac96d014a02ac31b8635041602747418531006a0c2c15383070725027677d820b0156099c05286350f2e0272133c26d14b5082e05581d5013e14bc1368472815725b404880ab058d077614c80fc812b0254008418d8a961f643868c8282c713e400840fb9e663cac2618f2080c34f44008405f81fa27cc17c401180be06640084013872203840ea4011802203ec5af8ae50022082c57d80fb16be07740b1806104ce004c179808f18c619ec0af85ed08420632133c01104162bec53f838702c605f407d8b5f0382077402f84d102be114c133863703d2081606180d901c226ec072820484cf00441058afb02ca317a105c0fb002249ec5af41dd80220bfc4de401183ba004400981f585e6023c02185d4802301840ee801102c6108c3158bc9080e1df493d8a2683bb00440308163084603ec51e81dd002618ac203877c83bb018400880fb147a058c0278abb16fa5a940fa4011814a0f240b1801100c20774009804f0c6a0f0409484030bc5077607d8ae50226058c0308bc9080e2aec28085db123e2dd20b1c01101f62d4c572816300260184008829514e1058e00880fb16a6269406f40fb814a00440b181dd14e203ec61d41dd82c6018421382670936082c58c8a9f13ee06740ee8ca484cf004c02781ed1cb2082e1058267014a01840b180fb2b6629fa105c06102ff109c0bf86e482c707b40b1820b0026013c72c420b80c213040088061016a30ea0b1c0a500c20d2c0088163002615c486f8467110222642608c1d08920664994839282c701841a5801102c6082c63181b31875082e030834b00224bcc1058c1c82c705ec03086e500c20d2c1b285ed02f6004421389a30332104c3758163254e054461b815f0a86142a1b2c061002230ec213817b0dc9082eb52931280bf17fc030401180c2082c05a80610416004493083b31576017c00983650b722d7ca3f8b790a9a2dd4374815086cb1044030405f814a018431f879706ca017a1d9c0a500c2082c008847b01d5082e105926116f9082e105804f1632099c105804f163205ec4fb86350eaa1db40e3844507660db48f98ca50b1a17bc285857b02ea10b40c585d7096e183a105c0a500c21e5c5ca8c6308861094227820a88cf10942334501947a251c0ce8b7883e705fc21381f2888701842038c62870f0e1c030429d853a4df21c3c34b14fd099e03095b318c501860528c7f014a099c0308013292248046279203184d099e2868199014a01840098387151631dc8a2887d109618a42c18b6904ce0324b6384430dde14043ab457d882a077a286c0a5189e0184009949118fd0e1e0528b6901f631fa030c0a518ee01845b4804f160e031c63f41b1881a0542030c0a5009e023c17980430c6a274c9308061184e0f046278129070e178a009c0a518fa004c5bd80b5194d004e052801318c207b46538c7d038e06c40084365814a2b1a009c0a500262dec63e842506c9004e0528c7d002630e40448ca68027029463e81ed194e385c009420d81c208321b2c86f194d0d861a0819880bf2d7c20381de80230044009805f16f202945bd90f5240221f45a991f51e3e2b1c5af4189880e079202fc01100262dec02f84210c6e163407b949116bd03de0e3860e80bf18dc5bd85e500be2aec9be836110fe2d7c08481c70341017e4a3920100be2d4a009c0110026143498d95972486526c21080f70312101c60e93a918bd06261b0921118bd03de6308c39257e328a009c0110026498407b4177814a1e5c0ef40f798722bbc4d389a326fa21f48fa9129082203da009c0a507120f0420882e080230044009817716f2013c6868bfb16a60624a3f8b5e831318bc2228541082205941b286bc82ef023c0af82f3008618d49308177186e2694941806110ca062460e4177811e057c1798043009e343431a920b13e219ec030842118be101c3e84013809e343458b8abb011e057c941910b24c222949468aee8023004c02780111575004e3198011002610442be8600802700445af8407002202245a98755014a00440c985ef0c661634a54857d03ce004c0e28a3d02ee3b6c311457da28615f45ba854d00421bc40a8401185e6023c0b69143002e00442be4443814a31e44f68443193e328437a8b7705e619ec930844b186a022462e444399421be462e86f516ee16dc64e9201186a110c8f78b148b6f163431b86f918ba1bd42db8b768df3524465046f5814a31e405a8ca08dcb07cc0cc403f807600fc18141638826058a36fc1c72d211b6e06c86da8dbb0e648c782448db70a6417c42298cf208a2102c1c10409) (ReplayFast.packedGroup 6 0xce410b82d50dc603241688803112a0b941b7852700aa0aec243802d022604e416082710a26132412980790f5a45cc02b872284e302ac13884ae819302ac172836f07f6148c15d80ab02a60b1437e826d05e20e6c04480c90e8211c2204c44d016e1d0417e42c5822604e423a82c5155a0cb21fdc2e506de045404483fb0812105c17e81150fde19f2204c52301550fee16a80ab06ae532a16ac2e506de0aec1fd80ab02a2182c16a8409090e10d421c841b02261fba204c4090226107405b8aad05f910762898aa30a4d1026185840907e21c34289440986120224204811515460cb220dc089022a0c2423a441785760b52204c089022a0c2416243fb815609c437e82bb07f609c4362893b0af217d48d043fb8c1602ac13883070d1e083c0ecc21b2d2a07621b7c0ab060a0dbc30543ef8a46054a1b7c0ab04ba12ba15dc3ef069e0aec1f780ab06de02241848622857725b40a882bb09250fbe023836f099e25b4305436f86de0eb6023804b03a90dbe1b784a503be4dac115436f8c6e25b405583ad027e04e40ea83e703ce005c4c5898307aa0dbc18583070ba21e4a1d6d14302ed0cf627d801082fb05f41fd871b07f10b5617280b70992113210cc2d504320eb2032c33d0456019477e43d986061a4406841178292045c044406580ca1a141d9416b863e0b32032c06507660f62032c3d902860f9c0ea816b02de069c1f7831f0646007c03287930b9a54a41df4405863e0be21f7c5e90cf20be21ecc3d90ef20224096841b20d50f663bc839da86202220a1c14307390cf619e80d1067a0c0c348804f06a10e961b7831b073b2fac044435187663bea19ec1d50cf2204c8be8679009e18d434d94c108ed059e34f824d02cd0bfe29480a085630244344866a853f04fc0f280211c860544305830b0e1e0fb2145c70d07d90866264846e83830f7412b80b6835f079422684c3016d05fe0bf8035806a06820bfc1c50cf2071c266417d8e221c341d6415389f20e94008410389920042068c3032d160be2043c087002102e601d81d48113034404485db017219ec2f180750c7e16ca05cc5e30112176c0bf807502fe18c431f85e5294a054c43e875523ea4854390860e811306bc1c481530112005c2194089835e070405c8a87011205fa05cc1af248602e40be817f0e922744921844b05fe04cc0d780b9102a040c19e41c1a4f602e40d7937d10fe21c496a817e835f49840688632820707043b684bf101a1b8439085c708620fba068c0d102fd03fe258801081a3034400b80ff02061d8c05a92611489065631b828a81a3034417f80ff032a02d42088a452406181207fc43301fe06ba0cac1c70a6a0d440ca4103802e10440818077032b1cec1c141038822181493080b5053d034631f80d10e5a10443098621032a0684982862b02be0862068c0d10c7e0ac408181c70a8200d40d081572ac61c82158c0d10842104c0ca9211067a18dc00b8605051705c42f993cf02f1040e08180d108260f64ab88a39084628da081c0d124f6104c30240d18562114caa5810301a2003c204801302be105a068c2b108a6552c0cc828b09fe034410a85de85630664158849b253629b2158c199147222c451b428b91d629b462d849b147106560ca8525073906561ce82b11496236c0ca8a33086649ec61f8a59017229542ac92d523964d320caca4b0936109c52c804f032a0ef414542b1873a101402792610172107451991c7149a0664395834107660ac220ec405009e0ecc1c596870d6e0e6a202c39d0a4a10141d98233845608ca202c39d016a565c519439d82a61d542ea86b7080a12f41c5839d07661b140c3804f0bf24bbc26d841d098d10162ea86b72d0e02da07fc04f0c6a157c2ed8405032a03fc1c481c70a820adc0d094431df5157e0bf863f00ea02d42f14405a286163431a85db146e065407f89010af6071c3b68647101906be027817f067a08b405c40ff835e013c20884050dd203fc5404433832a04ca202c5ef0b1a18d40a8855f080a28e40e0916e880b013c07fc19501fd06be05a817e832b06540bf8453089e06ba1bcc1b703d106be210844910de013c0d780b886c317d400841f3811e0bcc31a858d0bde52a43c0878501620de20cac17f08a6113c22485db0c66183c0279327017105fe0ca844f03e62a240bf804f01fe19ea0f9c1950eaa05fc02780b90c6a241c33d9203088a291c2a0817b082247cc1b6833d0b1a142c2bd815f086600442f58361254d065653d81f3033205fc02780b90cf62a240ca817f120e037a0f9c17f009e02e433d8907068207cc54484051966037c52341f382fe19ec60281f3148d05fe557817f04561d0c5ca874482ff2abc33d822b0e8e291c0bf85af151105fe1158747148e19ec5ca817f14f51d1e33d924303be101c5444745951219ec4cf8aa68e870adc77e45b38b661b942b885e28e7f0c8c18b82f881df0c8c07e40a5814a03ba079c0a501e5076605281d88177029405d4419814a10620a9c0a502a511ee052847a8b6702942d9441d814a107239ec0a51bed1cde0528dda8e6b02943c84733814a2812396c0a524b9031e05280c68e57029440f4721814a476a1dfc0a5077d1c260528bc48e0b02944a14703814a259a380c0a513cd1bf60528e4e8df702945df46f9814a320237ac0a516d51bc60528c868ddf)) (q (ReplayFast.packedGroup 6 0x18849c14099813200d20fbc755071200d4157849d08a24c54099873501ca01bc37f85e70ea615c444088992a4607dc1a58e170b06146c22141f7893a0e241578451026601bc2b8931506461bfc01a82050e461b8c18b80fc8377010423841b986c213220d6c3a3228505c62c2874925aa4dec2c488a300da4ce4246847f095a114a079c87124a22e0201ac0f3006a013c037403581e600d400b80770e76082a01ac3c100ee00d42a640f582e218dc1b48294806b331c0af844303aa030c872887d006a159c374820681e710ec2088afd0dd205440799671056e0e2a079c43b12322c14079806f15fa01d455b8451026503ce208862b29c600d424e884681b7087c140407d893e194201ac04f00de127400b819d006a2d8c03e84b500422d9c0ea815f265a1524044835d05122cc203ec035093a013c00b819d16c601bc04a937316c100d601a807d03aa057c00b819d009e01bc66385fa81ab0ab41ce407d83aa05bc0af8017033a013c037854d00fa110c06a935b07ea08c41f784bb0a924caa06ac1d502be01bc995854901e603d40a2407d833a1534027806f012a4d6c2214035802e008406a80db082a00b403e83f507aa00d20c7c231012a06b208ec4bf00df31d41e3806f023a0adc2088232823b01bc61183c7291a0472037c1b917724c140378b0318ea06e45dc823710d22d940c7872d045a184c3b48c712d1a51645f083fa837331d41e384110a49047693d8b64822b1d54227845d046e1cc416640e780420ab4032406f893a222201bc03d00fe008a003c34b084e2e64320845f0c0618244138829227607dc425939701ca001c636870b01fe151c63393110cb1001e213834b08be209c89d939701ce20441c6882b24a220a442596a5173206ec0dc86090c0606dc3208037257219242f0806f023a045463485210a3a1a0c2408006806f18d40af81e9018631a42b485210a3a1a0c24080370f3220d419d8496868303fc2a241b5898e109c24c8635036a057c0ea81a1004206dc1a08b98836b18d426581b5257206dc928819b1056572c01044cb8bb217ac264c3a30ca1126625f8499098f12fc24e8b65098a07540af8b610c621ba426383a30bd610442d68b66898f450c5b1920b16cd131624e802126ca2d8225fc63f075d12f6072814289770044ac48452896b105401644b383e604ca258c8d7013504163b381048227044c4bc44af822639ca254c1131af1026e089809a894b044c72a44a3822615fa088c1130221028e08980a2829b044c37e4089829a02220a2c145011105260a480888297052c0444097812e0222040c0810111025604a8088855b0ab404440218042022224fc577011104fe09f8088826f04dc04441418282022209dc13b011104f609e80888117022c044435d86ba022203fc07f01110d5e1ab8088826304c404440f981f2022206dc0db0111035e06b808881bb037404440d581aa022203ec07d011103d607a8088826b04d4044449d95ca0222103c631040d0b4616880b6858b0b140f24039842600e2153c2a703bd0966036825882e7070c0b9405b8322016a24dc269077d05e631b817887770c141d242ff85fe13ba0e6c24d03990aee15d82d68203040416e400f801e0eea249c4bb094511d625d84a888e312ec252446989761b12008c4fd0021118627a801088a713dc008444d893a0042225c4e3002110e62728010886b139c008443389ba0042218c4d9002110a626b8010884713540084097812e004220ec49f0021106e2798010882f13ac008440f89c20042204c4e900210206040801087f717c400843ef896a00421f1c4b300210f8613f84f0875f08ac35a419d833a022215cc2b91b0d0e8e00885790111048e0918d150232347a091c11d024636721cdce471bf604546bf436f87460ef2178c2f11da902b6056815086bf0c6c0a3c98f028e0222178cd3d024236e216acd2b12ae048c6d3405789f2004416a82f100ae35ba178c4c3099635b216ac4f9002240346b884c5200d0af615e8e8a85a33a3c15e8ed0858b3a3415e8ece857704ec2d542b9a176132485542b5856a103c2ac854f0dc90ad620786f90aca1542081c4f902050aa62b9801085370a6c04e429f9b9636644598dbe85270f6c26042879d02349408d8e1a84e314c433142318bf200420edced91e561c7c799409d85f201c432f809d03a6076c143827105f202740ed867300e2028401081d301c21b6c36a86d704620a941af857f2abd09c603886d70daa0be404e804f0b8a11b204ec2f904e2027403842878b2645ba138c2f901421b6c339866f00e209c436b82310342070c36f829304560a1a149c271009e0adc1d7428781c2008415283e284e319bc333865f0ce611a212ec6672369094e7928f270e223b3a01cc4610071085e11581fc83bb071c1f0417d9b1213148564139a98a077a064c42308521402052c17d02a1027e1ef81dd085901e615b828680af4014264900c805b027c15d80ab005a015c3278153027e029437e825d12da01e40a8409f8156015c01682bb0c9e054c09f80a5052501e61cd847115460bc202bc07901560c1402b407980f20b944b6815105761bb42044079815601e437e827b12da163a03cc02d053e02aa02bc96d07ba054415a82b8805b25b404f82bb0156015c01683ee80af02ac06486fd04da0aa2016c5490156) (q (ReplayFast.packedGroup 6 0xf3469e832b1a65053e6958349048e01a417f802101f90476480800680d3011401f824700d2035c0ac8143023a0b946958d1105860b7c69d83230e2234f20a5cd111a563b7c044411d80d2091c01f804501ae05640a1811d1d320bf46d182c305be3a9c19187111d5104761278069048e00fc02280d7043603c6af78ed681bf0b5404440d7829e033e067824b049e3a02067c045106e3a62034c069008a189c12380cf01ae037c74083810766069472d40df848e00fc03480cf09e2092474687170e3a3a4caab8e9081af4adc74240cf80d2011474e8e7d0c4e091c1d981a50702395a034c03f048e05640324045807e011465a8247007e011406b8069000e00fc022868f0d560844123831b064a15d417f810906da14f412e83b680d30114123806906360c9406f811d0b1501a601f8143008a01a4123868f0b4a0d240104069807e011412380cf00d2035e5ef814280d300fc02286ab048e0c6c192857500d20424003811d06da57bc77d40cf808a32d401f406985d63abc33a83cd074e3b2a022c04500d23b1a05ac03b030e062c04d80d680d30114175803f0d56091c05a806906323b2c0bf8399063a09141998015231a033c3c940b5816a00fa022c03f008a02d603882472a1902661bf814a80d30ac401f4045810a0a5c0228247001901161238065007e0c6c355804500d20e64122801523360214010828704aa34fa042c96d012101a601f83190d56084403486b3079e1a24048829680d3011418c824700ca0c6c8a3809100420a1c0698255016a34ca022c24700ca02cc01f86ab042201740cf803b004605cc1d9403f848e01a4042804503a206d444d821100ba02640388091060600fc05980230b26057204cc085008a06d444d81d100d2091c07882ff05f2026412b8cbd02bb00ec02e8211004208341ea809b034a05740d481a3073259a204cc04505f2091c17f81d1010a06d444d805d042207040348ccf1d7605a479181e3021202641e6820d000e055c2aa850883c70c9c38b8f2e836b09441248e8e81e303c417181e282ff0a5c05ac007079602d2078c045010a10540e0404582fe03c40da808500d2091c0f182dd0089078e123806483730eec07e417f848e14bc0bf82fe81e301a40788084836b02140348247023a03c6078865b1d560944798411d8732047433441a782ae069429540f181e2096c3bf411d8cc2197436e40f19d4a093c69c408580d23b440428c331d320934740865b1dad02160348247010a0e641df4085810a396c175837d1d8902160348247010a07440d283bd048e01a40428e8105d60e641f2408585d614bc0788399073e3b1476585b1010903c6b49865d0fe6461ca8083bd1e9e069c19e40699d8e091caa3806901bb17dc03240bd880e001a034cef70e363bd2022c0f1021203740038441230e0c94108804500ba540432e86ad00d20be401d80bd077a068c0d48c46808b050c0e880452c6234fc12d8f3081e3042406e80070882126c2fe40dd82120f2406e839f0bf9037e192810881bb042419280f1000e037415983d11c390376078810905fe001c33a811d0bba050c08d825b04aa03740da8ebb1cfe037c75941b587a20b8405b83dd09720e0a08ec00704d6047467580b6823b0c9c08e87151d7d047600383d10e2a0fb2078c109064e001c33a8ee7064a03c435587151dc504262ef810186a6001a06fc6ab0d1e5a4c3df80de81e33884762831905fe17f41cf95011a5a050c08d802081bf0ef4361818e816b0c6c10880b500ba019401d8101228e02cc011809102e6026c01040b59c423b146968143023604048a38091004102667888e8904ae3b2a042c3cb000d01be31a81b8806b18448184007821200d405a8006806b001c08480350bda0264042899d169e12741a580df011e01bc11583590d76104c2108205183e5644a00830081bf00d40848099133a001c0af933d184212cc0784085806a042400381b527da04741a5836101be042408e83610c6a001c3a480350ca22d842a486e9010a0a245b185a3292612343ea40df8c6a0bcc04780c30ca2057c2a487250fa649443e2882b02562b7c22f40078212273408e800701be2d9a003c1090132309401a81b5023a18fc0038034821302640f1806f08e6119c0fb810883c711cc0f1846683ef1d241e0808f0966057ca14854c83c7512401a41bf80420752084c207070d03c614e806e813302641d780f10132042405a8c68821304241b080f1013218fc03a86e90c6a00d40bd8755089e00d420891f302a23414639410981e2026431f80750dd24d9408481f70c7e01d401a855718de273431a80e30466030c07081bf0f8629d438581e30c3a18841528c7302da0682119c3e714e907de07880990c7e01d40849365055a10441754109806a17ac04c936501e20d2c01083e703aa39d453a815f0dfe31bc8aa92a9257103c604c81f716ce0a040788289098a0752078c09903ee2d845b38281006a0d2c0848569046603c45984289806a057c20882f7253904261a5803516ce17b4037822b02120d6476c8f3903aa104c17742818dd202640fb80b516c1042601a85ed0ea6042443f4233869603cc35b872681e34d9411380f084171d5433b409988e607dc1c38099040f01d42214099806a11cc2f681f7070e18fc315822b0c8a21fc9288099040e06843099382840f) (ReplayFast.packedGroup 6 0x4eac0a4801f0fe605141ae80fd013e083c026869b07d64eac0a484a70272051c40084230532008c11e823900f105163f982270289052600a816d07bd051600d809fa7561a6c02684a707d61fcc107826f010e027a09dc07f011104e63f9820f032a4eaa00fc0f9003d04c622280068137017404d4127807a0a82080c10f0201048e0f78101893a0ff417984a301de0bcc1158f2a81f703ec080412180160ec438a8400822f15742b88c44820715a42b884030dc900ae015816281f7205c1e683cb1f8103c62b48571140103be2b4855d05f503b6191814681bf0d842f7847481bb112400340d78332001a05ac03d022502861008772812f0a5c00340918ca201142b78360810b164c30b861b0b7e008a031c32100e10156025847680a3048c1cd4039830a0604106402f87c60042015c56f0571009e19e856f09520ae200dc065003600ac02a82f100a200e401782c70922088410f80631d32369c76982090d42009c36590911d9a14643418085111e1ca407840859ab24d5c76b407ba34e0442031c1210e2236da017d4d1005e0484b388dba805f13bc0178eaf1d321fec6d34055807227d4077814280a3050c194814300ca00e4130801b05e206e418d869509de087c02882eb1d5e050c031812d064a08ec11b8b5501da01ea028c1210e2a36d201cc0391d020c0c175837b1dae520476240398606006c090834f1b420dec6dd94811b51006e032801b060600e4692401b9a560b9468882c3043e014402a801b1a4e097c3bc405584ea1de2028cd3b01fa34ac0a183230e220bc200dcd391a560b9468882c3005600bc16f8d2901521a7c1618143025a1c54178853b06562d541e6800710ee55bc3fe83890f3e006ca778051004650b4088403985ca0dec69f94811a5900ae022814b01be049c04440198b92174c230400380d208ac000c04500023b6401c801903b63b6409380031a8100660008ed9007202ac01081d507ce19640968089029200f402c809707aa20340dd80fb000709fc77e4001812200046a080032cbe36f40a2802706123b0c15380a906ba0ba40658e970f721ed401587b11e661a241878ead1752116402a8eef1e7a1a9436140038122000c0428020800701140488f39000235040ef8dbd03aa0b3c28b80030f7220e413280191e41000604881df008a04ec6de80011e720b3c1564001827636f409a8e31014e26ac74b813900620b640658ec30f72000479e83111d5a073479986a50d8e3bf2048c655008a15c42ae8569195602443858376812301142b785690ae219542ae8cab01fe15f41778659271e13b2042c37706160e82024c09701110116795803f809200fc01780451d1a07941c08e630e663bca024c03f048e011474680491a6e02141258ea30d5646cc794403f807e3ae40f2809901223b3c78780a1062a3c9a050c0451d1a012478d803f03c208743f28eb908b20c34751409988420f3431c80068123024479187151e4e011401f833900e208ac23d96570f0e450c31a842b02110246022803f067201c4344822b2cce3564034407b879a001a024c0451d1a07941c08f292232398a022c03f008a0124832807a80930114024826f05ce07544098f2880933bcc02282e70122021402481d48123011413687f2810b3c8c69b81031e35011676780ab0072011417a8084808b3b3c01c8f25008a00fc75c86cf01223b3c0558039043e079404c8d3706560ca47878ea3079a0a3c3fe879f1de621e443a8f2281233b3c0558039043e024417a847d10ea3bca048cecf00720216042804584e63bca01fc03f001b01140f282c9052e001c04882d9044e0c2c1838f251e4e3c3c38683cb1e463b840068ccd05da3ca2048c0451d9e045c04280390e7e3c9c7798715174d00fe022809105a60b7c76780851e4a00e413b803e812301141ba94d11e49011604880ab05c602841918044814302440598213199a079404c80ab00760b74746837b07023ca47708e631de6055c1ff80230d3a167c46b409186163c9c16b896d1e4a0b2c327870d1e4502164ab8088807f1c744864039807e021405080910db21bdc01f8085058a024401c86890d260b440d784c3057902160178065004200e4061808506961c2437d91430ac61342042c02f00ca008401c80c3010a1c0c37d856309a201dc051926508f102160328021007215b40cc8189000d00e601f80d700e200bc03280b501c2036404280690696011420c8323007238a428080e90e1616da06bc02f00ca02d401f808500d2030c37182e306961c2437d84190cae18a47468eb910fa212c296851f0a0a141c24a40cf8b0e001a05ac03f010a00bc03482c5067e1062042c065010a0082034c63506c2194201fc0650bee19e4b1882291e6e1c6c798402f807e091c03482ff0a7a00bc067824701b9011612988931daa1c7479a402f807e01a40228071196a00ba022c03f048e11a40a78045005e00fc1a48095027a091caab83b301ad0116123814f005e00ec01f868900d20bfc6618ec707c23b3c022841b0d821a9c35480b511ae068c04d40b5812a020420d866d0d5202d41de4045829e00fc344802f048e01a4022856f0d8604c4198414f807e00bc0348cb505f1035e5768ef8805f091c03482ff008a00fc69480d705ca34ac1a48d2f009234840a785f702863444054802f01961ed43fc887729ee)))) (q (q (ReplayFast.packedGroup 6 0x6e00d81830391006e2b8855d009e15445c381b3022d0026001830f004a0ab4009856f060a0c3410883ad044e155400d865d0cce1aac35782430d5a00a40e7809b08120ed430e8c470072002200dc003061a0c141a98025055a004c2b78211075a089c00d802300521a3402540298022171ca0240238ade084400f83ef230e073c151836b0d26008c06c808280370d4c108805d013610242189501039e061c1d48c470769004e01280448013084404281cf08b603042418181237d000e0358063065e0094001847d05c600a4492833500ca0b8c00f8283050a1a14020811f07d6052402a4003804a00a4001801f00d6018c1978925066a0a6400480f90606075421695f68013004c0358063065e0a6419a8925004a00a40408059003610a400f83032bee009401480350a7e044400484aa80b300940148493004a00a40358063066a0204492801b84ce016400d4081886a124c2ce81d4802701ac031832f05320cd449281010025018e031802500520204b31808c8103009401493f680c70094014806301020894a6983fb08fa0b8ca83816c8103018c0208637003e1b6c0128029025a0be40a48297063e008c00384a70102102c312406380c60236012801f06060be4171831f028d01ae00f8025011a01aa017c6ab005d0236023804106be0be2035c211004a00a400f83eb00c60be418d806b07be01740a3406b803e009401483eb0db608440328239085a0fd402a4063804a00a4001c2250005012e1e7809280531a4c346847c804b009404e804b08960664003840b0131009603580e50c960094071809d00960aa422584230872103c00f811b0052018c113831706162f3c0418109008e085409280a5011a001c0e38509086e1e243b78c4706b6435a052ceb71e263c4475084df1c4d02360648a85078a02941ea4063803e0274014811b00d60394325802501c6012c1d1844b084610e42078303087e01c4142804702660a5c1918007024a043406483c5014a082a014c31500c5009604e804b089610e400f80250052001c08d8885062a023208dc3110d7d023644283f3072e0c2c1e6814a80530094025809d089610e400f829700e20c440904025809602742258439003e10f4123809d011a012c22584230872103c00f802502c20dbc0144025813a012c225830d060a009430c861b091233041da8007079a0f4a012c305003e0274041804704220234025844b084610e42078025014a03641054025848e0ef401240e58096103ca19806a813b007c0258439089601ac1d1808d013a18d4300800701ca043e16c80e78776016a072c2f9044e0ecc59b858a813b1a4c00f82e305de027437940a583221d542eb4099816e0a2c0a8408d809e01ae07384a3003e0264035804b011a0a5c072951d000e112c385840b014904367658d330236389a072c047083a034204cc08d06160c2416b80e70096108c04c84a280d70234073804b0846056c251806b05ae0c2404cc6590a8d01ae02580e70946007c20784390896023414c844d02b6084c2118099050a18dc07e80e5029207a4235911900d5039602584390896007c04c828501ce128c2078139011a0a6414b844d02b6001c109842305c6039418f810f021a0fdc064820b07890396025844b003e103c21c80e7011a0a64226815b0426128c04c80fd0c6e0a14211817e8133012c0738439011a0c6c1159680811b057404c801f0272039c2a4848d02b20ce4113816901ca05140b981850d26020c061812b0f861f144258881011a2f4c59e8bd7227e18b49c3418582e651c4b3181d482e7039c2518169021a012c207816d802e099a0b4c0170096108c07381590946151c30f8611220a089c21c840f02da05cc0b4817f80d644640d0406b8b525774216806b03220ef477d41738096056422586930d2e1b3489a416d8096056404c844b061a05b4349822b213e429c38690a482db012c21180e702b2128c2a3861d0c3e0c341da8611081e05a40848267047e04a20b4c61f0c2251c4b3181e8813305dc04c815d81ce056e38584a28133026400b804b0896056c75d8ebd0e1a3afa0adc693084208ac2324159803e0a6c038814f8d261bca0a5c4551a8a12147a94145821e128a09cc04b089610e400f822b1e66118c6a04121a98e09644e540e7809610e400f80210242039c1ae83a505f1048600f804b0872112c01082ad00b70a14032404b80b60ab402d8021003e0c0c34984a7009606fa07ec61f03860a9204fc63703cd016e254805b0d26129c24985ef001d016e02d869702b608940ea405580aa075202dc05b009e089c1a8405b803e0c0c02384710bde129c34b90e12952074c2c68d5b0c6a016a005c12100161c7c38b83f8809b1d5415b401f809a08ac00f405b94ee124200fc04d013e007c173802105ea0fa405680fd00b502b6056807906a903f629d84a280b7013404f801f00420bd407e813902a2016c03c94e9218104e638d871d2176392ca74811b1b1d03f6026801f05ce00841178079202a53a4a4f8d7280b7394408d8d92809b1a6c02684a700d21a6c3f9804d2756129c00f82f505ce027c1fd820f084652a4133805b223e1e0c248409f8d360134253844b000501e62b4857108221b9200fc01f05d2083c026869b2756129c3f983fb04ce021c00d80d4803f1fcc0a2835d01fa083c026869b07d6) (q (ReplayFast.packedGroup 6 0x9d40d683d9042e0082000c00100a20d5c39d80272286009cb3880010456011c32d8271003e0032013c001002e1cec0ce802b006a08ac0138046806b000400b873b033a0adc31b858d00a2127c2f794a90f061e1c05d8007006a05e2015d6710921009e34c93d727060ada000c0010c6a013c0158051004e083c34c826d0fea4f5c39d9675056e017c2f7913329320452013c05100560f6401c8226800300ac0ea822b00a2446430680172ce21cec00084a3095203fc013865b04f2021c0fe8266805702ec02b9671005614c401c821680571cecb3880570456014402e80ad04f200ac34b916927ae05dc03c805a80bb12a4012809280b702b416b85a100b9015e31a873b0a1616342f785a70e5e02c4018865080a71a44b2d858d22dd01461d980f50e75012600b80770e75011e1ec802112da07f2006c057001a058c38f871d02f900e60a68279096900c601280470949003615c8162800b25b404b896d00a61a040288257000a10bc38a82e3009200c400683f106c60094243821d0fca45cc459831d0a4d00c64b682e329a20b641ec400d92da014c340805104ae001421782e300923824012896d00a61a040288257000a10bc171838106f6367c6f78de91c0a055c10e80390fce380c4038457069900160288715001a016c09b8e2d00b60034029806b001a016c09b805100a6095c340896d05c60b0401881ff000a0c740b3832c80d725b416c94d105c60f64035808b00fe04dc109838106f638fc70c8e3d07aa069a02dc96d05c6534416c86b101cd0036a6880490019014e02494d1001a014438a94d11d261b640a794d11d160c74028896d05c653440298e7d014e3682029d4d100a604dc70d405380a21c544b682e329a20b6435880530102009430a81430652016a040c0510e2a5344024808080a7014438a94d10092014c040c0811f0d014e028896d05c6534416c86b1004a0254052831d1a8e014c68e8d4f1a26350c053c0331122462a029c6b107ae014c6cc8e33155a38d2029c0530f5a1ebc8b987b723160a7a052c7151f06354c71b8dcf0066096c72e409592da0b8ca6882d90636016a028c96d05b20144a688e8080a325b416c805105c6369a028c6b100a225b417194d1021d01464b682d929a20b8c1ec868112da0b6402880a703fe091c35c809507663fb2028c04912da0b6470f896d05b204dc80940498e3e0124028896d05b21b64a68814f1ebe11bc1bd900929023f82040c96d05b20202028c7190e2601441858f3480a31c7c38c8ed280931c7c38c8549098601240a88051014a134c38580690569029600786b1091a15242618163057601243898719026a0c2c72680cd1c1d01460248549098619fc38c8051014a0b5c70980690455029600780490e321c7c33f84c300a200846f04049898619fc38f871312da0b6417180510092378a028c00f0a2a00cc4b4404992da0b8c16c870b0a92130c02880ef009101462618050813f18d40108040813b143c2cb827b016d003e007806192da1bac20a815080a3152403440158e1629d430e8060801f15242b8856f0ad201a4372834b001e08c458f801525e6040c5c192610c09003e2b485710ade152403486e50696003c1c780d702060f4c0288b1f0bc2088c0b28b8318ca498462040518ad215c4372834b0ade03bc07f86e52a5218bc4678c40802b15a42b8856f0a9201a4077801500a22e0a00ac569001e2ad41c7400f8a9215bc8a183fb01de03c40078267002a1c2c2dd409387f654aa016c40d0059023637f87068113023403281d50336022409d86a280930124032408d85560084096408581fe08c40c7809502de12ea041c55300ea16e2040c2e301d901ae09e806480c70fbc19e400781ee001a02ec1dd000d0166602800680ab14240034051888e001a025c3c902510106300800680730f24817403587925a8a017c093000d00a65ca800680471db4003401b876a001a009c1c7000d004637581b08013235c089400380060eb40128009228611c2004c003004a01a2001c003055a009400480110d261a3403c85c08023009400182ad001215bc2b4857100220c4c1d6801301de03c425586e5020e03fc07e809f0a7e0bbc30e85c1012602f2009c00300220c4c113918303b10026115800300220c241898009044e009400f8cff1f1208d47d590c3213203ec7ea90d90ffa073485d905d05da4312008c0130022000c15680250ade15a42ae8571068232aa008c0130012000c11382ad067200942b78341009e004419b84211e9203742ae85690df2157400d8b3925e62b4200dc01b157e0e54592401b88be209c415913b01e648ac5c44011804a000c1838f4d00060ab42b78025068215742b486f9052e001c00182d7060e0b6401282ad0ade0d042ae856906722dfc2b7842500a2105c1b8811921fd00260048003061e009415680130ade0d0402780ee8013006c004800700060c3c01282ad002615bc1a0830d075a089c011802901de1b042b7855d0ad208fc108809b06c2009400885d303921be40e58b1a805300240038003061e009415680130ade0d042ae85690d261a342e084030df1008e04d856f004a461c077802306c21a340084023804a03bc2b780df0d82004200dc009000e000c1878025055a004c2b78341061a08441d682270672090c35682410036026c01783610e69) (ReplayFast.packedGroup 6 0x193400485bd0a1a188431a86e9195e34ea00fc01b0c6a024200dc0190c7e07b4027873d000e01bc24f9143003e008c01a4013802200640f68007004e1584007863f009e1cf401b8073005a004c00d8343025d00b60088007004e158400780370c7e00640f6804f0e7a019c9cf87dd24a20552013c00f002a001a011c0110c7e00640f6804f0e7a1584374815f0ab6181c0574019801e0044003802f005a1cdc011806f06c20aa407f856900620e4c3aa8131004e0062018c011000e008c037856905520d84017802d0756004c02783650c6a00c40298caf003e33f40b840318022013c0178389000e008c037856905521cdc15b905a804700440178007005a0eac0118013009e0d9431a85612afe0e442f7880d195e00c41c993ed00f900c639b8007023a14cc013905a805b00b4017c04f000e127404782f324c2057c09180c3002a00bc00b81f2805f0044017850d0dd21662017c011005e55fc2a5402f802201cc8f485430e921e9a016c7370816009c31e967102a1001e008800f007200b401d80470c7e010c0228737005e0e4431a858d000e00c42058027078607e2018c635036e32bc2058150805f004431885030a9e18ec31a8585006200bc3b395750ee602840af88b501860de441e402f8022008c01780070b02173c2e685cb011901160088045007700b400780390c6a013c1d585b90e0212dc01d804900621944286802b096a008406a8266809300442818631020a03a42cd8023005d00ee008800f009e12dc2dc8039075600b431a85c30bde001c2868105006100b601c800f005a17bc02383ab00761432023c011001e0d842f78039008e55fc1c84047802201163ed800e8087004403a8552805b004401c800f0c7e020c00880450072003c31f804f0e7a011c016804307561c04024810501b9012631a86510ca600ac3c284b5234e099a021c0110072003c31f804f0e7a17b403a8631089e010c06e40478b1a0116007863f0072013c39e801f0076154c018804501b900ee008800f0c7e01d42dc803100760372018c011006a01bc0af818c805b004400786350c7e00c406e80450ca2011c03a87010059011e00780390e0a00b60158143005a0ab2022c0110c6200e4007863f009e1cf401d83ab0bda113c021c92d072500ee0088039001e18fc02780490e7900c600786350ca2194c3c087850162010c0d080130386011c2578031002e01142eb804b00760a82025c00f0c6a068400985a3002e013c016835b0e760adc77d404980ea04142dc4047837e04f4016404587de10cc016820c8087003c31a86530f02013c0e9846d173e197c33787390086113c15b863c808702fc067403983ea003a00cd05b19ce41c42eb86930d12006200dc023012e037400d4037893e011200fc0110a1a031c1c84015855201a2008c01108220004170401180c2007c01081d502be00443778027002a130401b8635013e012c8e84037803e127437a93350dc900560af80110dde007c35e804f033a1b941c78ae10de1004600f86bd00221304027819d030e1b941c78061004207540af932b0a9215ac2ac80850df1004600f80150022018404f4011806e25b40084037806e007c00a86bd0042066c15680d500ca0f5401380da806f007c00a86bd00da00ac8a191dd071d00d631a81bf034225b40088012805704f40a0819b03aa01940e281c3006d005600a85eb003e127437a817b0dca18ac93f887f24a200d4015806d027a080c0cb402b806a1b94315927f10fa442c1ed8637005500d637280150ad6011200ac01f093a1bd40bd806f0dca18ac2f3927f10fe49445e3801f00de1b94315927f10fa442c0c980150c6e0a4a00ac01f00de1b9401580450ab2005437c402b803e127437a86e50c5649fc43e91f510f644ec0bd802b008206f493681f1055a12f2015c021027e02aa00fc01f004e165c014c40b0069007e37285710c561bc4115864310fa21fc8fa88712bf2485401486ee801f00041158efc8003000400f8039001e18dc01385ff045653042f7802a807311ec026400f803e003c01c864d045500e600f8027001e00e423d834b082208ac1d982b700861ac404e40438c6a17142ff80250822005c02181d5034203841ad83d50542175c0248062808717fc31a80e324c217141a580250822005c980805100ae0124154807b0c46034c02181d314ee011a024c4af009214e43114057867a089c10c4051801200f4219820a808f18d4023847680930d2c25782190a6e011eb2f80988073003c01385ff0072007a01fc303021e0be201cc02107ce075400b847b04560ecc15b848b033619341ae812702861cfc73a400f804e17fc00f800f004211ec11583b306ba0222007c01f001e00fa013c01f004e08aa01ac41501ad002646b8009016a02e2013c02700c217bc00094c10c6a00ae0128650804f013c31f82b724c21cf4013838f0a1a01d41c8402783f609f4a3f81650bc221ac02c87ab045a4ae41d5401f80023cfa001c69329ba000a006c29b07090006000868b001a09ecb42400d8942000434596710e764d5c37385910c6e1b046ac827507f60f64038943f0166003402782b7031636148a1400d84561cec000868b26ae35641fd86370d8209d41ec943f001a59c403880b304d209fc8b486e709420124b40816b056d0036000868b2ce21cec9ab86c11ab2))) (q (ReplayFast.packedGroup 4 0xaa400d85ff004a101c93988c7117e1ac43e3800900da005498b819a802b001c0089273116a1d9c203800f0c6a194c2ff80e3009e0d2c31881b70c36070c00a81d5007a007416c8227013612c43e58785066d0076008846f0772098c28882da802b001c2ff965f05c606aca83820c8013001c00786350bfe038c1b0803900c6044406982ef0c450006003800f0bfe002425782ad094200ac010801501aa050c00083d50b6a19e420240178d121b0a004c0070022006c2ff8025001e1ba424f834b002e00742478009080e075c237815f05de0752004c0070022006c007849f0bfe009400b801d0c6a1ba400f80090081007e003800f0c6a17fc02a401d8022003c027863f003e01d4594801d000d007e0038039001e013c560801d8822001c007804f069617fc2878227014619c200bc0070bfe007400786350bde168c0ba801701fa32ba00cc011000e17fc00c401ba9ba199434a868900361c2c25780070bfe0ab4007802b004200fa00dc011000e1bfc00785ff074600661a5934f01ae22548fa9272802b001c00785ff0042066a009c401057e107c1b18367015200cc22c91768013030c008815f0b320052003c0070c7e003a003c011000e01d400c4007801e004431f801903da013c39e801b000e007c154801301d601cc3aa8a750c32) (q (ReplayFast.packedGroup 3 0x4002800b001a0d8c001841f0bfe0ab416c80c500120052005c007001a000cb33800f0bfe002c1568227009e028c00b81528017001cb3385ff06e6002c1a583470d120e1436180d10db20984009400d800e17fc0f5965f001a002a002c007000217fc37f94dd0da61a241d88019055a0014010805e80370dcc1a5806e802b000400a82be8007001c2ff8002802b001c00885ff051a0a4493986c90da222f402f889906724d3c1564009800e00ccb2b85ff0ffa1ffc41c87bb01960d2c1b982e9068a1a1c24b85952c4e042a000c001001e0e8c31a8009008200a4003965f06960baa004c011000e003c1d1834b06c2) (ReplayFast.packedGroup 1 0x4400780010ad2158403740018022001c00086e908220542000c0070822001c000800f000a002c00d80070022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36094 : (runProg 6 (evenMask 217) (s36094,get4 s36094 0) p36094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6667 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h56 h58 h62 h64 h78 h80 h87 h90 h102 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z7663,(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4630 u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1519,(R Z5470 u124 124),Z1519,Z1519⟩,⟨(R u45 Z2300 45),Z7013,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z174,Z3761,(R Z7785 u58 58),Z174⟩,⟨Z1036,(R Z4851 u102 102),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5761 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z336 87),Z4030,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1146,Z5006,Z1146,Z1146⟩,⟨Z1890,Z6673,Z1890,Z1890⟩,⟨(R u56 Z2790 56),(R (R Z7363 u16 16) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4327,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1324 26),(R Z5286 u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2100 u120 120),Z6858,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u127 Z3241 127),Z7463,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7683 u58 58),(R u65 Z32 65)⟩,⟨Z922,Z4739,Z922,Z922⟩,⟨Z1572,Z5657,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z7057 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z191,Z3854,Z7812,Z191⟩,⟨(R u87 Z1082 87),(R Z4876 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1777,(R Z5799 u124 124),Z1777,Z1777⟩,⟨(R u49 Z2588 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z4088,Z365,Z365⟩,⟨(R u87 Z1189 87),(R (R Z5033 u102 102) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1967,(R (R Z6748 u16 16) u80 80),Z1967,Z1967⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z593,Z4476,Z593,Z593⟩,⟨Z1392,(R Z5324 u124 124),Z1392,Z1392⟩,⟨Z2200,(R (R Z6917 u16 16) u80 80),Z2200,Z2200⟩,⟨Z3325,Z7533,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R Z7722 u64 64),(R u65 Z65 65)⟩,⟨(R u87 Z980 87),Z4777,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1609 87),(R Z5682 u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2456 u64 64),Z7138,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z244,Z3879,(R Z7839 u64 64),Z244⟩,⟨Z1108,Z4931,Z1108,Z1108⟩,⟨Z1847,(R (R Z6242 u16 16) u80 80),Z1847,Z1847⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7330 u16 16) u58 58) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z398,Z4212,Z398,Z398⟩,⟨(R u56 Z1216 56),Z5210,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2044 u111 111),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7398,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4522 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5375,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),Z6933,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3392,(R Z7587 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7761 u28 28) u58 58),(R u65 Z125 65)⟩,⟨Z1019,Z4803,Z1019,Z1019⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5720,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7179 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3990,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1129,(R Z4958 u102 102),Z1129,Z1129⟩,⟨Z1874,Z6482,Z1874,Z1874⟩,⟨(R u113 Z2726 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4268,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1244,(R Z5260 u102 102),Z1244,Z1244⟩,⟨(R u56 Z2061 56),Z6802,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3105,Z7429,Z3105,Z3105⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4568,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1490,Z5445,Z1490,Z1490⟩,⟨(R u43 Z2246 43),Z6978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3465,Z7636,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R Z7671 u58 58),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4652,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1524 26),(R Z5478 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2310 45),(R Z7025 u58 58),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z178,Z3765,(R Z7789 u58 58),Z178⟩,⟨Z1041,(R Z4856 u124 124),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4039 u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1177 87),(R Z5013 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1931 109),Z6690,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u127 (R u87 Z2831 87) 127),(R (R Z7367 u16 16) u80 80),(R u127 (R u87 Z2831 87) 127),(R u127 (R u87 Z2831 87) 127)⟩⟩,⟨⟨(R u107 Z551 107),Z4334,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1360,(R Z5295 u124 124),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6874,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u127 Z3248 127),(R Z7478 u64 64),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7688 u28 28),(R u1 Z37 1)⟩,⟨(R Z933 u90 90),(R Z4743 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1584,(R Z5664 u102 102),Z1584,Z1584⟩,⟨(R u45 Z2331 45),(R (R Z7062 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R (R Z7817 u58 58) u64 64),(R u1 Z200 1)⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z1781,(R Z5817 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z376,Z4104,Z376,Z376⟩,⟨(R u87 Z1193 87),(R Z5044 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,(R (R Z6766 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2893,(R (R (R Z7386 u16 16) u58 58) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z611,Z4480,Z611,Z611⟩,⟨Z1401,(R Z5355 u102 102),Z1401,Z1401⟩,⟨Z2204,(R (R Z6921 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R Z7733 u28 28),(R u65 Z69 65)⟩,⟨Z990,Z4784,Z990,Z990⟩,⟨(R u127 (R u87 Z1613 87) 127),Z5693,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7165 u58 58),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3973,(R Z7844 u58 58),Z263⟩,⟨Z1112,Z4941,Z1112,Z1112⟩,⟨Z1853,(R (R Z6258 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2681,(R (R Z7334 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z403 u80 80),Z4220,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1220 56),(R Z5214 u102 102),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(R Z6783 u28 28),Z2049,Z2049⟩,⟨(R u43 Z3009 43),Z7406,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z657 109),Z4534,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1466,(R Z5382 u102 102),Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6939,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3399,Z7599,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R (R Z7765 u28 28) u64 64),(R u65 Z130 65)⟩,⟨Z1024,Z4808,Z1024,Z1024⟩,⟨Z1656,(R (R Z5729 u102 102) u124 124),Z1656,Z1656⟩,⟨(R u113 Z2512 113),(R (R (R Z7186 u16 16) u58 58) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,⟨Z1134,(R Z4963 u124 124),Z1134,Z1134⟩,⟨Z1878,(R Z6549 u28 28),Z1878,Z1878⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7351 u16 16) u58 58) u80 80),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R Z481 u14 14),Z4276,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u26 Z1258 26),Z5268,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u56 Z2065 56),(R Z6819 u28 28),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7435,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4580 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1497,(R Z5451 u124 124),Z1497,Z1497⟩,⟨(R u43 Z2250 43),(R Z6990 u58 58),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3491,(R Z7647 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7675,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u62 (R u26 Z1532 26) 62),Z5489,(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2315 109),(R Z7032 u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z182,Z3774,(R Z7793 u64 64),Z182⟩,⟨(R Z1065 u23 23),Z4862,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1743,(R Z5776 u124 124),Z1743,Z1743⟩,⟨(R u113 Z2553 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z348,Z4062,Z348,Z348⟩,⟨(R u87 Z1181 87),(R Z5018 u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1950,(R (R Z6715 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u56 Z2844 56),(R (R Z7372 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z558 107),Z4346,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1383 u28 28),Z5315,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6879 u58 58),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R (R Z7488 u58 58) u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7697,(R u1 Z41 1)⟩,⟨(R Z958 u23 23),(R Z4748 u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1601,(R Z5669 u124 124),Z1601,Z1601⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u65 Z225 65),Z3866,(R Z7828 u58 58),(R u65 Z225 65)⟩,⟨Z1100,Z4921,Z1100,Z1100⟩,⟨(R u107 Z1815 107),(R (R Z5825 u102 102) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,(R (R Z7321 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z380,(R Z4112 u124 124),Z380,Z380⟩,⟨(R u87 Z1197 87),Z5197,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2023,(R (R Z6770 u16 16) u80 80),Z2023,Z2023⟩,⟨(R u113 Z2928 113),(R (R (R Z7390 u16 16) u58 58) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,Z4492,Z615,Z615⟩,⟨Z1411,Z5363,Z1411,Z1411⟩,⟨(R u43 Z2213 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3353,(R Z7563 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R (R Z7739 u28 28) u58 58),Z88⟩,⟨Z996,Z4790,Z996,Z996⟩,⟨(R u127 Z1617 127),(R Z5709 u102 102),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7169 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z272 u14 14),Z3981,(R Z7850 u64 64),(R Z272 u14 14)⟩,⟨Z1121,Z4945,Z1121,Z1121⟩,⟨Z1862,(R (R Z6278 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4233,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1229 87),Z5248,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2053,Z6788,Z2053,Z2053⟩,⟨(R u107 Z3041 107),Z7414,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4553,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1471,(R Z5391 u102 102),Z1471,Z1471⟩,⟨(R u107 Z2238 107),(R Z6945 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3434,Z7608,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3722,Z7772,Z158⟩,⟨Z1028,Z4840,Z1028,Z1028⟩,⟨Z1664,Z5738,Z1664,Z1664⟩,⟨(R u113 Z2516 113),(R (R Z7255 u28 28) u58 58),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z328,Z4010,Z328,Z328⟩,⟨Z1138,(R Z4994 u102 102),Z1138,Z1138⟩,⟨Z1882,Z6610,Z1882,Z1882⟩,⟨(R u62 Z2754 62),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4284 u102 102),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),Z5272,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2069 56),Z6824,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3151 109),(R (R Z7451 u28 28) u58 58),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4598,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1501,Z5458,Z1501,Z1501⟩,⟨(R u107 Z2270 107),Z7002,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3500,Z7653,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z7679,(R u65 Z27 65)⟩,⟨(R u26 Z894 26),(R Z4700 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u78 Z1548 78),(R Z5500 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2323 109),(R Z7051 u58 58),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z187,Z3829,(R Z7807 u64 64),Z187⟩,⟨(R u87 Z1071 87),Z4869,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1756,(R Z5791 u102 102),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z4078,Z357,Z357⟩,⟨(R u87 Z1185 87),(R Z5026 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,(R Z6730 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2852 56),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4358 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1388,(R Z5319 u102 102),Z1388,Z1388⟩,⟨Z2177,Z6886,Z2177,Z2177⟩,⟨Z3317,(R Z7511 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7708,(R u1 Z45 1)⟩,⟨(R u87 Z968 87),Z4773,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u127 Z1605 127),Z5675,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7086,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7834,(R u65 Z232 65)⟩,⟨Z1104,Z4927,Z1104,Z1104⟩,⟨Z1833,(R Z5854 u124 124),Z1833,Z1833⟩,⟨(R u56 Z2647 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z389,Z4196,Z389,Z389⟩,⟨Z1201,Z5201,Z1201,Z1201⟩,⟨Z2029,(R (R Z6774 u16 16) u80 80),Z2029,Z2029⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z631 45),Z4514,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨(R u43 Z2218 43),(R (R Z6929 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3375,(R Z7576 u58 58),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R (R Z7752 u28 28) u58 58),(R u65 Z115 65)⟩,⟨Z1005,Z4794,Z1005,Z1005⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5714 u124 124),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z7175 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3985,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1125,Z4954,Z1125,Z1125⟩,⟨Z1867,Z6459,Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4242 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1235 87),Z5253,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2057 56),Z6794,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R (R Z3074 u28 28) u58 58) u64 64),(R Z7422 u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4558 u102 102),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1484,(R Z5405 u124 124),Z1484,Z1484⟩,⟨Z2242,Z6962,Z2242,Z2242⟩,⟨Z3460,(R Z7628 u58 58),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3756,Z7778,Z164⟩,⟨Z1032,Z4844,Z1032,Z1032⟩,⟨(R Z1674 u80 80),Z5754,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2520 113),(R Z7288 u58 58),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4016,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1142,Z5002,Z1142,Z1142⟩,⟨Z1886,Z6629,Z1886,Z1886⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7359 u16 16) u28 28) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z512,(R Z4304 u124 124),Z512,Z512⟩,⟨Z1306,Z5279,Z1306,Z1306⟩,⟨Z2093,Z6849,Z2093,Z2093⟩,⟨(R (R u62 Z3182 62) u64 64),Z7456,(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨Z750,(R Z4612 u124 124),Z750,Z750⟩,⟨Z1515,(R Z5465 u102 102),Z1515,Z1515⟩,⟨(R u107 Z2277 107),Z7006,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3517,Z7657,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7664,(R u1 Z4 1)⟩,⟨(R (R Z775 u80 80) u111 111),(R Z4632 u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u26 Z1520 26),(R Z5473 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2301 45),(R Z7014 u58 58),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3762,(R Z7786 u64 64),Z175⟩,⟨Z1037,Z4852,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5762 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u87 Z340 87),Z4031,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1147,Z5007,Z1147,Z1147⟩,⟨(R u45 Z1892 45),Z6674,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2793 56),(R (R Z7364 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4328,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R u26 Z1329 26) u28 28) u58 58),(R Z5287 u102 102),(R (R (R u26 Z1329 26) u28 28) u58 58),(R (R (R u26 Z1329 26) u28 28) u58 58)⟩,⟨(R (R Z2101 u102 102) u120 120),(R Z6868 u64 64),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u127 Z3242 127),Z7471,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3609,(R Z7684 u64 64),(R u65 Z34 65)⟩,⟨(R Z930 u90 90),Z4740,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1573,Z5658,Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R (R Z7058 u16 16) u28 28) u80 80),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z192,Z3858,(R Z7813 u58 58),Z192⟩,⟨(R u87 Z1083 87),(R Z4877 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1778 u102 102),Z5802,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2591 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,(R Z4092 u102 102),Z366,Z366⟩,⟨(R u87 Z1190 87),Z5036,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,(R Z6763 u64 64),Z1969,Z1969⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7383 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z599,Z4477,Z599,Z599⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2201,(R (R Z6918 u16 16) u80 80),Z2201,Z2201⟩,⟨Z3327,Z7534,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R Z7728 u58 58),(R u65 Z66 65)⟩,⟨(R u87 Z981 87),Z4778,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1610,(R (R Z5684 u102 102) u124 124),Z1610,Z1610⟩,⟨(R Z2457 u16 16),Z7139,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z247,Z3881,(R Z7841 u64 64),Z247⟩,⟨Z1109,Z4932,Z1109,Z1109⟩,⟨Z1849,(R (R Z6246 u16 16) u80 80),Z1849,Z1849⟩,⟨(R Z2678 u124 124),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4214,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1217 56),Z5211,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2046 u111 111),Z6779,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2999,Z7399,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4524 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5376,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2226 107),Z6934,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3393,(R Z7588 u28 28),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R Z7762 u28 28) u64 64),(R u65 Z126 65)⟩,⟨Z1021,Z4804,Z1021,Z1021⟩,⟨Z1652,(R Z5722 u124 124),Z1652,Z1652⟩,⟨(R u113 Z2509 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3992,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1131,Z4959,Z1131,Z1131⟩,⟨Z1875,(R Z6486 u58 58),Z1875,Z1875⟩,⟨Z2734,(R (R Z7348 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z474,Z4269,Z474,Z474⟩,⟨(R Z1253 u120 120),Z5262,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2062,Z6803,Z2062,Z2062⟩,⟨(R u62 (R u45 Z3111 45) 62),Z7430,(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4570,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1491,(R Z5446 u102 102),Z1491,Z1491⟩,⟨(R u43 Z2247 43),Z6979,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3467,(R Z7641 u58 58),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7672 u64 64),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4656,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5482 u102 102),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 Z2311 45),(R Z7026 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z179,Z3767,(R Z7790 u64 64),Z179⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z344,(R Z4040 u124 124),Z344,Z344⟩,⟨(R u87 Z1178 87),Z5014,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1939 u102 102),(R Z6694 u58 58),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u127 (R u87 Z2833 87) 127),(R (R (R Z7368 u16 16) u58 58) u80 80),(R u127 (R u87 Z2833 87) 127),(R u127 (R u87 Z2833 87) 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4338 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1371,Z5298,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6875,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u127 (R Z3258 u111 111) 127),Z7480,(R u127 (R Z3258 u111 111) 127),(R u127 (R Z3258 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7693 u28 28),(R u1 Z38 1)⟩,⟨(R Z934 u90 90),Z4744,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1598 u23 23) u63 63),Z5665,(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7064 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3862,(R Z7822 u64 64),(R u1 Z206 1)⟩,⟨Z1097,Z4889,Z1097,Z1097⟩,⟨(R Z1782 u102 102),(R Z5818 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7318 u16 16) u58 58) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4109 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1194 87),(R Z5048 u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,(R (R Z6767 u16 16) u80 80),Z2018,Z2018⟩,⟨(R Z2916 u58 58),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2916 u58 58),(R Z2916 u58 58)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4482 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1407,Z5357,Z1407,Z1407⟩,⟨Z2206,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2206,Z2206⟩,⟨Z3339,(R Z7556 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R Z7734 u28 28),(R u65 Z70 65)⟩,⟨Z992,Z4787,Z992,Z992⟩,⟨(R u127 Z1614 127),(R Z5695 u124 124),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2475,(R Z7166 u64 64),Z2475,Z2475⟩⟩,⟨⟨(R Z268 u14 14),Z3974,(R Z7845 u64 64),(R Z268 u14 14)⟩,⟨Z1113,Z4942,Z1113,Z1113⟩,⟨Z1856,(R (R Z6265 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R Z7335 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4224 u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1221 56),Z5217,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2050,Z6784,Z2050,Z2050⟩,⟨(R u43 Z3015 43),Z7408,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4536,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1467,Z5383,Z1467,Z1467⟩,⟨(R u107 Z2232 107),Z6941,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3413,Z7601,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3715,(R (R Z7766 u28 28) u58 58),Z139⟩,⟨Z1025,(R Z4810 u124 124),Z1025,Z1025⟩,⟨Z1658,Z5732,Z1658,Z1658⟩,⟨(R u113 Z2513 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z315,Z4006,Z315,Z315⟩,⟨Z1135,Z4991,Z1135,Z1135⟩,⟨Z1879,(R (R Z6561 u28 28) u58 58),Z1879,Z1879⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u78 Z486 78),Z4277,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1292,(R Z5269 u102 102),Z1292,Z1292⟩,⟨(R u56 Z2066 56),Z6820,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7442 u58 58),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z4592 u102 102),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1498,Z5454,Z1498,Z1498⟩,⟨(R u43 Z2251 43),(R Z6992 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3495,(R Z7648 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7676 u58 58),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4682 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 Z1534 62),(R Z5491 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2316 109),(R Z7033 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z184,Z3826,(R Z7794 u58 58),Z184⟩,⟨Z1067,Z4863,Z1067,Z1067⟩,⟨Z1744,(R Z5780 u124 124),Z1744,Z1744⟩,⟨(R u113 Z2554 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z4064,Z353,Z353⟩,⟨(R u87 Z1182 87),(R Z5021 u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,Z6716,Z1955,Z1955⟩,⟨(R u56 Z2846 56),(R (R Z7373 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z565,Z4348,Z565,Z565⟩,⟨(R Z1384 u28 28),Z5316,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6880 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7490,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7701,(R u1 Z42 1)⟩,⟨(R Z959 u23 23),Z4768,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u127 Z1602 127),(R Z5672 u102 102),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2356 109),Z7068,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R Z7829 u64 64),(R u65 Z226 65)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨(R u107 Z1818 107),Z5838,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2639 56),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨Z382,Z4193,Z382,Z382⟩,⟨(R u87 Z1198 87),Z5198,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2025,(R (R Z6771 u16 16) u80 80),Z2025,Z2025⟩,⟨(R u113 Z2934 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4494,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1412,Z5364,Z1412,Z1412⟩,⟨(R u43 Z2214 43),(R (R Z6926 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3357,(R Z7568 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R (R Z7740 u28 28) u64 64),(R u1 Z89 1)⟩,⟨Z999,(R Z4791 u102 102),Z999,Z999⟩,⟨(R u127 (R u87 Z1618 87) 127),Z5710,(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7172 u58 58) u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z273 u14 14),Z3982,(R (R Z7851 u58 58) u64 64),(R Z273 u14 14)⟩,⟨Z1122,Z4946,Z1122,Z1122⟩,⟨Z1863,(R (R (R Z6286 u16 16) u58 58) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2708 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4234,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1230 87),Z5249,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2054,Z6790,Z2054,Z2054⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7418,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4554,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1472,(R Z5392 u102 102),Z1472,Z1472⟩,⟨(R u107 Z2239 107),Z6950,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3436,(R Z7611 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3733,(R Z7775 u64 64),Z159⟩,⟨Z1029,(R Z4841 u102 102),Z1029,Z1029⟩,⟨Z1666,(R Z5740 u124 124),Z1666,Z1666⟩,⟨(R u113 Z2517 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z329 87),Z4011,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1139,Z4996,Z1139,Z1139⟩,⟨Z1883,Z6613,Z1883,Z1883⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z500,Z4288,Z500,Z500⟩,⟨(R Z1302 u90 90),(R Z5274 u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2080,(R Z6828 u64 64),Z2080,Z2080⟩,⟨(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R Z7452 u28 28) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4600,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5459,Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z7003,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7680 u58 58),(R u65 Z28 65)⟩,⟨(R u26 Z897 26),Z4734,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u78 Z1553 78),Z5653,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2324 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z188,Z3830,Z7808,Z188⟩,⟨(R u87 Z1072 87),Z4870,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1771,(R (R Z5793 u102 102) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R (R Z7309 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z4080,Z359,Z359⟩,⟨(R u87 Z1186 87),(R Z5029 u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1964,(R (R Z6732 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u56 Z2853 56),(R (R Z7377 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4360 u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1389,Z5320,Z1389,Z1389⟩,⟨(R Z2178 u58 58),Z6892,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3319,(R Z7520 u58 58),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z7710 u58 58),(R u65 Z62 65)⟩,⟨(R u87 Z969 87),Z4774,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1606 87),(R Z5677 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7109,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7836 u64 64),(R u65 Z233 65)⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨Z1837,(R (R Z6170 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2648,(R (R Z7327 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z391,Z4206,Z391,Z391⟩,⟨Z1212,Z5202,Z1212,Z1212⟩,⟨Z2032,(R (R Z6775 u16 16) u80 80),Z2032,Z2032⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z7395 u16 16) u58 58) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u45 Z633 45),Z4516,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1456,(R Z5370 u124 124),Z1456,Z1456⟩,⟨(R u43 Z2222 43),(R (R (R Z6930 u16 16) u58 58) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3378,(R Z7577 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7755 u28 28),(R u65 Z116 65)⟩,⟨Z1008,(R Z4796 u124 124),Z1008,Z1008⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5717 u102 102),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7176 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3986,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1126,Z4955,Z1126,Z1126⟩,⟨Z1869,Z6474,Z1869,Z1869⟩,⟨(R u113 Z2718 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4244 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1238,(R Z5255 u124 124),Z1238,Z1238⟩,⟨Z2058,Z6797,Z2058,Z2058⟩,⟨(R (R (R Z3075 u28 28) u58 58) u64 64),(R Z7424 u28 28),(R (R (R Z3075 u28 28) u58 58) u64 64),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4560 u102 102),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1487,(R Z5409 u124 124),Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z6967,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3462,(R Z7629 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z165,Z3758,Z7782,Z165⟩,⟨Z1033,(R Z4846 u124 124),Z1033,Z1033⟩,⟨(R Z1675 u80 80),Z5755,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2521 113),(R (R Z7292 u58 58) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,(R Z4019 u102 102),Z333,Z333⟩,⟨Z1143,Z5003,Z1143,Z1143⟩,⟨Z1887,Z6658,Z1887,Z1887⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R (R Z7360 u16 16) u28 28) u58 58) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4324,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1312 26),Z5280,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z2096 u102 102) u120 120),Z6850,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u62 (R Z3183 u58 58) 62),Z7457,(R u62 (R Z3183 u58 58) 62),(R u62 (R Z3183 u58 58) 62)⟩⟩,⟨⟨Z764,(R Z4624 u102 102),Z764,Z764⟩,⟨Z1516,Z5466,Z1516,Z1516⟩,⟨(R u45 Z2297 45),Z7010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3519,(R Z7658 u58 58),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3531,Z7667,(R u1 Z8 1)⟩,⟨(R Z776 u111 111),(R (R Z4638 u102 102) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1521,Z5475,Z1521,Z1521⟩,⟨(R u45 Z2307 45),(R Z7020 u58 58),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z176,Z3763,Z7787,Z176⟩,⟨Z1038,Z4853,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5763 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨(R u87 Z1175 87),(R Z5009 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1898 45),Z6678,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u127 (R u87 Z2828 87) 127),(R (R Z7365 u16 16) u80 80),(R u127 (R u87 Z2828 87) 127),(R u127 (R u87 Z2828 87) 127)⟩⟩,⟨⟨(R u107 Z547 107),Z4330,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R Z5289 u102 102) u124 124),(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6869,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 Z3244 127),Z7474,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7686 u64 64),Z35⟩,⟨(R Z931 u90 90),Z4741,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1575,(R Z5660 u124 124),Z1575,Z1575⟩,⟨Z2329,(R (R Z7059 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z193,Z3859,(R Z7814 u64 64),Z193⟩,⟨Z1093,(R Z4878 u102 102),Z1093,Z1093⟩,⟨(R Z1779 u102 102),(R Z5804 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),(R (R Z7315 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z369,Z4096,Z369,Z369⟩,⟨(R u87 Z1191 87),(R Z5039 u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R (R Z6764 u16 16) u80 80),Z1996,Z1996⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7384 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z605,Z4478,Z605,Z605⟩,⟨Z1395,Z5353,Z1395,Z1395⟩,⟨Z2202,(R (R Z6919 u16 16) u80 80),Z2202,Z2202⟩,⟨Z3328,Z7535,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7729 u64 64),(R u65 Z67 65)⟩,⟨Z986,Z4779,Z986,Z986⟩,⟨(R u127 Z1611 127),Z5688,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7140,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z251,Z3895,(R (R Z7842 u58 58) u64 64),Z251⟩,⟨Z1110,(R Z4934 u124 124),Z1110,Z1110⟩,⟨Z1850,(R (R Z6250 u16 16) u80 80),Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7332 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4216,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1218,Z5212,Z1218,Z1218⟩,⟨(R Z2047 u111 111),Z6780,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3002 43),Z7402,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4528,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1464 u124 124),Z5377,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2228 107),(R Z6936 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3395,(R Z7593 u28 28),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7763 u28 28),(R u65 Z127 65)⟩,⟨Z1022,(R Z4805 u102 102),Z1022,Z1022⟩,⟨Z1653,(R Z5726 u102 102),Z1653,Z1653⟩,⟨(R u113 Z2510 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨Z1132,Z4960,Z1132,Z1132⟩,⟨Z1876,(R Z6533 u28 28),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2745 56) 62),(R (R Z7349 u16 16) u80 80),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u26 Z475 26),Z4270,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u56 Z2063 56),Z6813,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7432 u58 58),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4572,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1493,Z5448,Z1493,Z1493⟩,⟨(R u43 Z2248 43),(R Z6981 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3488,(R Z7642 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7673,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4664 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 Z1528 62),(R Z5483 u102 102),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2312 45),(R Z7030 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z180,Z3769,Z7791,Z180⟩,⟨(R Z1063 u23 23),(R Z4860 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1731,(R Z5771 u124 124),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4056,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),Z5015,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1944,(R (R Z6709 u58 58) u64 64),Z1944,Z1944⟩,⟨(R u56 Z2841 56),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4340 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1381 u28 28),(R Z5300 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6876 u58 58),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u127 (R Z3260 u111 111) 127),(R Z7484 u58 58),(R u127 (R Z3260 u111 111) 127),(R u127 (R Z3260 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R (R Z7695 u28 28) u58 58),(R u1 Z39 1)⟩,⟨Z936,Z4745,Z936,Z936⟩,⟨Z1599,Z5666,Z1599,Z1599⟩,⟨(R u45 Z2334 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,Z7823,(R u1 Z207 1)⟩,⟨Z1098,(R Z4891 u124 124),Z1098,Z1098⟩,⟨Z1784,(R (R Z5820 u102 102) u124 124),Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4110 u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1195 87),Z5193,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,(R (R Z6768 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u113 Z2921 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4484 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1408,Z5358,Z1408,Z1408⟩,⟨(R u43 Z2210 43),(R (R Z6923 u16 16) u80 80),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3351,Z7558,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7736 u28 28),(R u65 Z71 65)⟩,⟨Z993,Z4788,Z993,Z993⟩,⟨(R u87 Z1615 87),(R Z5699 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2478,Z7167,Z2478,Z2478⟩⟩,⟨⟨(R Z269 u14 14),Z3975,(R Z7847 u64 64),(R Z269 u14 14)⟩,⟨Z1114,Z4943,Z1114,Z1114⟩,⟨Z1858,(R (R Z6270 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2687 49),(R (R Z7336 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4228,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1222 u23 23),(R Z5219 u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2051,Z6785,Z2051,Z2051⟩,⟨(R u43 Z3019 43),Z7411,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4542 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1468,Z5384,Z1468,Z1468⟩,⟨(R u107 Z2233 107),Z6942,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3432,(R Z7603 u58 58),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7767 u28 28) u64 64),Z141⟩,⟨Z1026,Z4838,Z1026,Z1026⟩,⟨Z1660,Z5733,Z1660,Z1660⟩,⟨(R u113 Z2514 113),(R Z7236 u58 58),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z318,Z4007,Z318,Z318⟩,⟨Z1136,Z4992,Z1136,Z1136⟩,⟨Z1880,Z6569,Z1880,Z1880⟩,⟨(R u56 Z2750 56),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u78 Z492 78),Z4279,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1293,Z5270,Z1293,Z1293⟩,⟨Z2067,Z6822,Z2067,Z2067⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7448 u28 28),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨Z724,Z4594,Z724,Z724⟩,⟨Z1499,Z5455,Z1499,Z1499⟩,⟨(R u43 Z2252 43),(R Z6997 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3496,(R (R Z7650 u28 28) u58 58),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7677 u64 64),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4684 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5494,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2317 109),(R (R Z7036 u58 58) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z185,Z3827,(R (R Z7796 u58 58) u64 64),Z185⟩,⟨(R Z1068 u23 23),(R Z4865 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1754,(R Z5789 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R (R Z7305 u16 16) u58 58) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z4074,Z354,Z354⟩,⟨(R u87 Z1183 87),Z5022,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,Z6723,Z1956,Z1956⟩,⟨(R u56 Z2847 56),(R (R Z7374 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4350,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5317,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2155,(R (R Z6883 u58 58) u64 64),Z2155,Z2155⟩,⟨(R u127 Z3300 127),Z7496,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7703 u58 58),(R u1 Z43 1)⟩,⟨Z960,Z4769,Z960,Z960⟩,⟨(R u87 Z1603 87),Z5673,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7075,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7832 u58 58) u64 64),(R u65 Z227 65)⟩,⟨Z1102,Z4925,Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R Z5840 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u56 Z2645 56),(R (R Z7323 u16 16) u80 80),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z385,Z4194,Z385,Z385⟩,⟨(R u87 Z1199 87),Z5199,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2026,(R (R Z6772 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u113 Z2937 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4496,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1444,(R Z5365 u102 102),Z1444,Z1444⟩,⟨(R u43 Z2216 43),(R (R Z6927 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3372,Z7569,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7744 u28 28),(R u1 Z91 1)⟩,⟨Z1001,Z4792,Z1001,Z1001⟩,⟨Z1625,Z5711,Z1625,Z1625⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7173 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u78 Z275 78),Z3983,(R (R Z7852 u58 58) u64 64),(R u78 Z275 78)⟩,⟨Z1123,Z4947,Z1123,Z1123⟩,⟨Z1864,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1864,Z1864⟩,⟨(R u113 Z2712 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4235,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1232 87),(R Z5250 u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u56 Z2055 56),(R Z6792 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7419,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u78 Z703 78),Z4555,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1477,Z5397,Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z6959,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3437,(R Z7622 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3735,Z7776,Z160⟩,⟨Z1030,Z4842,Z1030,Z1030⟩,⟨Z1669,(R Z5744 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2518 113),(R Z7263 u58 58),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z330,Z4012,Z330,Z330⟩,⟨Z1140,Z4997,Z1140,Z1140⟩,⟨Z1884,Z6614,Z1884,Z1884⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4292,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1304 u90 90),(R Z5277 u102 102),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R Z6839 u28 28),Z2082,Z2082⟩,⟨(R (R u62 (R Z3180 u58 58) 62) u64 64),Z7453,(R (R u62 (R Z3180 u58 58) 62) u64 64),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4604,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(R Z5461 u124 124),Z1513,Z1513⟩,⟨(R u107 Z2273 107),Z7004,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3505,Z7655,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3593,(R Z7681 u64 64),(R u65 Z29 65)⟩,⟨Z906,Z4735,Z906,Z906⟩,⟨(R u78 Z1559 78),Z5654,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3831,Z7809,Z189⟩,⟨Z1076,Z4871,Z1076,Z1076⟩,⟨Z1772,Z5796,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z360,Z4082,Z360,Z360⟩,⟨(R u87 Z1187 87),(R Z5030 u102 102),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1965,Z6733,Z1965,Z1965⟩,⟨(R u56 Z2856 56),(R (R Z7379 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4470,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1390,Z5321,Z1390,Z1390⟩,⟨Z2196,Z6893,Z2196,Z2196⟩,⟨Z3321,(R Z7522 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R Z7711 u64 64),(R u65 Z63 65)⟩,⟨Z970,Z4775,Z970,Z970⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z5680 u102 102),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7126 u58 58),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3877,Z7837,(R u65 Z237 65)⟩,⟨Z1106,(R Z4929 u102 102),Z1106,Z1106⟩,⟨Z1838,(R (R Z6234 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2670,(R (R Z7328 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z392,Z4208,Z392,Z392⟩,⟨(R u56 Z1214 56),Z5203,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2038,(R (R Z6776 u16 16) u80 80),Z2038,Z2038⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7396 u16 16) u64 64) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4518,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1460 u90 90),Z5373,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2223 43),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3380,Z7579,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R (R Z7758 u28 28) u64 64),(R u65 Z117 65)⟩,⟨Z1016,Z4801,Z1016,Z1016⟩,⟨(R (R Z1649 u16 16) u64 64),Z5718,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3987,Z285,Z285⟩,⟨Z1127,Z4956,Z1127,Z1127⟩,⟨Z1870,Z6477,Z1870,Z1870⟩,⟨(R u113 Z2719 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z455,Z4254,Z455,Z455⟩,⟨Z1239,Z5258,Z1239,Z1239⟩,⟨(R u56 Z2059 56),Z6798,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7425,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z716 78),Z4564,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1488,Z5443,Z1488,Z1488⟩,⟨(R u43 Z2244 43),(R Z6970 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3463,(R (R Z7632 u58 58) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z172,Z3759,Z7783,Z172⟩,⟨Z1034,Z4849,Z1034,Z1034⟩,⟨(R Z1677 u80 80),Z5756,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4020 u102 102),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1144,(R Z5004 u102 102),Z1144,Z1144⟩,⟨Z1888,(R Z6667 u58 58),Z1888,Z1888⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4325,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1313 26),(R Z5282 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2098 u102 102) u120 120),Z6851,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z7459 u58 58),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4626 u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1517,Z5467,Z1517,Z1517⟩,⟨(R u45 Z2298 45),Z7011,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3521,(R Z7659 u64 64),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7668,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4640 u102 102) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 Z1523 62),Z5476,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2309 45),(R Z7021 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z177,Z3764,Z7788,Z177⟩,⟨Z1040,Z4854,Z1040,Z1040⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5765 u102 102) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4038 u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1176 87),Z5012,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1899 45),(R Z6682 u58 58),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u127 Z2830 127),(R (R Z7366 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4332,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u58 58),Z5293,(R (R (R u26 Z1333 26) u28 28) u58 58),(R (R (R u26 Z1333 26) u28 28) u58 58)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6873 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u127 Z3246 127),Z7476,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7687 u58 58) u64 64),(R u1 Z36 1)⟩,⟨Z932,Z4742,Z932,Z932⟩,⟨Z1578,Z5663,Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R (R Z7060 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R Z7816 u64 64),(R u1 Z195 1)⟩,⟨Z1095,(R (R Z4880 u102 102) u124 124),Z1095,Z1095⟩,⟨(R Z1780 u102 102),(R Z5808 u124 124),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,⟨(R u87 Z1192 87),Z5042,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,(R (R Z6765 u16 16) u80 80),Z2006,Z2006⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7385 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z607,Z4479,Z607,Z607⟩,⟨Z1397,Z5354,Z1397,Z1397⟩,⟨Z2203,(R (R Z6920 u16 16) u80 80),Z2203,Z2203⟩,⟨Z3335,Z7541,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R (R Z7732 u58 58) u64 64),(R u65 Z68 65)⟩,⟨Z989,(R Z4781 u124 124),Z989,Z989⟩,⟨(R u87 Z1612 87),(R Z5690 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7146,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z260,(R Z3962 u124 124),Z7843,Z260⟩,⟨Z1111,Z4937,Z1111,Z1111⟩,⟨Z1852,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1852,Z1852⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z402,Z4218,Z402,Z402⟩,⟨(R u56 Z1219 56),Z5213,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2048 u111 111),Z6781,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3007 43),Z7403,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4532,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5379 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),Z6937,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3397,(R (R Z7596 u28 28) u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R (R Z7764 u28 28) u58 58),(R u65 Z128 65)⟩,⟨Z1023,Z4807,Z1023,Z1023⟩,⟨Z1655,(R Z5727 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2511 113),(R (R Z7185 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z4003,Z305,Z305⟩,⟨Z1133,Z4961,Z1133,Z1133⟩,⟨Z1877,(R Z6546 u28 28),Z1877,Z1877⟩,⟨(R u56 Z2746 56),(R (R Z7350 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u26 Z479 26),Z4274,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1255 26),(R Z5265 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2064,(R Z6817 u64 64),Z2064,Z2064⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7433 u64 64),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z4578 u124 124),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1494,Z5449,Z1494,Z1494⟩,⟨(R u43 Z2249 43),Z6983,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3489,(R Z7643 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7674,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4674,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1530 26),(R (R Z5485 u102 102) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2314 109),Z7031,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z181,Z3773,(R Z7792 u58 58),Z181⟩,⟨(R Z1064 u23 23),Z4861,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4060,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),Z5016,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1949,(R (R Z6710 u58 58) u64 64),Z1949,Z1949⟩,⟨(R u56 Z2843 56),(R (R Z7371 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4344,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1382 u28 28),(R Z5304 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R Z3261 u111 111) 127),(R Z7485 u64 64),(R u127 (R Z3261 u111 111) 127),(R u127 (R Z3261 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7696 u28 28) u64 64),(R u1 Z40 1)⟩,⟨(R Z957 u23 23),Z4746,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1600 87),Z5667,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7066 u16 16) u58 58) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3864,(R Z7826 u64 64),(R u65 Z221 65)⟩,⟨Z1099,(R Z4895 u124 124),Z1099,Z1099⟩,⟨(R u43 Z1789 43),(R Z5823 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4111 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1196 87),Z5196,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2021,Z2021⟩,⟨(R u113 Z2924 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4488,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1409,(R Z5360 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R (R Z6924 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3352,(R Z7562 u58 58),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3675,(R Z7737 u28 28),Z87⟩,⟨Z995,Z4789,Z995,Z995⟩,⟨(R u127 (R u87 Z1616 87) 127),Z5708,(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,⟨(R Z2482 u111 111),(R Z7168 u58 58),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R Z271 u14 14),Z3976,(R (R Z7848 u58 58) u64 64),(R Z271 u14 14)⟩,⟨Z1115,(R Z4944 u102 102),Z1115,Z1115⟩,⟨Z1861,(R (R Z6274 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u49 Z2688 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z406,Z4232,Z406,Z406⟩,⟨(R u87 Z1228 87),Z5247,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u56 Z2052 56),Z6786,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7413 u28 28),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4544 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1469,Z5385,Z1469,Z1469⟩,⟨(R u107 Z2234 107),Z6943,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3433,(R Z7604 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R (R (R Z7768 u28 28) u58 58) u64 64),Z152⟩,⟨Z1027,Z4839,Z1027,Z1027⟩,⟨Z1662,(R Z5735 u124 124),Z1662,Z1662⟩,⟨(R u113 Z2515 113),(R Z7237 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4008,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1137,Z4993,Z1137,Z1137⟩,⟨Z1881,(R Z6594 u58 58),Z1881,Z1881⟩,⟨(R u62 Z2752 62),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u78 Z496 78),Z4280,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1299,Z5271,Z1299,Z1299⟩,⟨(R u56 Z2068 56),Z6823,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u109 Z3150 109),(R Z7449 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z741,Z4596,Z741,Z741⟩,⟨Z1500,(R Z5456 u102 102),Z1500,Z1500⟩,⟨(R u107 Z2269 107),(R (R Z6999 u28 28) u58 58),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3498,Z7652,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7678,(R u65 Z26 65)⟩,⟨Z883,(R Z4698 u124 124),Z883,Z883⟩,⟨Z1547,(R Z5496 u124 124),Z1547,Z1547⟩,⟨(R u109 Z2322 109),(R (R Z7037 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z186,Z3828,Z7803,Z186⟩,⟨(R u87 Z1070 87),(R Z4868 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1755,(R Z5790 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z4076,Z356,Z356⟩,⟨(R u87 Z1184 87),Z5023,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1959,Z6724,Z1959,Z1959⟩,⟨(R u56 Z2850 56),(R (R (R Z7375 u16 16) u58 58) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4352,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1387,Z5318,Z1387,Z1387⟩,⟨(R Z2176 u58 58),(R (R Z6885 u16 16) u80 80),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7507,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7704 u64 64),(R u1 Z44 1)⟩,⟨(R u87 Z967 87),Z4772,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1604,Z5674,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7079,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3874,Z7833,(R u65 Z231 65)⟩,⟨Z1103,Z4926,Z1103,Z1103⟩,⟨(R u107 Z1828 107),(R Z5844 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2646 56),(R (R Z7324 u16 16) u80 80),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z386,Z4195,Z386,Z386⟩,⟨(R u87 Z1200 87),(R Z5200 u102 102),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2028,(R (R Z6773 u16 16) u80 80),Z2028,Z2028⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7393 u16 16) u58 58) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z618,(R Z4504 u124 124),Z618,Z618⟩,⟨Z1445,Z5367,Z1445,Z1445⟩,⟨(R u43 Z2217 43),(R (R Z6928 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3373,Z7574,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R Z7750 u28 28),(R u1 Z100 1)⟩,⟨Z1002,Z4793,Z1002,Z1002⟩,⟨Z1627,Z5712,Z1627,Z1627⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7174 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨Z1124,(R Z4949 u124 124),Z1124,Z1124⟩,⟨Z1866,Z6457,Z1866,Z1866⟩,⟨(R u113 Z2713 113),(R (R (R Z7341 u16 16) u58 58) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1233 87),Z5252,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2056,Z6793,Z2056,Z2056⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7421 u58 58),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z705 78),Z4556,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1478,Z5403,Z1478,Z1478⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6961 u28 28),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3439,(R Z7626 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3739,Z7777,Z161⟩,⟨Z1031,Z4843,Z1031,Z1031⟩,⟨(R Z1672 u80 80),(R Z5753 u102 102),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2519 113),(R Z7264 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z331,Z4015,Z331,Z331⟩,⟨Z1141,(R Z4999 u124 124),Z1141,Z1141⟩,⟨Z1885,Z6618,Z1885,Z1885⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R (R Z7358 u16 16) u28 28) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4296,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1305 u90 90),Z5278,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2084,(R Z6843 u28 28),Z2084,Z2084⟩,⟨(R (R u62 (R Z3181 u58 58) 62) u64 64),Z7455,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4610 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,Z5464,Z1514,Z1514⟩,⟨(R u107 Z2275 107),Z7005,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3506,Z7656,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z7682,(R u65 Z30 65)⟩,⟨Z921,Z4736,Z921,Z921⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5655 u102 102),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2326 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z190,Z3833,(R Z7811 u64 64),Z190⟩,⟨Z1077,(R Z4873 u124 124),Z1077,Z1077⟩,⟨Z1773,Z5797,Z1773,Z1773⟩,⟨(R u49 Z2579 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z363,Z4084,Z363,Z363⟩,⟨(R u87 Z1188 87),(R Z5031 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,⟨(R u56 Z2859 56),(R (R (R Z7381 u16 16) u58 58) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4472,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1391,Z5322,Z1391,Z1391⟩,⟨Z2197,(R Z6915 u58 58),Z2197,Z2197⟩,⟨Z3322,Z7532,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3652,Z7718,(R u65 Z64 65)⟩,⟨(R u87 Z979 87),(R Z4776 u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u127 Z1608 127),(R Z5681 u102 102),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2435,(R (R Z7135 u28 28) u58 58),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3878,(R Z7838 u58 58),(R u65 Z239 65)⟩,⟨Z1107,Z4930,Z1107,Z1107⟩,⟨Z1841,(R (R Z6238 u16 16) u80 80),Z1841,Z1841⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7329 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z395,Z4210,Z395,Z395⟩,⟨Z1215,(R Z5205 u124 124),Z1215,Z1215⟩,⟨(R Z2043 u111 111),(R (R (R Z6777 u16 16) u58 58) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R (R Z7397 u16 16) u58 58) u64 64) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u45 Z638 45),Z4520,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5374 u102 102),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),Z6932,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z7759 u28 28),(R u65 Z118 65)⟩,⟨Z1017,Z4802,Z1017,Z1017⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5719,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3988,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1128,Z4957,Z1128,Z1128⟩,⟨Z1873,Z6478,Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z459,Z4256,Z459,Z459⟩,⟨Z1241,Z5259,Z1241,Z1241⟩,⟨Z2060,Z6801,Z2060,Z2060⟩,⟨(R (R (R Z3078 u28 28) u58 58) u64 64),Z7427,(R (R (R Z3078 u28 28) u58 58) u64 64),(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z717 78),Z4566,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1489,Z5444,Z1489,Z1489⟩,⟨(R u43 Z2245 43),Z6973,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3464,Z7634,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z173,Z3760,Z7784,Z173⟩,⟨Z1035,Z4850,Z1035,Z1035⟩,⟨Z1678,(R Z5758 u124 124),Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z4023,Z335,Z335⟩,⟨Z1145,Z5005,Z1145,Z1145⟩,⟨Z1889,(R Z6670 u64 64),Z1889,Z1889⟩,⟨Z2787,(R (R Z7362 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),Z4326,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1315 26),(R Z5285 u102 102),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R (R Z2099 u102 102) u120 120),Z6857,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨(R u127 Z3239 127),(R Z7460 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4628 u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1518,Z5468,Z1518,Z1518⟩,⟨(R u45 Z2299 45),Z7012,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3524,Z7662,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36094 ok36094)
