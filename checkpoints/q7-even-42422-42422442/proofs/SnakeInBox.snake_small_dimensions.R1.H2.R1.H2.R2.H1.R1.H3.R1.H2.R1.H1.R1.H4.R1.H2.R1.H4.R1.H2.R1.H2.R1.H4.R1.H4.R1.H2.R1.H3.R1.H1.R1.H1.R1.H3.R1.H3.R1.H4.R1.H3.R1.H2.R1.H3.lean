import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s13338 : Store4 := (node (node (node (node (node (lf 155655) (lf 1679437) (lf 2089211) (lf 138551351410812)) (node (lf 113259362508934) (lf 9076798002143725928598) (lf 3408207) (lf 1071986468652433516)) (node (lf 160535408844834) (lf 15101304993) (lf 107215269855256) (lf 160535408844834)) (node (lf 16711622809) (lf 8523735119) (lf 136352327925880) (lf 16711622809))) (node (node (lf 4630814725) (lf 16040714383) (lf 14093884496544902398014) (lf 1117005970171428942)) (node (lf 10268876933) (lf 15101272217) (lf 3375457) (lf 103363622961166)) (node (lf 1044936279962468516) (lf 7315693605) (lf 13087801374) (lf 1044936279962468516)) (node (lf 16980091053) (lf 8255365235) (lf 7822338305145354944536) (lf 16980091053))) (node (node (lf 13356032135) (lf 1728707) (lf 3408153) (lf 1004379691844468744)) (node (lf 101715631349897) (lf 2056403) (lf 3506545) (lf 1071984265401319528)) (node (lf 319503) (lf 16577781927) (lf 112163071557667) (lf 319503)) (node (lf 46734412161093) (lf 16443547861) (lf 12886310942) (lf 46734412161093))) (node (node (lf 13624500363) (lf 974931) (lf 3211577) (lf 1062972117538930708)) (node (lf 10551960982613777399822) (lf 14832804045) (lf 3441023) (lf 130855037943876)) (node (lf 1515577) (lf 15772246187) (lf 1117015865977405536) (lf 1515577)) (node (lf 1646665) (lf 13872496543862660726840) (lf 109964049055816) (lf 1646665)))) (node (node (node (lf 1138823) (lf 12249124504285601153036) (lf 68727329366077) (lf 954873085050912840)) (node (lf 9731956877) (lf 5973385241) (lf 3539279) (lf 15973736558)) (node (lf 15369347237) (lf 1892581) (lf 1144021517937393688) (lf 15369347237)) (node (lf 137451705696426) (lf 8523735119) (lf 105563317059608) (lf 137451705696426))) (node (node (lf 13221568645) (lf 15101190345) (lf 1148555360443678942) (lf 1117009268706312276)) (node (lf 1237015) (lf 761931) (lf 3490145) (lf 130851414065166)) (node (lf 15772000427) (lf 15906709733) (lf 123158389325854) (lf 15772000427)) (node (lf 17114341567) (lf 68727597867093) (lf 12886310940) (lf 17114341567))) (node (node (lf 84122371432583) (lf 102762974726248130400632900) (lf 3359007) (lf 1004396184519131144)) (node (lf 7969822186296669536392) (lf 6510321741) (lf 3408249) (lf 1099009161700474990)) (node (lf 7449600015) (lf 8121032777) (lf 116561320345684) (lf 7449600015)) (node (lf 125908377215173) (lf 13798732086666477846630) (lf 116561118134302) (lf 125908377215173))) (node (node (lf 112709673787531) (lf 103367511432038938879508502) (lf 3277117) (lf 1826976)) (node (lf 123708011454617) (lf 778319) (lf 107212585435160) (lf 130857722298476)) (node (lf 1515673) (lf 139104127639757) (lf 1144052856904466556) (lf 1515673)) (node (lf 12101532535098123534344) (lf 1121531563521802424) (lf 123158188589152) (lf 12101532535098123534344)))) (node (node (node (lf 1597587) (lf 15906480269) (lf 14020088509751603462204) (lf 1144024269400817736)) (node (lf 10805715081) (lf 8120901705) (lf 3473749) (lf 129751499767816)) (node (lf 15503515783) (lf 1925351) (lf 112163272884252) (lf 15503515783)) (node (lf 21206900764) (lf 139654017663182) (lf 900825488791502872) (lf 21206900764))) (node (node (lf 13221666949) (lf 13758963857) (lf 3162371) (lf 1135030264285593696)) (node (lf 10268893331) (lf 614427) (lf 3228003) (lf 130851816718356)) (node (lf 130303739125901) (lf 15906676933) (lf 12886278307) (lf 130303739125901)) (node (lf 106115624304824) (lf 16980549875) (lf 116561118134300) (lf 106115624304824))) (node (node (lf 110511187435657) (lf 134704470204565) (lf 3490079) (lf 1004393985764278284)) (node (lf 1269907) (lf 8389369941) (lf 3187075) (lf 103365502009386)) (node (lf 16443023509) (lf 1117020816129425608) (lf 139651064529022) (lf 16443023509)) (node (lf 8412670170696942895236) (lf 2040055) (lf 139650862661662) (lf 8412670170696942895236))) (node (node (lf 1171471) (lf 2023641) (lf 3342661) (lf 1071979318270083114)) (node (lf 1008911880453030032) (lf 1827023) (lf 12886237328) (lf 1008911880453030032)) (node (lf 16711688377) (lf 139104127393965) (lf 11544101008) (lf 16711688377)) (node (lf 13490495625) (lf 2056315) (lf 954875282463555660) (lf 13490495625)))) (node (node (node (lf 2483101701) (lf 12322920488879339945998) (lf 1139548160517701820) (lf 1135019269169315916)) (node (lf 1220629) (lf 14564368585) (lf 3539287) (lf 81373390077966)) (node (lf 128105521160359) (lf 1990851) (lf 136352529055772) (lf 128105521160359)) (node (lf 1548461) (lf 909421) (lf 1008911879848591384) (lf 1548461))) (node (node (lf 9597689991) (lf 123159128375440) (lf 3178761) (lf 1144052856703139964)) (node (lf 1253401) (lf 2056413) (lf 3375473) (lf 1062957274937262148)) (node (lf 1062952877763625100) (lf 1892455) (lf 109964048269347) (lf 1062952877763625100)) (node (lf 1614019) (lf 16712114389) (lf 139650862661660) (lf 1614019))) (node (node (lf 7379454313395251101828) (lf 9002984002601856041108) (lf 3227941) (lf 1004396184921784334)) (node (lf 10478164980977407000588) (lf 8389369885) (lf 3506557) (lf 129754989428796)) (node (lf 134152767963284) (lf 1117020815994978472) (lf 1144026468625399884) (lf 134152767963284)) (node (lf 6912811079) (lf 2039929) (lf 123156846411872) (lf 6912811079))) (node (node (lf 5301854223) (lf 2023647) (lf 3457353) (lf 1062972120760156228)) (node (lf 1351843) (lf 1585320401457348696) (lf 138551552508028) (lf 1351843)) (node (lf 12953526441) (lf 1135037413527748780) (lf 112163072114764) (lf 12953526441)) (node (lf 1663051) (lf 17114833147) (lf 113262583971918) (lf 1663051))))) (node (node (node (node (lf 77978150488493595035746308) (lf 59928551710789) (lf 2056435) (lf 139650863038590)) (node (lf 113259295359110) (lf 6510288981) (lf 3440975) (lf 1099008066416705644)) (node (lf 1315106069256880132) (lf 15101272225) (lf 900827138058944536) (lf 1315106069256880132)) (node (lf 136902151184537) (lf 1040495) (lf 138551351181436) (lf 136902151184537))) (node (node (lf 9463472261) (lf 8781650092016033906830) (lf 14093884496544365527102) (lf 1135020368680943694)) (node (lf 14295441557) (lf 16711885001) (lf 3408225) (lf 107761669537806)) (node (lf 1044928033423917192) (lf 7852564549) (lf 109964249595934) (lf 1044928033423917192)) (node (lf 1564735) (lf 1126035163149394130) (lf 12885147676) (lf 1564735))) (node (node (lf 1122313) (lf 1990867) (lf 3424537) (lf 1004380791356112904)) (node (lf 6789122479188201341064) (lf 2056347) (lf 3252619) (lf 15570567272)) (node (lf 909351) (lf 15503777959) (lf 112163071557699) (lf 909351)) (node (lf 46734143692805) (lf 9298276040563618513108) (lf 109964048269342) (lf 46734143692805))) (node (node (lf 1155085) (lf 974919) (lf 3277113) (lf 122606687879206)) (node (lf 10551960982613777367054) (lf 16980353237) (lf 3473791) (lf 129757942218856)) (node (lf 20938432536) (lf 1941613) (lf 1135030264486920288) (lf 20938432536)) (node (lf 40136939708425) (lf 13872496542763149099064) (lf 112163072311372) (lf 40136939708425)))) (node (node (node (lf 1204359) (lf 14832738501) (lf 14020088513050675347548) (lf 1008916280579457096)) (node (lf 10805715087) (lf 6510288969) (lf 3375445) (lf 78074452492296)) (node (lf 1324114368157466630) (lf 1925349) (lf 13086474268) (lf 1324114368157466630)) (node (lf 137451705696410) (lf 1144045712696983758) (lf 94569275523096) (lf 137451705696410))) (node (node (lf 11074117765) (lf 13893181585) (lf 1148555360443547838) (lf 1135023667215827028)) (node (lf 2080579607) (lf 1007709) (lf 3514795) (lf 1071944682177413140)) (node (lf 1053936882281627786) (lf 15638241477) (lf 136352529055774) (lf 1053936882281627786)) (node (lf 17114341567) (lf 66528306045013) (lf 109964048269340) (lf 17114341567))) (node (node (lf 84122371432581) (lf 102762089264516544363790356) (lf 3408159) (lf 1062972116733624328)) (node (lf 7969822190145161576584) (lf 8389402717) (lf 3424633) (lf 15973220462)) (node (lf 168228701880338) (lf 136904835915977) (lf 123158390112352) (lf 168228701880338)) (node (lf 8412670172896167502018) (lf 16712130803) (lf 123158187999262) (lf 8412670172896167502018))) (node (node (lf 95117487743109) (lf 1777875) (lf 3350935) (lf 14966620196)) (node (lf 123708011454609) (lf 1040479) (lf 13087408156) (lf 123708011454609)) (node (lf 2039993) (lf 139104127639725) (lf 105563317993496) (lf 2039993)) (node (lf 12101532535098123517960) (lf 9187586568371679461560) (lf 136352328122488) (lf 12101532535098123517960)))) (node (node (node (lf 7158066364012550996100) (lf 8707854107422429315212) (lf 1139548161054703836) (lf 927853686309896268)) (node (lf 720655664502898824) (lf 5973286937) (lf 3490133) (lf 130851011411976)) (node (lf 1035920284480454790) (lf 1892547) (lf 116559171977244) (lf 1035920284480454790)) (node (lf 21207416893) (lf 139654017630414) (lf 918839887301017624) (lf 21207416893))) (node (node (lf 13221798021) (lf 15101173905) (lf 3252619) (lf 1144037463540351072)) (node (lf 1253527) (lf 1007643) (lf 3260771) (lf 11007164452)) (node (lf 103915460010125) (lf 16443547845) (lf 136352529449080) (lf 103915460010125)) (node (lf 869299194305118368) (lf 139104933028053) (lf 123158187999260) (lf 869299194305118368))) (node (node (lf 110512261177481) (lf 9003002018649834406084) (lf 3522847) (lf 1071979316256817164)) (node (lf 1269899) (lf 6241820701) (lf 3219847) (lf 104466221613116)) (node (lf 103366442385556) (lf 1117020816129425576) (lf 1117002671837872200) (lf 103366442385556)) (node (lf 8412670172895966150788) (lf 2023667) (lf 954875276826345502) (lf 8412670172895966150788))) (node (node (lf 2080497675) (lf 1777815) (lf 3375433) (lf 14161510460)) (node (lf 303139) (lf 2089183) (lf 12886081603) (lf 303139)) (node (lf 12416524441) (lf 1135037413930598604) (lf 12886278288) (lf 12416524441)) (node (lf 128106595131529) (lf 8523849851) (lf 1144027566325088334) (lf 128106595131529)))) (node (node (node (lf 2483134469) (lf 12322920488879339913230) (lf 9335178535360133824700) (lf 1144026468424073292)) (node (lf 46731190509587) (lf 16711885013) (lf 3359067) (lf 1062937482520002574)) (node (lf 128105521160357) (lf 8929278100447367282850) (lf 138551552344092) (lf 128105521160357)) (node (lf 2072765) (lf 909417) (lf 1116998270905679896) (lf 2072765))) (node (node (lf 11208302727) (lf 123158994157712) (lf 3211529) (lf 8265096220299510841420)) (node (lf 10330573011789929414664) (lf 1810587) (lf 3441009) (lf 1071964474192019524)) (node (lf 352295) (lf 16040927463) (lf 109964049014856) (lf 352295)) (node (lf 1630403) (lf 139104664461525) (lf 954875276826345500) (lf 1630403))) (node (node (lf 9597722763) (lf 729159) (lf 3260709) (lf 122605076365326)) (node (lf 10478164998020038606868) (lf 15101305045) (lf 3359103) (lf 130854501072956)) (node (lf 134153036398740) (lf 16040960235) (lf 1008922877850550356) (lf 134153036398740)) (node (lf 4899528711) (lf 66528440393785) (lf 136350985945208) (lf 4899528711))) (node (node (lf 79174434898054) (lf 1826967) (lf 3391821) (lf 1062977070374420584)) (node (lf 1368227) (lf 1585320401457348696) (lf 139651064135806) (lf 1368227)) (node (lf 16711688377) (lf 1957999) (lf 113262583742542) (lf 16711688377)) (node (lf 5302231115) (lf 16980599027) (lf 116561118855252) (lf 5302231115))))) (node (node (node (node (lf 1106053) (lf 59928551661581) (lf 2056427) (lf 918844288031883336)) (node (lf 79724190736521) (lf 5973385289) (lf 3457359) (lf 15838576723)) (node (lf 11611218085) (lf 1013431976714764448) (lf 1008913529116033048) (lf 11611218085)) (node (lf 136901614182553) (lf 909391) (lf 139650862809214) (lf 136901614182553))) (node (node (lf 10000343173) (lf 15101190349) (lf 14093884494345342271550) (lf 1144027567935701070)) (node (lf 14295408773) (lf 14564270233) (lf 3440993) (lf 127552879132686)) (node (lf 1044936279962452104) (lf 7852564517) (lf 112163272884254) (lf 1044936279962452104)) (node (lf 8523341855) (lf 2007157) (lf 11544100892) (lf 8523341855))) (node (node (lf 1188963496369373188) (lf 1728659) (lf 3391773) (lf 122606285029384)) (node (lf 7969714099905612644488) (lf 9224371956932425629850) (lf 3277175) (lf 1071986464424575084)) (node (lf 516111) (lf 1908841) (lf 112163273834572) (lf 516111)) (node (lf 97926681079912863791333380) (lf 2023543) (lf 112163071557662) (lf 97926681079912863791333380))) (node (node (lf 42333143932939) (lf 581655) (lf 3195197) (lf 122606956314666)) (node (lf 106113677861009) (lf 16980353229) (lf 3506559) (lf 130857453863016)) (node (lf 1581241) (lf 7315742797) (lf 1144037463741677664) (lf 1581241)) (node (lf 57729259970569) (lf 1121531563521933528) (lf 113262583939150) (lf 57729259970569)))) (node (node (node (lf 1597575) (lf 15906480325) (lf 14020088513050675216444) (lf 1117002671636545608)) (node (lf 9731940489) (lf 8120967257) (lf 3391829) (lf 1071944681372106760)) (node (lf 11342766215) (lf 1990885) (lf 13087801372) (lf 11342766215)) (node (lf 137451571331226) (lf 139654017663206) (lf 105564391800856) (lf 137451571331226))) (node (node (lf 13221601413) (lf 15101190289) (lf 1148555359906676926) (lf 1144030866470584404)) (node (lf 2080563219) (lf 1007699) (lf 3539297) (lf 127553281785876)) (node (lf 95119232770189) (lf 15638241445) (lf 138551552344094) (lf 95119232770189)) (node (lf 2089151) (lf 16712114419) (lf 112163071557660) (lf 2089151))) (node (node (lf 92919001325701) (lf 102762974726248130400632852) (lf 3440927) (lf 1071979315988381704)) (node (lf 7969822190145161560200) (lf 6510321693) (lf 3449251) (lf 16375873652)) (node (lf 16443187365) (lf 136904835899561) (lf 136352529645688) (lf 16443187365)) (node (lf 7822338331541218279556) (lf 17114800375) (lf 136352327729182) (lf 7822338331541218279556))) (node (node (lf 112711552868493) (lf 1827033) (lf 3547567) (lf 1004396186532397094)) (node (lf 123158188531864) (lf 778271) (lf 13087408158) (lf 123158188531864)) (node (lf 12953526441) (lf 139104127590605) (lf 12886081564) (lf 12953526441)) (node (lf 13490512069) (lf 1121531562716496056) (lf 138551351378044) (lf 13490512069)))) (node (node (node (lf 872488965) (lf 12322920488879339946054) (lf 1139548161054703804) (lf 954875284074168396)) (node (lf 10403094675) (lf 8120901657) (lf 3359063) (lf 10738565132)) (node (lf 92919941079177) (lf 1990891) (lf 116561319460892) (lf 92919941079177)) (node (lf 1581245) (lf 1144045712696983758) (lf 927847086555775000) (lf 1581245))) (node (node (lf 1006706695) (lf 15101141137) (lf 3293443) (lf 1135043458425127032)) (node (lf 1237139) (lf 104576584825608356753915930) (lf 3309923) (lf 12349341752)) (node (lf 846771849111306380) (lf 16443547813) (lf 12886310947) (lf 846771849111306380)) (node (lf 106115490054304) (lf 16980582645) (lf 136352327729180) (lf 106115490054304))) (node (node (lf 110512261243017) (lf 8117540287063797563540) (lf 3178789) (lf 14966423564)) (node (lf 33537051025421) (lf 8389369933) (lf 3391869) (lf 107764756545596)) (node (lf 134153036562596) (lf 1049465172316979368) (lf 1144024269602144328) (lf 134153036562596)) (node (lf 1630279) (lf 2089207) (lf 12886311080) (lf 1630279))) (node (node (lf 43432789794827) (lf 1728663) (lf 3408201) (lf 14966816828)) (node (lf 319523) (lf 1843297) (lf 13087801488) (lf 319523)) (node (lf 16711622825) (lf 1067481769849749676) (lf 12886311056) (lf 16711622825)) (node (lf 15638012041) (lf 8523833459) (lf 109964049088584) (lf 15638012041)))) (node (node (node (lf 4630618117) (lf 100949364644899552838074382) (lf 1139544861982818492) (lf 954876383585796174)) (node (lf 46731190542357) (lf 14564368537) (lf 3391835) (lf 1071944681774759950)) (node (lf 128104447385737) (lf 7047258149) (lf 139651063988252) (lf 128104447385737)) (node (lf 16980091053) (lf 893033) (lf 1135012669415194648) (lf 16980091053))) (node (node (lf 11208351879) (lf 696403) (lf 3326217) (lf 9150539935839179931724)) (node (lf 10330573028832560988180) (lf 2056415) (lf 3457393) (lf 13154648132)) (node (lf 352271) (lf 15638257831) (lf 109964048269379) (lf 352271)) (node (lf 1663171) (lf 16980549861) (lf 11544100894) (lf 1663171))) (node (node (lf 11476770955) (lf 974937) (lf 3162407) (lf 1071979316391034894)) (node (lf 10551960965571011592206) (lf 15101305037) (lf 3383707) (lf 127556503011396)) (node (lf 135252682408086) (lf 15906726059) (lf 1117009268907638868) (lf 135252682408086)) (node (lf 13893181639) (lf 13872496543863466164312) (lf 138550009200764) (lf 13893181639))) (node (node (lf 927820697673220230) (lf 1630359) (lf 3457357) (lf 1071984268823871592)) (node (lf 1400995) (lf 193520556818524) (lf 107212584484888) (lf 1400995)) (node (lf 12416524441) (lf 7449960527) (lf 116561118625876) (lf 12416524441)) (node (lf 5167996939) (lf 16980599019) (lf 123158188621920) (lf 5167996939))))) (node (node (node (node (lf 1597573) (lf 12249124504285601153092) (lf 2072701) (lf 927851487286640712)) (node (lf 88520417992845) (lf 8120901717) (lf 3490127) (lf 15839518828)) (node (lf 11611185285) (lf 106994141370981130044981282) (lf 1116999920173121560) (lf 11611185285)) (node (lf 104466222497946) (lf 8523735143) (lf 105563317043224) (lf 104466222497946))) (node (node (lf 11074084997) (lf 13893214353) (lf 115457101795695841518534718) (lf 1008922877649223764)) (node (lf 954846693886673028) (lf 16711884953) (lf 3473761) (lf 129751902421006)) (node (lf 11611234443) (lf 6778560549) (lf 116561319460894) (lf 11611234443)) (node (lf 1581247) (lf 66528306159701) (lf 12886278172) (lf 1581247))) (node (node (lf 1188989884648439812) (lf 1744981) (lf 3440925) (lf 1004393985495842824)) (node (lf 7969822190145161576596) (lf 6510321749) (lf 3375481) (lf 15839002732)) (node (lf 909327) (lf 7047258185) (lf 113262785462350) (lf 909327)) (node (lf 117111747322053) (lf 8523817079) (lf 113262583201822) (lf 117111747322053))) (node (node (lf 1207006482449645572) (lf 974871) (lf 3244349) (lf 1310803)) (node (lf 123705863905425) (lf 794719) (lf 3539327) (lf 134155988795496)) (node (lf 1515689) (lf 8389501005) (lf 1144050657881211000) (lf 1515689)) (node (lf 12101532535098123534404) (lf 1121531563521933496) (lf 116561118822484) (lf 12101532535098123534404)))) (node (node (node (lf 1597579) (lf 13758931085) (lf 14020088513050138345532) (lf 1135017070146060360)) (node (lf 10805715085) (lf 6510288921) (lf 3424597) (lf 103363220307976)) (node (lf 15503532199) (lf 1876163) (lf 109964249595932) (lf 15503532199)) (node (lf 1548349) (lf 131407344877774) (lf 105564660236312) (lf 1548349))) (node (node (lf 11074183301) (lf 15101173961) (lf 1148553160883421374) (lf 1117015865776078944)) (node (lf 2080563207) (lf 1007691) (lf 3162467) (lf 129752305074196)) (node (lf 130303739125925) (lf 16443613413) (lf 139651063988254) (lf 130303739125925)) (node (lf 869299194305118368) (lf 139104664576213) (lf 113262583201820) (lf 869299194305118368))) (node (node (lf 92919001391241) (lf 121510330671253) (lf 3473695) (lf 1004380791624548364)) (node (lf 2080612379) (lf 6241820749) (lf 3473785) (lf 103365233573926)) (node (lf 16443187349) (lf 136904835670185) (lf 138551552901244) (lf 16443187349)) (node (lf 8412634141899923931268) (lf 16712130791) (lf 138551351017502) (lf 8412634141899923931268))) (node (node (lf 774698310208405636) (lf 1777863) (lf 3260741) (lf 14966636582)) (node (lf 123158188531856) (lf 1843423) (lf 12886081571) (lf 123158188531856)) (node (lf 12953526425) (lf 139104127590573) (lf 12886081566) (lf 12953526425)) (node (lf 15638012101) (lf 1121530463204868280) (lf 139650863005822) (lf 15638012101)))) (node (node (node (lf 1409359877) (lf 12322848423038629232654) (lf 1139548161054572732) (lf 1008918479602712652)) (node (lf 945840594210685075) (lf 15101272277) (lf 3424599) (lf 103363488743436)) (node (lf 128104447402149) (lf 1925315) (lf 123158389325852) (lf 128104447402149)) (node (lf 16980123837) (lf 7449976937) (lf 954868684320047128) (lf 16980123837))) (node (node (lf 2617319431) (lf 123159128408264) (lf 3514795) (lf 1144050657679884408)) (node (lf 1237127) (lf 1827037) (lf 3285391) (lf 12617777212)) (node (lf 1062952877763674276) (lf 15369543845) (lf 12886310979) (lf 1062952877763674276)) (node (lf 565315) (lf 16712114405) (lf 138551351017500) (lf 565315))) (node (node (lf 6198790635083801870468) (lf 9003002018649834406036) (lf 3195173) (lf 1004393985898496014)) (node (lf 33537050976269) (lf 6241755165) (lf 3416479) (lf 127555966140476)) (node (lf 134153036562580) (lf 1117020816129196200) (lf 1117004870861127756) (lf 134153036562580)) (node (lf 5302198343) (lf 2023655) (lf 116559776645204) (lf 5302198343))) (node (node (lf 2080497671) (lf 1827015) (lf 3424585) (lf 12751364158)) (node (lf 417827) (lf 1585320401457348696) (lf 136352529252472) (lf 417827)) (node (lf 16711622809) (lf 1135037413930401964) (lf 109964048859208) (lf 16711622809)) (node (lf 8560262138234951729288) (lf 8523833451) (lf 112163072344140) (lf 8560262138234951729288)))) (node (node (node (lf 2483200005) (lf 13893197967) (lf 14093884496544902529118) (lf 1008919579114340430)) (node (lf 10268876947) (lf 16711950553) (lf 3318163) (lf 10738581518)) (node (lf 828755251310133384) (lf 7315693637) (lf 13087604766) (lf 828755251310133384)) (node (lf 16980123837) (lf 202317522370664) (lf 1144019868669952024) (lf 16980123837))) (node (node (lf 11208417415) (lf 1745107) (lf 3195149) (lf 9371900864724097204300)) (node (lf 119307817394325) (lf 1826971) (lf 3482023) (lf 1062977066146562152)) (node (lf 516135) (lf 16040911015) (lf 109964250579016) (lf 516135)) (node (lf 1613893) (lf 16980549845) (lf 12886278174) (lf 1613893))) (node (node (lf 11476787339) (lf 729111) (lf 3162419) (lf 14966439950)) (node (lf 10551960982613777399830) (lf 16980386013) (lf 3408255) (lf 129755526299716)) (node (lf 135252279607446) (lf 16040943787) (lf 1144030866671910996) (lf 135252279607446)) (node (lf 15503794375) (lf 13872496543863466164280) (lf 139649520828542) (lf 15503794375))) (node (node (lf 113259362508938) (lf 2023575) (lf 3359055) (lf 1071984269629177960)) (node (lf 160531180961796) (lf 193520556818520) (lf 107212584501272) (lf 160531180961796)) (node (lf 16711622825) (lf 7449927759) (lf 123158188392544) (lf 16711622825)) (node (lf 8634004080183119200394) (lf 2072827) (lf 136352328155256) (lf 8634004080183119200394))))))
set_option maxRecDepth 524288 in
private def p13338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12dc231449b89a2126a218c4d108610f2626283c8860f12cc183449b895e0c1a24cc4b5060d0ad624d82b4892f127415a4269893209a2085c49704d103d607a810a85f30b9c17c40df85da037a212c2eb08490dd615383748e6705dc399471785e61c5a258c175069d0e8e07d84b087270cfc202424585e60e4a0e5c1b9039507460dc81d08487090c1d14097848a025a182c2ef0609044e07d811284ab08fc12a4259847e09620ffc1bd03fd07360dc81cc839f06e40e7412b81fa04aa111c2f1044510a6179842888570bcc215442f85e610ba388c3f90e211dde0d5876a83bf077c140477581ba0ac410b476f845617e40fb8231037e1dbc2fb477381021dc61b386c68edf0d9c0fd82068e0302cc3804765815617023afc3d108691d561968354886b0e9421a474b88ea079a17bc2e705ed1cb614a82d90ebd0bee17382fa831306940c4472582d2028c3b4471985da02ac06f4477899a11da26dc4dd05d6136c210457185de1c5a255c72504be09740c4437587a205dc1f6425383020f9a109c39f042a0d8c109424b853a12aa0e4c23d0495071e12981c703920dd224fc29b0ae110d60bb83e8805f00bc05340038006127c21a445f835a117a38ac2cd019e11b6176846c89570efc2554713830e034c1bbc0fd06ed1c3e3ae86028e1308f404c824c878b0f1437fc0b3050119de02880b302d21bfa23fc4dd08fd177e1ff819b0315177616f85db87fe0ed43a545d78e6e12e22b8c23f0ae1071e11f81c68bab08fc38745bd83ae07a225ec4bf0979169613987148b170b94209457187661c2205ec289017912ae11f82e30e5911262ea81950891117e0b4871288a308fc39644498ede117c3b285d50b4a16f406780e90b1602ac38c85db078e11242ee83f30ee206261758188889317540d3845f0eca16942de80cf01d2162c16f83ff082e1d540d283a501561c642ed8295078e0bac06f86770892114426e84ab0916139421082ab049a0efc2eb445f8baa15c42ef81ab05e6117a3afc23d013a1d7a2b8c5a50ae21dc60d285bc8bb30b8c20d45718e32176c2ec82e7051a0b3417d84a109ba16f438c85db078e176417385d50eca1124055858b01ca15c23b7c5df0ebb0bcc3ae472f85ce0b2c1f9872e8893112426d80df05661082246c2d109191db60d382ef08bd12361f983c7047a0a1c1d4848c8e471c8c1ee41898312037a3b5c3d50ead1da60598767853a031a3abc2f30ead1d962ea8763834e06540b281b285730ae415d818a8ec308f43afc3a90499095e11f83bf04ad1d760d6845e89b30bbc15083048927014437f448d849a123424984d70956132426f84d907ba107c1cb840a8eb7012c0248012892b137424a82688eb3138c242c4bf09091d5e1fc842a8eab02742eb819f0ea70efc1718416817b027405e4751851a0b3417d472f88421ce417d472d8146095a394c2eb034a1cb2391c26303d11c660b587290e3216943a8858b0e46177c17585bd05ee1d442c580ab0b4a033c39185df05d6128426e84490e5d0be614582f88e130b8c12b42f7859a0bda256c23f0e1111b617b80ab095a037c229c46d08a51c662ec829f0e311d460b587290e9f0a9c38c42c38586105a3a6c2cd051e0bdc05e84a50887133422143cb879e0f2c18d474b8336105a3a4c3ff082d1cf639e84488e8f08fc17082568e8b08fc12b41c7838e094a3a1c2e709420bf2109c1f904251d0611f8252895312ac254473f85be105a392c2eb0e491cf626e84a08e4b0bec25084dd0892136c3924733854e1c72394c5d50b4a1ca4399817b0e77069c0d9473989421cde26e84da8e670ee42eb83a50e66176414182d3047a1bd425184d7091a093404e81a707a205c42c5873581660572399c0eb0ae11cc60b5815c8e5f069406f472d8706108a38fc2ef0e3d135626b84d48e5707ac23ac48d09ae11d2247c4cd091d1ca60ca85d48e4f08f4141824d0dfa1bd2220c48d09ae1102392c0df04ce1082391c401079a0bcc0d6842a8e4310041e682f3035210aa38fc29f0e2d1c7605980c68e3712ac228471987a20fa2222c4d708891c5e16f83048e2b09fc1f4471381660f540ae471185e60f34215440d87e61032081c3b905360fa2010c02102051c3e17081c704a90d061a1834105011c361af838c88bf10041ea842a88b3117c22c42a385460a02234c4b708d11c2e19d838c8e130b6c12b434f87a20a8c1a783ea864b03cc192810087df0a6414043e787ce09c41f7470781a60344009443f89a610fa261c1ab071910c6218800288bf130c233441d89a2117a20ac415057210720e9c1b903a51c1619d8354896300f4089445d89a21172219c1b900660cdc0e74379886612c4183437786be04aa040c37706160de203fc4dd0891002603f8009010111e619f835b07290d6625f847886af0d6418483568e070bbc14f8304880b0d7c1c74403831a1014201831a8e030a9406446ff854a032a37ec4a30df7135c246444781b2123c26684468df30b3406c82f9090f111426b84a2886f10dc243442d82fa028c0644393880210b21c8c39306220e420c4c421019b114425584e48187033413980c2830f0624161818686db0da41b6831a86df0dac1b7831a8def05f406446f585ce0a0c16382fa8de70b2417e46f185ce0a3c17f46ef85921bb617382f7851e0bda375c0f30205) (q (ReplayFast.packedGroup 6 0x11dc08583e103d202a40b0803483db0e943a441e386f2119a0edc0a304a907160ba801701ce15d20c2c48705f5011602d806e806b010c0654017806a005c1258174806b05d400b80a30bfa18041658175002e0a741738449030a17fc14682fb094612942538471092e11dc25e81c50bea0d240b381db0bee02041b386850d0e0e7c11b823b06f6013c06180450d2200d404581e303f2088a0edc2e10e8e09541d281bf074107162d485fd0c020b2c0c285ff051a0bec25184d508e205d42248017053a175402a85f701020d9c35781c5074a104420580d7055e08220e2c175053a09640f781ed0ae906160ba8449002e0a740ed818503fa0ee41f4823b04fe013c0e241fd82ea0a741dc874681b7033c06d41db82ea11240c2801707720d3a0ecc27f018d07560eb8306817f0b1c14181c104ad019e0278774806b05d402280c9015209d41e2810a802f15d42fe85fb03aa17d403385ff002e026401a85a8802f02fc00b81750186013c22440bf82d205d204dc73d05f501d602181610185019e2fe81d50bea005c2fd82c705f2128c37d828302ea0a9c1e88067013210d412640678e6605d2032c04f0195005e2fe81d50bea17ec2d48017013201942ff80ef006b0a0c16382fb09461bec0e481c10bee00d42e040658bf617f4163828305f6128c37d8017013209340ba80bf0ebd005e0ba84490ef617f42fd81d50bea16a42248283058e0bec252847709461bec2388175017214dc29a87790bfe005c03385f6808b09bc13e80c8802f0d240e081eb039209240f3801701360eac1d381db03b2011421c8431093601940fe83650411019e2ba85c1040200d601a82270bf100d61a480cf05060b1c17d84a508ee128423f8175017214dc29a81d703ce07a424c81c3006a01d40228439087610c421f809b00ce10b23bdc04f01dd1de60ba80b30ef11bce23b84970de51de61538185019112660eb84988eeb05f40614337866e074a3b9c27f01951c0624284a683ab17ec2d484490bfa05d42ba85c1019e0a0c16382fb09461bec25384bd0942015415287010132072421681bf046217dc102822b0bf207540fb8345070a0e7a0eac47f00f20752380c17502fa01543804771852e12fa395c1c1059e1cac0e4476f842a1d6420f41f983f2081a3b5c3ff08251d361f983c70e9910ae200842a82eb05d42ba4765890a113a384c3a50e111d461f9841e8e9b0e0420f424387a6090a3a5c2150e5f0abc20f472787e61c8e1e3841e86ef017c1bb44b3889a120c259470f878e108226bc389084912560e084d683ab07540ee84948dfb0f1c3974495892a17e237cc02903991bce1d483490e4502d605b80b48de31c6c071444785b20274223872c8d4f059c0924603834a1c522c7c0ab019e037226bc2c70752132e37a86fd04911306250807f01b911f60e081c9040e11f4248430b84361d64211425783921bec25182fa82eb132c11a85f509ae17fc1a4822d0bf2075c2c78293046617dc0ba825709820b7c26e85fb052e0efc38b80a50e82180c184830b06560e041c586c089bb0b3c0e0874b0391130626584d7046a17d42ff8349045a17e40eb82330bee07ec3008367096b0e1421bc215073e10dc2604257846612d404c82df04ae16a226bc4cb046617dc0ba871f01021c7c3b88600896b12d430044d3878e0fcc21044cb8b1e1d942fe85c10b52163c37884a100fe033c2654213870a084a24cc385043512560fd821686070b1c1d4830185f61bf41264175811616a42c781750bfe0a540768301046608d411683030b8217dc2fa85f9019e0d240eb8499092a1c64226847703ce06fc0e085fb09a30efc3a044998bee1804040836700f21a9a001c003093107b614c825903da1dba12bc09d0bf60a5c12b415988660562266c71909631c6c27283db87061092134c3db04d112560d181a50ed6180a220c3d508550f9e19581ce87930e5c10a40bb852a0274396844101750e861d083dc83130f1c1f981888743098c0f3434786920f8a183c1fb04290ad608b815e82eb112415a8175068e17f416d8233046a0ee414d83e70e821d141a68306814b1d043a280a5039d0d1e17a80ec82eb05d422443078062073a15ac5a90b1e17ec04e82d3051208f41ec85370a6a0f242fb84b105f617f411a822d0b8217d42fc82ed019e02ac0e081d703f60724245849108fe0ad424a8359042a0e840f38347060d12c62fb858f0bf6027416982890892128c37d81c9049a07041d284b10be9132e06f81a50e1d0f2611980ec86ff0e0410a437d87e61ca2183c37f07020df41e48306898b075c03c84b2897f0b6c18244b785c20a6c25b4025804a00a412a44b787721d0225ac7730bed02d605a801284270ba410944b385d21dd20e3c23f038d12be17386f2893b0b9c3a6442d85ce1be2193c2c70e4d0086193802085ff0b9c3a841c5853a10b2070c2ed01c1052e17382fe81ef03dc0a541b7836e0712080c0f30201085e1748216849b08f41264249847a092217ec2e705f91086175842081bb0bb406e40e385da038a211c2eb0845107e175841e884f0bac213421d85d2087210dc2e904350856174821484330ba410c40ff81e603fa232c4d308c9115e269845688fb12fc23e410b899a042a24bc4cd099511ee26b849688e3135c23d42b589ba0ad2235c46b08e10f2625b83c888c7) (ReplayFast.packedGroup 6 0x12ec13183e0840f121424841bd86120c420ddc30f06260d4202dc31303760c5c0de82068073016c01c807a806700cc19b402583e200940e7427384e209cc0af43c983de0f9a1aec2870ec10c561ae837286230c441b9430d88121b8a128c251061a0c541b943c581f61d6a197c1fb0712136c21240f5878e069407a42d58406137a128c32f0785077617881dd04a109160d482448407135437d82d5050e0ea4124820306490d1e0e084ca82cb059417342038406102a0e3c299038d03d607a842086730e9420d42f3808602641794035869200d213ac385086909ae38782b30e3102c603f873701c20acc38740978162025a120c26b04ea031a0ecc27103b103ee07d815e83e7014412081f2864b08f4167847a8643144c28a8012863b02cc2fb430387be09741f142f3869209ea032c0b300c909f614383a904920f8c0df827c857f0d9c1a481fb03ae10da15bc2cf07890aae145849484f70a14395427985160d1a0e2c1ad0389036e16680da82270ccc089427785d6123208fc297023d09be150849884db0ffc0cd875284ab0e0421f842284a308fc1f7424186260c3c1a94239852e0b6c3a042238372076e14e81da80ab01540f94207871a088a0fbc5070692140a0f9c1b903760a940fb419184ce037a0c5c2a7048206ec1e886fe829b15642aa81c10abd04ce0cc810502a904c60eb82d70526070404e81c909ba122c23f83c8823f0b6c12a411384a20742088c2a10e2d0406146830281ff033c255403d819e00f207bc45309ce135a07ac2ab056611b2000c001002d03ce31b83890c41015e01d8056811307ec1f984e280bf17240e085c280a700ec0894019867a044a000c00105e20bcc1c8868905e20bcc1c280f6800300640cc800100c604140bc81350bea014c32f81470d11014e235805f01e6047a00dc1e1046d006600c82f30bde0bc42f285f507121a2200cc2f105e60bbc00d86330c3e0e0400c401b85e60bc400d8625070a006200dc0530332000404480f507e60b2c33a866b0036116c234819101aa09ba07ac1990002022433a866b0326116400d40538332000403180890cd203d409c836305e209dc17982ef04da17442e585c701fe173c1b885c507020b240fd82fd0942128c253847f08e212f41bf8207073e170c0df834500a607da07fc3f305960bf425184d508160e940b3815480cb05f403240f7870617ca07ac2ef01dd0226082819905e20afc15e827905e609ec2df85ef0bca02240a6818d00f20e240af846b0b821972044c10505de17a42d382cd0b7e033c17985ef03320afc15e82b7031a062c09781a3083617b401ec3f309550086088815e803f0cfc08940018332000200cc3910d11000601080010baa006407f845508ba04cc00f82f105e600f41af85c1072a0ce4337803701e900f60108688803f04dc09a82f10112016c0418009007a021c331813b0cc90006010813305e2000409b81350112016c00f80830c9200f409d864681130bc4179808908f203dc32c813b0cad03de09e85a8811319c409e865c803f0bc42fc40018042000409886530c820bc417984790ca20504327805f0111000601085d502660bc41778139003e115422e841d00021934340839d0cfe07d404682388003017417885c10002191c0a086430012021c322400186be0bc4179839506721704079866f0282196c07a800101ed03ce17880898072020a010c0890bf5007e079802101fe0404192801f063a0c840f9408985e2051c32f8089001107ce0f9867a8bf704cc09a8143028e1944235864e8bf3021400441f38c961984341867904a207ca2fbc169019517d617882f307211756099866a8b830bc4179835f0b8104ce099812d0ca9036606782cd01b104ce0998654897f05ac1dc84be826704cc15f82bd0319170619f83948b5305043364575867e0e8a00dc01b01fd11ae178805f007a020a1f6c2a707d910f6235843c8ae30e24211453785360b8c1d9874083e707cc195802903a112fe15380a30e8e12fc12c4535851611920a5c28b0295138e1c084db083e097413182fb0e02085226dc4e309ca1214254821504b60bea1a6c34d07d512fe1e880b307d60324014832b03e6073a24ec6c5073a1b02005c33106661052002c0050016029a24dc3bd02a912660748570890f0a3417d42a984320aa417d447d85920bea13ec34504f9119e1898317071d119616582fa887f0abc10a443b86921b9213ec27304fa07da21cc0ab06c90c061638300886b07ec10c437f83f6075c1bf43c983f60f2423e443186921b0a216c0cf0e310f8624b83e088230aac17d44018e720bea1f4c2cf04990de61bc82fa878b07040e4439782520c6a15cc1a7032a0ae20cfc19f08290de626d84a086cb027424e434f8e02086a182c3c700df0694266402b805601ba04ac3a5049a122c03f809485cf069c0d8427f88ca064a137c1a50955095e19a83c2847701e406e4095834a1c62017c5df02ae055404a802e838b10040c5417587e60f1c20583dd072e107a040c331039d005e0ba80170542071425f808083fb0d2414883c705d607ec0eb8381042a120c242803509c60ab420f41f9819e037a040c1f9002e07140ba82a1060a0b742fb85710c0217ec0508575046a02042fa81cd06ce070436f41f9838a05d4224817d0186013c2ba40a9890613843a54035892e))) (q (ReplayFast.packedGroup 6 0x68c01782e50bbe061c069841906e20da409540d7813a093205ec051040e00bc05e80a5038902f61fc8248814b0dc403681a1086100be028802f05be08d405285930b2202f42cf80d7045a165206bc3c705220d240fd81d707020dfc21b876f09060d8c1f88497002e0f740ce8338817b0b7c11a859106920fe438b877104e2165c1168429059e16541bd83a503f6075c2098363086d02960178207019e02f405283050c3502961038051005e08d405e80a502920a5405582ed01ae09441e3810b046a066c0b381d9045a18741c881c107061aea128c62d026208b431240d7852a08b406b4149819e18441e38611083a1332052c02f052e014416f8235077e08e43b583310149035e2f785e5078e042a05ec2950156014411a80cf05da0fe438b80d70ee2199c13881a3045a10a438c837b0896113422784530df6110c24281490c0a185430982d3013a02f40eb82690499052614a814903aa187404e82b6829309d4303402f840e00bc2c9859905ae0a3417d84a10e6e1d742cf83c7034a0f6a017c207052a1d7403a8149005e185c319862705ae070404e81c904d6122a017c2950156081c02882cd05ee1c5425181a30df609441b2809d005e09320a4c2070eba033c0a48161860a18ca0a4c2070eba01d405580cf00a20bdc38a84a100fe03740b0822b07220524365416185ee128c37d871503460a543028609078a02741f4802f82c2066c1d2802e84a3069431642498492068c22042498e2a17a2103c2490466161c02885b30eba16e412882070de909262c3829501560bb42d6875d0b720f1c12482350b56042c11685ae82170dfc1c081fb03ae120c3b782ad02150926124858683a70cc40e9425184da16c2124c5b30dde081e250873701e9044e0188112838b066c1ea81c4829712840a541e783c20d5a0ecc4330936072a04fc4a108fe0c1a04bc09f012d05d61df83e081af1c5c1388756818b002c0e940bb877e176203ac26d00a3014403a862b0176167406282330542186433b860f063a0bcc18140c5817601442ce80b300ea18ac1438631058e1bd425186fb02d2124c307835706921ad4361806700ca058c04c827108c209340e482b508ae0eac0e186eb0d6501d602880bb0e4a1672034c3910d95014602881e70466035c06283a900ea19dc3058349050e01a426483dd078e117c31940d780a2079c062828705a21bd425186fb0ec20264033823102e901a6119854b050e0ea416886fb09aa1d8404c845f012e18cc0ec840d00d2035c34a407580a2079c11980c5050e0ea416885b30cee16ac17c8101094a026424b86f300ea09e20f3c051046602ec2c380c5050e0b44028859908ca128c37d83df0ec21a5406b86b7037b066400b40c580a2031411987250c4e0a3423284a10e6e089c30e874d0eba18b20bac3570bc1031602880bb0b2e08cc05d80c50b220a4402882e10b32119425084a5094e11fc23b84bd07be0d24113859501a3075c0f381bf0425031e0d280e0818b08c4028c0bb00a2031406885930c2a08d4302834901660a8411680c70c2503460de80d1037a01440ba82a1018a117c316820383fa08b430e41bd80a205d40c4c2a100ca08d42f0417580a2031405d8597075202ec0ba83ef038208d42c8417589161cdc3ae83110b3d03163b880518312014431386170176166406286770c15031614383a90b660b6405d859903820924245873708be0c443194051831202ec14682cb040e014430a83a908ca128425184a50e6e135424b817508be186a028c0bb0312081c1768051019e19dc146846509460b2c3ae80c507520d1c10183f30c2103160de860880a30b2c14685b10556014415282fb0202128c25280990df6125c06280c302c209f2103c3d90b26081c2cb418981761c942cc828d08ca128439b875d06fa167a05dc0bb06ba18c411980bb06ba18c430c85b7019e02ac116862304ea01e4244845301b902ee0c482330812033c0558251088e02ec39680630086122c03f80dd00e2024a128c3d90612058421786150bce0d9c00b813304a21b1a184c189085e18541b382350c2a0a54116861d070a0c2221cc47f04e910be3b88188838b06b40e28713085d10260c48233031208d411684090b5910c6082813888130d9c2d584090b5d06261ae85b3019e02ac3ae81890c650d761ae80cf05ee02ac250807f01ba051438a44218eba17ba1efc06d002d0d762db829506ba11920dec36707be06f436343df87b20d9c1a486c707be1b0a20ec1a50c210d76250873701ea0d721e2c59108721822155c5b1055616aa1aec75d0b710d5e1ec835708610d66270849707b907660b480b3018607641e240d187520b3a04bc0d1012d013602680a101850c0e0b4871c840f0d9c1d486c704a21b320f4c1c1040e0752065c28d08c9031e1d482d103ae0a441ac830302c2031c065809900860d7423a81e886b30b4414884c9099e1bec1ac835d0b7a026402180c4881307ec0eb83490969081e10383ee86c307041f742cf859e07041a4836087df0a1c167824883bf0f5c0ef43e787aa06b4217436185220d821f1c0b30ded0e861d283dc86c3092424886fb06b213241d041ff86c207fa1f0c297095909ae0d2826a8613182430e834903f60c221efc32906a10cde0fd832486230694269426b80fe1cdc135427580f209d2184c39f086e) (q (ReplayFast.packedGroup 6 0x27e032854b02ca158a044c2c904ba098c04f82fa80cb01940278089032e09ec06d846707ce15620cbc04f00ca09ec1648089009a0bf20b8c0a7013a1ac2044c5250a4209ec0b881a70e4214bc044852d032e06c211bc3890a5d03ee29283670a59036e03c8389034a012406d408985920222032c04f00ca06e411b84f90a6e0644276827b00f213d439080fb09f508de0068065001e01f427682f504f601e405284fb0d3e1c8407740658eba01940c58313062e0e5413d83850d11019613d82f50eba09fc032827905fa128403f823703e50a1603c80c684f31d7417a806504fe09ec28e82fd094208de1c481a5015107ce11d850880cb1d7400380110a1608dc03284ff03e6149c053809d0a5e09ec18b831307160a12032c2a700ca147a11bc5210a16001c008817101ca13fc0f9828f0a4e029c04e8301074a09e20f9c1b9096d013e295804f0a0e07cc27b827b0a3208cc2b082cd047601fc25086ec809f13dc02780e50a99013e22f853309ee07cc118804f0ace154c13d81b9062e0c4c0dd838b07021aec36081e50d1907ce15581f30ac213dc073827b055a0c5c0078313001a020c1c782a483e713dc15582f50a9a03940f98236855b01e429542ab8a0e09ec27b82ab0ac2146417b84a100fe14ac11dc0ab019e08ea155c5190a0e155c2a680eb046a154c09887710ab90a8e06784c105ed07de0dd82ab013a14240fb82a285571ab4358834907021552154c0790d510a6614c82e303721342152c3850d3907ce152806503e50a8e1c086e4853706e41df823884470b84111428185060d1a04dc09b03f109fe13f851705b20b4c140427f859609fa143c23309d509fe16682c704fd0a060dc8280850b0e0435542818ac614dc2ad427f8372001c008800f001a0c8429b851a84fb06e41dc823884a30ee4128427b831e151a0b2c19702c909e60ca815684ef03a43b1427185b6088a128c29d04a100f60d2803c84d70b0415e828084d30e14312426781461d9a130c2f903ae0d3a12cc1d7070210fc39142098762082212bc3ff031905761e9815c84a3028c12c40638146018a124c09d04ed090e06783048433039c01a41d583aa02f2109c389061503ee1c480fb0de908261fd8242840f02740e4402f81da00ba0eac48b08fe0752100c3cd085507f6075870281af0b4c06b40638772018a0f6c0e70e3d079e15381810191078e1dc810a83bf08841c841d98d261b940f286e0819b069439480cd03f1071615080e700c9070e1aa835307a20a8a0dfc30d0dcd066e131841e83270b942ed418387a2069c0c18734832315f40c7c19502c906260d586d2830b0a3437e417d87a21cc207dc0fb0941058e1c180a882c302cc15281de8293039c26c40d586ce07ec16c838107e60bac0eb837f0ede1204130847109aa11ec10480d5081d04ae07484d882230b1c16482cd0b75042e14e845081f711fc39b821b0432098c39740e1884a1d6410e40db81c60384132826705620acc10e8759084d0146028815681b30b3417d40d181660f440bb80fa8093113c024848504b6086a05ec285056d02e61a583e4816306941c184a1015301fc39b8423084a0acc0c840a5834a0fcc2b8807509ca097c254846480eb15c427280790de1018e14d874680a3095c0a9404b86920e7a024c44f00fe121425082a8806b00bc01a804f03ce012201ac051006a012c03180a5002d018e01a82330bd1012e025802f02d2030c04c8051006a092c024829105ca0b3403382fb00c6128425184a5094e11fc22286fb08ee12f406d818f044e01d40f6824c80eb0a44172861d06920342033c2cd030a0362025c02f02d2030c04c8051006a092c024829105ca08cc2d985b1058e0d2417c84a10946129c23f86fb097a07240df82270b5e075c1ef82128093012433b802e809301d4304802f006a08cc2d580490132019c2f040498c161bd425186fb088a05a4163828d040202e40e4824d01b20c8c00e81b708de118c0b186b4806b00bc02882ed016201d405e82910092185c30a82a1022208f430d822d078e184c0eb8381006a02a2024c0bd00ea00bc028804905420444032822d0bde0d240fe861d063a0c0c021804a817b00bc0c4804881630bd402440af85920cba026c4390941012e04c827a809301240258617005e01441258627038207840f3817d009a073435e404b809200bc025804f03cd012e024810b005e014412580af00920a440f0802f00a2092c16482fb09461114025835702fa019c35a809901b600bc05c8051080e058c13f84608097012c09540af8c360f1c30a82c70a82150c14880b302d2030c05e80990096033c37a84a1094601fc39b86fb049a07240ae83ab074e070c0d180df016212ac21280af015a01cc1fb8387000504ae0b480c2817b09c43b9404b813216b405f85b0809300bc33b810b017a00bc028824b080e181430586090c2214fc29d83ff012e066c095804b00921d6c383818d024e005a095c6f509461bec22284a10e6e0a340b480b3078e0b5c29e8539063a030c138809902ba036c12681a3074e0eac1bc842503260fdc1c381e28217117c01740bd805e19dc2d5402f805e08cc05e875d0b3e0f1c10380750b2e0b4c1438051005e0b942cc82fb094a125c1ff819b046216441a483a1082d02f60178233017a081c067816100a2066c1ff82070e2a) (ReplayFast.packedGroup 6 0x67e0d4870c833710742e14199844210120cbc6170c4e0704305417b8ade01e42bd417386ce185a02fc05f0b89042e0fd838105d611ec24084df0336085207bc1a501ee0a12070c1a500f20e2407040df874a0ea408580de82df05cc14e816f0ed1027e1db809e801f068400740db840a036a011c085004501f6169807c82e3050435040c98166032209ec38902e1043609e86d0816f02dc086815e82f30b6c0f14171886a1c0417e410387a205ac081412982ce04ca084c2bb058500860848154802704a4093831b00260f5c010400f877a003a0b7c77b07c50286050810702a502b60cc816e800702b4001416f820a04cc084c70902a5039e2b8810909bd039638380b3012e057c0098053024e0d0c135818c8087026402181e681bf037c0c7862881bf05bc0c7875d0c5a037c0c882a10466039c11a80e50406182206fc18f0eba189c06f85c882df063c31485970eba18b41e3806f0b91059613a8765047501be067806e819b0fcc066416382ee1d3a088c32d066a0faa06fc0cf0c5a06941c180a90942036412f825d0962037a01ec2cd007903d612f825d096207e2075c20f027103960c880e50c7a03ac31d828d0222128439b85d30c2a03d407185a081eb03ac31d875d0c7e039407a863c81cb039430a414f834a058a072c19502f61cec30a80eb0c7616ec3ae863f032203942e986030b4103ae2f881910c2a05e407581b5032a18520a6c1a500f2084a095c385057d044608882fa823f0b8c1fd83af082d0426174833681f70d6c38540e3834e05bc07280e281d3175c1cf40e3832a06ca06dc31f003a06da06bc3c10e89032e35081410d9d03260b480c8814b022c077409f82fe0d3204dc1f10df101ee01481d2801f04240aa400d801a003c03d40838e721c9a032c28300c901f6144820680eb0b241404039810a00e2030c28901ad016e02d800680ab08b4003404f80c207fa022c3cf067a0fb201ac2cd0135008e0118044802312741cc839b0d7d001e01a80110a9e09ec02a8011000e1d740528550800f00d4008854f002201d4280827b009e015400380110476114c2738311032d01d6008854b009e0154008821909e901360d28074802303a418b83130716015413d800f001a020c1c282a8800f00d402781b90a36004428b8007074a0ea411c8514800f1434026827b009e015400380110a2e09dc275807901d6144428781d709fa02ac0fd81b90966085c247848906c2114c28a80e3023e08e40d1809e809b004428b823509d50046027827b000e0154288828d009a11f2003c4eb006a0a1c28b804f00aa001c13d80110462143a008c51b0196128423f807f09fa02ac2624007806a146c14385170596013c02a827b000e0044007800d04460c841d484eb0462143c17c84a1094611fc26a80790a1e075c10d8217055e0e64205403581b61ddc03e8055006a013a06dc07d062e0c4c1c5805504f6003c0068083070a059201ac03509e901f606d807d009e09ec18b83130a961d742a8838b07020f6407d853f037610ea07dc23509e9036e06d807d032d036e02a80db04f501f602a827b00fa036c027805500fa0a343bb827b0a3a0364250807f01f603940f940fb80fa01543bb80fb04f501f618b83130eee0e2c03e814d0ac901f613d838100aa003c00682a9011601f207dc0db09f5029e24184e104b1027e0ca814f035d019604e830080ab0194294804f07b209ec02a84ff013e029c29181bb0692142c17b84a10d8611fc39b80ed04b21ddc29740a7813e015427f827b062e001c00883130eba14bc1c583810a160a64095409f84f60194294804f051a14b416582fb09421cdc3a6875d0a5d015613d80650a52013c14680550eba14bc1c0809f0a5a0b2c200874c813f0f1c146850b059a0bec25284a7092e12f41ee839f074a0d8c0cf852080ab0d24291834500aa147a032c52100ca149c04f829b0a59027e0328527009e09ec074852f0702029c04f8525057e148a074c31706260e3c12240a784e213fc14a81b904720e941e3874d09c2125c1ee8349045e148a032c50b04f6019429680e90eda08da032c065048e142c02783d904f6001c18b8011062609bc3bb80a7045e0e2c0fb40e9848e0c6402783d9061e101c1e183a9062e0c4c3b6852f0716092427f80e90d910196285804f04f6149403280fb013e148a07dc1e903aa0ea404e852d04de13fa04fc23509d901961bd8245046d013e04f8065009e05c4390852f04f60c5c189838b070203ec16e81fd09d903ee18b830f01f61c7c07584ec82e3027c29040fb86e603ec374412b82e2149a04fc09f0256065e3ae85508257027c032804f02561c8438f814d81d613ea095c04f0e42027c032812b03fa13ea095c56903720c5c18782db05ba15641b9836709f603ac11a814d0d71027e04f82b90255059603c869c8257019404f82db0a921434067827b05d20b7c2a783f305ba15140fd832509be12041c0830704c61d4204fc09f00ca09ec095854902ca052411a82330a02143429f81310a89059604f84f48257013c13e8064813f013c03281fd04fa0644027806503fa13ac032804f001a003c0fe807d04f607f409584e9013a001c008827d014e01e434c406580ca027c2b281ad00ca013c04f82010ac9027e03281650a0a14a428b809f03070fcc05580cc82cb01942a58183009d)))) (q (q (ReplayFast.packedGroup 6 0x10404140238082042200ec041013d005e0208080801b0104006401580820204108800c801f010400a400783c2044a001c041082900060008191000e03bc001872501c9000e000804f03210006003857f000200ec02a83a500ca15b2000c56d000e15fc37a84a30df60b1c1418169004200042c284ef01f203bc2b7800f0132019c19381c9003a0c8c06786f5094201fc16381a5018e12ac05481f900ee01cc1fb83f5070e000a007c16906060904061802304e5001e2c2856f001e160c1f980250322001c2c080e9020d001e04a803f008213c414f816b07a2005c02b805306ea01140038354812b00940c8800f0ade16142b6858305b2033c01d80550512027404a4025804a013e25f804e801f003c0508190801f1774072803f048e082400740a189e2002c012405581fe15ca027c10301c900fe01f856d0ade033c2c2804f0bba05e42c1819107e60b64117823d021615e2027c56d0ade033c2c2804f0b0100fe114857a801f16042bb834901ca05a4007858505de039415080b302d200fc1ff82df008213c402b81d106a21b7402a8104807f0f5c01f815f067a0cfc1c1867c80af05a4050402581ca092c16d80e5054215bc2c2858307e6028c06b81db00ae0094074c225009a15ea072c581007615bc2c283c700de15b2068c0e90849015602a8418810f121410e403b831e15aa013c2a707a202cc0f380d1010e014c08a80270076039207cc18f09e5004e0b4801281c7038c10c40d3808203e205cc0b901a503960b480e480e3059c038410787e60bac2bc856f0ada0c4406782d481f703ec0c6408782d2021a082c1910aee07042bc401782220edc05a4007800e005a069c0d3002d004e00980168107020c00b40a18142005a07fc129002d003e007801681fb041c00b40b9833a005a05bc12f002d02b60828016813f04e400b4081826a005a035c06b002d001e1e8809f026602dc08783ad01f6001a038c0ad002d00d61b8801680170b6c14b8041093e0ecc29b811f001600d420a803107fa083404080b9038d002e020800b077608e2003c00700e10396072801680db01b400b40f985be106a003c00701f1004e00380128173001c05c4047800e011a072c00701c903ee003870680e3001c2014055800e0db201fc34102bd00d6020873e801b04dc00b4007800e00340c7854c801b00d4006875d031e152c29080590aa100d60c7850c801b1d7402a800c800f063c07d8007044e06e401a853701fa152c28685490dea1484250807f007e053c2a8403f8a42001c1788711034610b40c58500806b001c178818b01fe03f42a580fb000e08ac01a80710a42140401f850c806b152c187831706e61514280853f0a1a153c1b382930d3614840a280ab006903fe07680fd80aa03ee27a8721001903ae04c80ea809b0534132804c802f063c00b40f981fa0e5a004c0090d51034e069812704ad032e0a7814a812f0b3407f4013816605740658097001e028400940f187fe02ea075c3a50181037e1e383a906b2134a05cc36b06de0f2c05c4083841a03aa02dc08305fd0036006805a80a305740284063814606041dc825100c6056204dc0f901690096012809a8143010405040db831e172205dc0410175032e0208186819301040ad40c18082055a05ac04102a9004e07e8012814b0b2409e402180820082028c04100a1021e0208152810b0244064405d874a068c2d2817c80b302c417f405785420322029c3d1016605dc0af404f878e03da020c1950379008e08a802280730f6406f402b870609a200ac02b002a00e2015c6a10342032c35081b302190056020802b0dae00540278575035d00fe05582a2802b010401586d7002a06bc0b6803f0361013e35081a10d42010400a835b067e05140c4838c8057010419e802b009e0e8c020811905cd013e36d81470d4100ae33a8673002a00ac08c81b1035203ea015c3290055010636781bb0d9e05c409f818903bd00fe1ad833f098500de10f804e802b005401b81b30db20e6436d40378db219d43398015007e0e7436b8117006d00fe36c8015026e0e741cc80170dae1b6c22481190362043435081ab03bd008e0118052806f0cb4015c33d0032010401f4023804e00ec02b816100b1005600a86d90d9e008c078802b035a05043508037023606c40a186db0676067a01bc139010d00ae367819902821a8405286cf006e048a011c01500ba1b3c05a802b027604b40118170805702d401586cf002a04840a086a1010a030205ac02b0d9e0054091813b025a069a052c12d010f0ddc0dd402b8056005402ec431002d00ae36781410d42017409d80870055017636781410d42005c09b8143036e1b6a01cc0a50d6d00ae02e812d0055005636c8015035900de0a080390d41005636786d9002a1a3c0e18399023a1b6a00ac6d90386050c36d80b503c207bc36a80370d2e005421e80da806f00dc22441c3889204dc0ccc1430db60cec0cc81708377050c36d41b78676066201bc12d0275005601b80148183030435b403f807e070a05ac32d0e09015e0138056808f02d40af4015802a011a0dac1e1039d04760fa811c83670cfc1af875d0719069e0a186db06ee05c209dc13b0da103c60d386d081830304078403384da00ca0d7c39b0db506b61ce86d6834f04ec367411d867604743aa4087810e1ada0d0c1470db5) (q (ReplayFast.packedGroup 6 0xae0488000804f0234000402180d6000200fc1e1039500660f081cc802707bc020400983e20102002c2310081000e009826d0012000c00983ff003201dc002807505ee128c37d8049018e036c03e805f045603ca00cc0130012000c03b800500ea0bdc25186fb006a162c05d83a500c2036a009c0190006004c08180da8033021c004800300ee01543ae81050706016a009c0870012000c03b800500ea0bdc25186fb008a002a002c45f0012000c03b800501b60a0c16686f509461bec009805502d2009c010815102c5004e0048003000a036c03b86f509421cdc082816901660f1c00c80870026068c1ed401987b2101c08081850132068c028400582d202cc004829d04ce028c04280e88007002400c80a7034a03d40048019000a000c25f80bf05a6007c043837d02c6137c1d286fb0236093200fc001000600141da8253068a002400c84bf017e02cc01582270456038402080ed029e11cc24581eb008602f2001c1a500320014015800900aa0f1c1c1814f07b6131c25c84e500021c6c03c81f904be0f741d2801f010e000c1b180d0803f01e406f8039017e0b8411580ef00950066027875d00560004115801900e2010200cc00502d21d74002802b0002089c072824b0456030c02c8040800b00240028055005e0002002c0090eba001404f807301560064066808680330ed407f800a800b05ac1e8800901ce00f40c983b507fe02e405a809b01fe030401980fd0a6e011c0028019003e00ec05b8010807b05ac3ae8009010e00f4081809d00f61c5402e80648057012400480c5059a1d7406b81a5005607e412f80b105f500ae03f84530942139c015805680131d7408a80690092177402a808901ae00ac1c883c7001201bc07180d28013042c00440898002012411680c680d300041168001009201a406981c5001501a6024808700d21d7406b40698092060c063404b80960102029c02b00d10126000875d00a601241c28105015201041188107014a02240a280ae8153014c0248105059a0e140eb82f904c2128423f8737028a0952029c75d00a601cc0268076814f1d74039407b817e030c01e80da80a701ec0568053010e015409580a680a7002c3ae807b00a602a40004053815a01ec1c2805503f6014c053c041046a0002029c3c703ae0d2414880a70ede10dc24b83f100a502b603d8001046a010405680d50bba021a056c00100f61d7400580a9838a02740b2810480f701ec050c233000101ee3ae80e5020e01361c4804c80f30d24115804080930e1403c8048807f00a401f80f104da01ea038c2f5010e0b2c17c84a100fe020c25186fb0516028438a807081430514041858f00e3027400580eb00e2030a043c75d021203ec05680f90196021c07d80ad01f21d7408480a101620362050c08701f602b407c875d0212180c05080b302320f44067825d050603dc08b80a881f7043408a80fa821b1d7408483810219046e04c8026823300043ae8087023202b402a810901f20f1c071806f014104663ae810900aa021c16680f90162121a08bc1dd01f503ae05180ea822b08b400040cb81960102089c125001502d60b580b482231a2c35181e50d49024e0498000821f007418a801680031d74000405387ba0d8c029410d809a03e2000c18f0001042e0c7817a8213063c31c4107831e1712082c18f0ba103ee0c78622805f063c01740f9831e173a015c18f005503ce0c7856e81df063c0b940ed831e065a02fc18f00bd03ae0c7816e81d3063c07740e7831e03b2072c18f0c3503860c7861681bb063c2d740d7831e1892069c18f0b29031e0c785c6818b063c30f40c3831e18b205fc18f0c4d02b60c786308153063c31540a1831e167204fc18f0b3102760c7859e812f063c2d94095831e16b2043c18f0b6d020e0c785b88103063c2d14077831e172a03ac18f0b1101ce0c7863280cf048c0054063815a002a02cc0bf01d601d202bc42508460974208404d809a0acc02c4055831e01542e64049819e0b3402480dd04be09941a782fa80ab063c02a875d01e618dc02b85b5019e016603c804d050a03dc157844f04c6021a02ac18f0b0208b40c785cd00c6015437a84a1029e0162031c18f0c521d740c7858100c6166c11680550b6a173431b803d049618d2031c18f0b0217342da875d0c6e069438a822d00a901663ae863680af063c3104055831e18ba029c3a501a5011614482d100e101060c780530b2215dc02285c30082183c0f680e30c1901060c7875d0c220fcc2d585c3019e066c2bb804500a61644119860501c61834031860901ce0102029c18f0b86063c2d580530c0a15dc0228165008308b40204053831e15dc1198045831e1d74308818f008a170c2d5804f859a053c3a14045831e182a020c18f0c0d002e3ae818f008216342d3800b0b7e17a42f78045031e069404b82af059a02cc1e8814f09421bd417d85e704b6097414580e10bc207742f24045831e002c2df85e90bde17ac02c85a68083063c00585bf0b4e17a438a81a50841002e0c78573031e013c16f800b02921632005c18f008208cc2f1804f0a6201142f5800b046a08b42f385e102621792022c18f008a010412185be809f08cc0c785ed0bc6063c0228041046a08b42f080d50bc901160c784208083063c2d3403f80820312013c041004d00ee02080fa804b) (ReplayFast.packedGroup 3 0xefc011400d80c600340168016801b0044006400f86660322003c0070062082c1278018800f00c401f83c9000e00443b5800500c6021c00e80270226002c0bf80550042003a01fc063004900861a481be80230cc4021400580c6013c012803f00a20074006811500420014017801080a3013c0318025066206d400f803102e9013e031802500960cc4195801d001a045402480270023019c1c98010809706d4016810e809300bc00e8331021d000e00180dc808f000c041404580060202021c20d036901060018096807b000c04a400581420f22000c005000100ee03680008073089c000403381160002017c08f0001))) (q (ReplayFast.packedGroup 2 0x1c1b183450142000401a8087008214d425384bd073e0e1400140078076018c00e400580160014004806300261a9a002c063000a00bc00e80250662007c1368048800b001c0318005007e003c0da400580c600940168063003a001400d82f1005200b400680630662007c0258093047e0ffc1718037058a) (q (ReplayFast.packedGroup 1 0x454001804d0089001e05884ae800b1d740234001807a000401c875d00a500060318001000e00ac0198005002a00e403383930222051c0ec40078072) (ReplayFast.packedGroup 0 0x280010006010400380448007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13338 : (runProg 5 (evenMask 217) (s13338,get4 s13338 0) p13338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h56 h64 h78 h79 h87 h90 h91 h93 h104 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u89 := (R u93 (R u91 (R u90 Z1281 90) 91) 93)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13338 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1943,(R u109 (R u93 Z3147 93) 109),(R (R Z5471 u22 22) u32 32)⟩,⟨(R (R Z351 u79 79) u87 87),(R u107 Z2241 107),Z3682,Z6692⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R u104 Z2476 104),(R Z4084 u32 32),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨(R u90 Z1455 90),(R u56 Z2795 56),(R (R Z4865 u8 8) u32 32),(R u90 Z1455 90)⟩⟩,⟨⟨(R u1 Z45 1),(R u104 Z2032 104),(R Z3234 u64 64),(R Z5771 u32 32)⟩,⟨(R u90 Z499 90),(R u107 Z2275 107),Z3758,(R (R Z7144 u64 64) u128 128)⟩,⟨(R Z1037 u88 88),(R u49 Z2529 49),(R (R Z4216 u32 32) u79 79),(R Z1037 u88 88)⟩,⟨(R u90 Z1563 90),(R u49 Z2904 49),Z5030,(R u90 Z1563 90)⟩⟩,⟨⟨(R u65 Z130 65),(R u109 (R u107 Z2139 107) 109),Z3433,Z5956⟩,⟨Z608,(R u109 Z2323 109),Z3831,(R Z7389 u16 16)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R u113 Z2616 113),(R Z4557 u32 32),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z1742,(R u90 Z2992 90),(R (R (R Z5212 u22 22) u32 32) u79 79),Z1742⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z2217 43),Z3582,Z6220⟩,⟨(R Z748 u16 16),(R u109 Z2360 109),Z3883,(R (R Z7831 u64 64) u128 128)⟩,⟨Z1413,(R u113 Z2726 113),Z4700,Z1413⟩,⟨Z1837,(R Z3077 u64 64),(R (R Z5373 u20 20) u32 32),Z1837⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1967 u40 40),Z3176,(R Z5755 u32 32)⟩,⟨(R u104 Z383 104),(R u43 Z2246 43),Z3688,(R (R Z6708 u64 64) u128 128)⟩,⟨(R u90 Z927 90),(R u113 Z2506 113),Z4120,(R u90 Z927 90)⟩,⟨(R u93 (R Z1514 u89 89) 93),(R u23 Z2807 23),(R (R Z4927 u32 32) u79 79),(R u93 (R Z1514 u89 89) 93)⟩⟩,⟨⟨(R u65 Z65 65),(R u104 Z2080 104),(R Z3258 u128 128),(R Z5776 u32 32)⟩,⟨Z512,(R u45 Z2299 45),Z3762,(R (R Z7171 u64 64) u128 128)⟩,⟨(R u93 Z1077 93),(R u113 Z2549 113),(R Z4236 u79 79),(R u93 Z1077 93)⟩,⟨(R u93 Z1602 93),Z2958,(R (R (R Z5092 u22 22) u32 32) u78 78),(R u93 Z1602 93)⟩⟩,⟨⟨Z172,Z2176,Z3460,Z5980⟩,⟨Z615,(R u45 Z2331 45),Z3859,(R Z7395 u16 16)⟩,⟨(R u23 Z1168 23),(R u56 Z2645 56),(R Z4568 u32 32),(R u23 Z1168 23)⟩,⟨Z1771,(R Z3021 u27 27),(R (R Z5271 u32 32) u79 79),Z1771⟩⟩,⟨⟨Z277,(R u43 Z2225 43),Z3602,(R (R (R Z6292 u16 16) u64 64) u128 128)⟩,⟨Z822,(R u45 (R u43 Z2393 43) 45),(R Z3976 u8 8),(R (R Z7850 u64 64) u128 128)⟩,⟨(R u91 (R u90 Z1442 90) 91),Z2768,Z4732,(R u91 (R u90 Z1442 90) 91)⟩,⟨(R Z1862 u40 40),(R Z3101 u128 128),(R (R Z5377 u20 20) u32 32),(R Z1862 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u104 Z1985 104),(R Z3184 u64 64),(R Z5760 u32 32)⟩,⟨(R u104 Z397 104),(R u43 Z2250 43),Z3712,(R (R Z6880 u64 64) u128 128)⟩,⟨(R u91 Z982 91),(R u113 Z2511 113),(R Z4160 u78 78),(R u91 Z982 91)⟩,⟨(R (R (R (R Z1540 u22 22) u26 26) u29 29) u32 32),(R (R Z2837 u87 87) u120 120),(R Z5012 u32 32),(R (R (R (R Z1540 u22 22) u26 26) u29 29) u32 32)⟩⟩,⟨⟨(R u65 Z70 65),(R u104 Z2088 104),Z3317,(R Z5781 u32 32)⟩,⟨(R u107 Z542 107),(R u45 Z2310 45),Z3769,(R (R Z7291 u64 64) u128 128)⟩,⟨Z1131,(R u113 Z2554 113),(R (R Z4274 u20 20) u32 32),Z1131⟩,⟨(R (R Z1673 u88 88) u128 128),(R u90 Z2979 90),(R (R Z5151 u32 32) u78 78),(R (R Z1673 u88 88) u128 128)⟩⟩,⟨⟨Z185,Z2201,Z3465,Z6048⟩,⟨(R u109 (R u93 Z663 93) 109),(R u45 Z2335 45),Z3866,(R (R Z7604 u64 64) u128 128)⟩,⟨(R u90 Z1353 90),(R Z2675 u120 120),(R Z4588 u32 32),(R u90 Z1353 90)⟩,⟨Z1781,(R u107 (R u91 Z3035 91) 107),(R (R Z5276 u32 32) u79 79),Z1781⟩⟩,⟨⟨Z300,(R u107 Z2229 107),Z3641,Z6440⟩,⟨(R Z829 u78 78),(R u109 (R u107 Z2419 107) 109),(R (R Z4010 u8 8) u32 32),(R Z829 u78 78)⟩,⟨(R u91 Z1446 91),Z2780,(R (R (R Z4784 u8 8) u20 20) u22 22),(R u91 Z1446 91)⟩,⟨(R u104 Z1876 104),Z3105,(R Z5391 u20 20),(R u104 Z1876 104)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2020 u40 40),(R Z3208 u128 128),(R Z5766 u32 32)⟩,⟨Z459,(R u107 Z2270 107),Z3724,(R (R Z7052 u64 64) u128 128)⟩,⟨Z1024,(R u113 Z2518 113),(R Z4180 u78 78),Z1024⟩,⟨(R u93 (R u90 Z1550 90) 93),(R u56 (R u24 Z2844 24) 56),(R Z5016 u32 32),(R u93 (R u90 Z1550 90) 93)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u104 Z2100 104) u120 120),Z3351,(R Z5788 u32 32)⟩,⟨Z565,(R u109 Z2316 109),Z3826,(R Z7379 u16 16)⟩,⟨(R Z1147 u88 88),Z2575,(R Z4553 u32 32),(R Z1147 u88 88)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u90 Z2988 90),(R (R Z5156 u32 32) u78 78),(R u113 (R u65 Z1714 65) 113)⟩⟩,⟨⟨Z190,Z2205,Z3491,Z6120⟩,⟨(R Z693 u16 16),(R u45 Z2339 45),Z3878,(R (R Z7793 u64 64) u128 128)⟩,⟨(R u90 (R Z1357 u89 89) 90),(R Z2680 u120 120),Z4648,(R u90 (R Z1357 u89 89) 90)⟩,⟨(R u43 Z1792 43),Z3052,(R (R Z5322 u20 20) u22 22),(R u43 Z1792 43)⟩⟩,⟨⟨(R u23 Z320 23),(R u107 Z2236 107),Z3656,Z6640⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2457 u16 16) u40 40),(R Z4044 u8 8),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1450 90),(R Z2786 u120 120),(R (R Z4860 u8 8) u32 32),(R u90 Z1450 90)⟩,⟨Z1890,(R u109 Z3134 109),(R (R Z5466 u22 22) u32 32),Z1890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1949,(R u109 (R u93 Z3150 93) 109),(R (R Z5472 u22 22) u32 32)⟩,⟨(R (R Z352 u79 79) u87 87),(R u43 Z2243 43),Z3683,Z6696⟩,⟨(R (R Z906 u20 20) u22 22),(R u104 Z2479 104),Z4088,(R (R Z906 u20 20) u22 22)⟩,⟨Z1458,(R u56 (R u23 Z2796 23) 56),(R (R Z4866 u8 8) u32 32),Z1458⟩⟩,⟨⟨(R u65 Z62 65),Z2048,(R Z3235 u64 64),(R Z5772 u32 32)⟩,⟨(R u90 Z501 90),(R u107 Z2276 107),Z3759,(R (R Z7157 u64 64) u128 128)⟩,⟨(R Z1038 u88 88),(R u49 Z2530 49),(R Z4220 u79 79),(R Z1038 u88 88)⟩,⟨Z1572,(R Z2942 u89 89),(R (R (R Z5063 u32 32) u78 78) u79 79),Z1572⟩⟩,⟨⟨Z141,(R u109 (R u107 Z2140 107) 109),Z3434,Z5960⟩,⟨Z612,(R u109 Z2327 109),Z3854,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u113 Z2617 113),(R Z4559 u32 32),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z1746,Z2993,(R (R Z5268 u32 32) u79 79),Z1746⟩⟩,⟨⟨Z247,(R u43 Z2222 43),Z3585,(R Z6240 u16 16)⟩,⟨(R Z749 u16 16),(R u109 Z2361 109),Z3884,(R (R Z7845 u64 64) u128 128)⟩,⟨(R (R (R (R Z1434 u20 20) u26 26) u27 27) u32 32),Z2734,Z4704,(R (R (R (R Z1434 u20 20) u26 26) u27 27) u32 32)⟩,⟨Z1841,(R Z3078 u64 64),(R (R Z5374 u20 20) u32 32),Z1841⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u104 Z1980 104),(R Z3179 u64 64),(R Z5756 u32 32)⟩,⟨(R u104 Z388 104),(R u43 Z2247 43),Z3707,(R (R Z6747 u64 64) u128 128)⟩,⟨(R (R Z960 u20 20) u27 27),(R u113 Z2507 113),(R (R Z4124 u78 78) u79 79),(R (R Z960 u20 20) u27 27)⟩,⟨(R u93 (R Z1515 u89 89) 93),(R Z2834 u120 120),(R (R Z4937 u20 20) u22 22),(R u93 (R Z1515 u89 89) 93)⟩⟩,⟨⟨(R u65 Z67 65),(R u104 Z2082 104),(R Z3260 u128 128),(R Z5777 u32 32)⟩,⟨(R u43 Z519 43),(R u45 Z2300 45),Z3763,(R Z7185 u16 16)⟩,⟨(R Z1091 u87 87),(R u113 Z2551 113),(R Z4244 u79 79),(R Z1091 u87 87)⟩,⟨(R u91 Z1605 91),Z2960,(R (R Z5148 u32 32) u78 78),(R u91 Z1605 91)⟩⟩,⟨⟨Z178,Z2177,Z3462,Z6016⟩,⟨Z616,(R u45 Z2332 45),Z3860,(R (R (R Z7396 u16 16) u64 64) u128 128)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),Z2662,(R Z4572 u32 32),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z1778,(R u107 Z3028 107),(R (R Z5272 u32 32) u79 79),Z1778⟩⟩,⟨⟨Z285,(R u107 Z2226 107),Z3613,(R (R Z6348 u64 64) u128 128)⟩,⟨Z823,(R u45 (R u43 Z2394 43) 45),(R (R Z3980 u8 8) u78 78),Z823⟩,⟨(R u91 (R u90 Z1443 90) 91),Z2769,(R (R Z4741 u8 8) u32 32),(R u91 (R u90 Z1443 90) 91)⟩,⟨(R Z1863 u40 40),Z3102,(R (R Z5379 u20 20) u32 32),(R Z1863 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1994,(R Z3205 u128 128),(R Z5761 u32 32)⟩,⟨(R Z400 u88 88),(R u43 Z2251 43),Z3713,(R (R Z6882 u64 64) u128 128)⟩,⟨(R Z985 u87 87),(R u113 Z2513 113),(R Z4166 u78 78),(R Z985 u87 87)⟩,⟨(R (R (R (R Z1541 u22 22) u26 26) u29 29) u32 32),(R (R Z2838 u87 87) u120 120),(R Z5013 u32 32),(R (R (R (R Z1541 u22 22) u26 26) u29 29) u32 32)⟩⟩,⟨⟨(R u65 Z71 65),(R u104 Z2090 104),Z3322,(R Z5782 u32 32)⟩,⟨(R u107 (R u91 Z548 91) 107),(R u45 Z2311 45),Z3771,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z1138,(R u113 Z2556 113),(R Z4304 u20 20),Z1138⟩,⟨(R Z1674 u128 128),Z2984,(R (R Z5152 u32 32) u78 78),(R Z1674 u128 128)⟩⟩,⟨⟨Z186,Z2202,Z3467,Z6092⟩,⟨(R u109 (R u93 Z664 93) 109),(R u45 Z2336 45),Z3868,(R (R Z7775 u64 64) u128 128)⟩,⟨(R u90 (R Z1354 u89 89) 90),(R Z2676 u120 120),Z4612,(R u90 (R Z1354 u89 89) 90)⟩,⟨Z1782,(R u107 (R u91 Z3041 91) 107),(R Z5286 u79 79),Z1782⟩⟩,⟨⟨(R u23 Z314 23),(R u107 Z2230 107),Z3652,(R (R Z6598 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 (R u107 Z2420 107) 109),(R (R Z4011 u8 8) u32 32),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u91 Z1447 91),(R Z2781 u120 120),(R (R (R Z4789 u8 8) u20 20) u32 32),(R u91 Z1447 91)⟩,⟨Z1879,(R u45 Z3108 45),(R Z5402 u20 20),Z1879⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2021 u40 40),Z3209,(R Z5767 u32 32)⟩,⟨Z466,(R u107 Z2271 107),Z3733,(R Z7064 u16 16)⟩,⟨Z1030,(R u113 Z2521 113),(R Z4184 u78 78),Z1030⟩,⟨(R u93 (R u90 Z1552 90) 93),(R u56 (R u24 Z2847 24) 56),(R Z5018 u32 32),(R u93 (R u90 Z1552 90) 93)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u104 Z2101 104) u120 120),Z3352,Z5823⟩,⟨(R Z587 u16 16),(R u109 Z2317 109),Z3828,(R Z7380 u16 16)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u113 Z2602 113),(R Z4554 u32 32),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z2989,(R Z5166 u78 78),(R u113 (R u65 Z1720 65) 113)⟩⟩,⟨⟨(R u65 Z221 65),(R u43 Z2212 43),Z3493,(R Z6128 u89 89)⟩,⟨(R Z694 u16 16),(R u109 Z2356 109),Z3880,(R (R Z7795 u64 64) u128 128)⟩,⟨(R u90 (R Z1358 u89 89) 90),(R u113 Z2708 113),Z4676,(R u90 (R Z1358 u89 89) 90)⟩,⟨(R u43 Z1793 43),Z3056,(R (R Z5324 u20 20) u22 22),(R u43 Z1793 43)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R u107 Z2237 107),Z3672,Z6676⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z2458 u16 16) u64 64),(R Z4048 u8 8),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 Z1452 90),Z2787,(R (R Z4861 u8 8) u32 32),(R u90 Z1452 90)⟩,⟨(R u45 Z1892 45),(R u109 Z3137 109),(R (R Z5467 u22 22) u32 32),(R u45 Z1892 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1962,(R u109 (R u93 Z3151 93) 109),(R Z5753 u32 32)⟩,⟨Z380,(R u43 Z2244 43),Z3684,(R (R Z6697 u64 64) u128 128)⟩,⟨(R u90 Z920 90),(R Z2484 u128 128),Z4104,(R u90 Z920 90)⟩,⟨Z1459,(R u56 (R u23 Z2797 23) 56),(R (R Z4867 u8 8) u32 32),Z1459⟩⟩,⟨⟨(R u65 Z63 65),(R u104 Z2077 104),(R Z3236 u64 64),(R Z5773 u32 32)⟩,⟨(R u90 Z505 90),(R u107 Z2277 107),Z3760,(R (R Z7166 u64 64) u128 128)⟩,⟨(R Z1041 u88 88),(R u49 Z2531 49),(R Z4224 u79 79),(R Z1041 u88 88)⟩,⟨(R u23 Z1592 23),Z2946,(R (R (R Z5073 u20 20) u22 22) u78 78),(R u23 Z1592 23)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u109 (R u107 Z2141 107) 109),Z3452,(R Z5968 u16 16)⟩,⟨Z613,(R u109 Z2328 109),Z3855,(R Z7392 u16 16)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z2628,(R Z4560 u32 32),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z1754,Z2999,(R (R Z5269 u32 32) u79 79),Z1754⟩⟩,⟨⟨Z256,(R u43 Z2223 43),Z3599,(R Z6244 u16 16)⟩,⟨Z820,(R u109 Z2363 109),Z3885,(R (R Z7847 u64 64) u128 128)⟩,⟨(R u91 (R u90 Z1440 90) 91),(R u56 Z2737 56),Z4708,(R u91 (R u90 Z1440 90) 91)⟩,⟨Z1853,(R Z3099 u128 128),(R (R Z5375 u20 20) u32 32),Z1853⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u104 Z1981 104),(R Z3181 u64 64),(R Z5758 u32 32)⟩,⟨(R u104 Z392 104),(R u43 Z2248 43),Z3708,(R Z6776 u16 16)⟩,⟨(R u91 Z970 91),(R u113 Z2508 113),(R (R Z4152 u32 32) u78 78),(R u91 Z970 91)⟩,⟨(R u93 (R Z1517 u89 89) 93),(R (R Z2835 u87 87) u120 120),(R (R Z4942 u20 20) u32 32),(R u93 (R Z1517 u89 89) 93)⟩⟩,⟨⟨(R u65 Z68 65),(R u104 Z2084 104),(R Z3261 u128 128),(R Z5778 u32 32)⟩,⟨(R u43 Z525 43),(R u45 Z2307 45),Z3764,(R (R Z7286 u64 64) u128 128)⟩,⟨Z1127,(R u113 Z2552 113),(R Z4248 u79 79),Z1127⟩,⟨(R u93 (R u91 Z1611 91) 93),(R u90 Z2976 90),(R (R Z5149 u32 32) u78 78),(R u93 (R u91 Z1611 91) 93)⟩⟩,⟨⟨Z181,Z2178,Z3463,Z6020⟩,⟨Z617,(R u45 Z2333 45),Z3861,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨(R u90 Z1348 90),Z2669,(R Z4580 u32 32),(R u90 Z1348 90)⟩,⟨Z1779,(R u107 Z3031 107),(R (R Z5274 u32 32) u79 79),Z1779⟩⟩,⟨⟨Z289,(R u107 Z2227 107),Z3620,Z6352⟩,⟨(R (R Z826 u78 78) u79 79),(R u45 (R u43 Z2395 43) 45),(R (R Z3984 u8 8) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨(R u91 Z1444 91),Z2777,(R (R (R Z4758 u8 8) u32 32) u78 78),(R u91 Z1444 91)⟩,⟨(R u104 Z1864 104),(R Z3103 u128 128),(R (R Z5380 u20 20) u32 32),(R u104 Z1864 104)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2017 u40 40),(R Z3206 u128 128),(R Z5762 u32 32)⟩,⟨(R u65 Z437 65),(R u43 Z2252 43),Z3716,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨Z1018,(R u113 Z2515 113),(R Z4168 u78 78),Z1018⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z2839 u87 87),(R Z5014 u32 32),(R u93 (R u90 Z1546 90) 93)⟩⟩,⟨⟨(R u1 Z89 1),(R u104 Z2093 104),Z3325,(R Z5786 u32 32)⟩,⟨(R u107 (R u91 Z554 91) 107),(R u45 Z2312 45),Z3773,(R (R (R Z7361 u16 16) u64 64) u128 128)⟩,⟨(R Z1142 u88 88),(R u113 Z2557 113),(R (R Z4329 u22 22) u32 32),(R Z1142 u88 88)⟩,⟨(R (R Z1677 u88 88) u128 128),(R u90 Z2985 90),(R (R Z5154 u32 32) u78 78),(R (R Z1677 u88 88) u128 128)⟩⟩,⟨⟨Z187,Z2203,Z3488,(R (R Z6100 u64 64) u128 128)⟩,⟨Z679,(R u45 Z2337 45),Z3874,(R (R Z7781 u64 64) u128 128)⟩,⟨(R u90 (R Z1355 u89 89) 90),(R Z2677 u120 120),Z4620,(R u90 (R Z1355 u89 89) 90)⟩,⟨Z1784,(R u107 (R u91 Z3044 91) 107),(R (R (R Z5317 u20 20) u22 22) u32 32),Z1784⟩⟩,⟨⟨Z315,(R u107 Z2234 107),Z3653,(R (R Z6600 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2435,(R (R Z4012 u8 8) u32 32),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 Z1448 91),(R Z2783 u120 120),(R (R (R Z4803 u8 8) u22 22) u32 32),(R u91 Z1448 91)⟩,⟨(R u104 Z1882 104),(R u45 Z3117 45),(R (R Z5464 u22 22) u32 32),(R u104 Z1882 104)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2022,(R Z3210 u128 128),(R Z5768 u32 32)⟩,⟨Z472,(R u107 Z2272 107),Z3735,(R Z7065 u16 16)⟩,⟨Z1031,(R u49 Z2526 49),(R Z4188 u78 78),Z1031⟩,⟨(R u93 Z1554 93),(R u56 (R u24 Z2853 24) 56),(R Z5019 u32 32),(R u93 Z1554 93)⟩⟩,⟨⟨(R u65 Z126 65),(R u45 (R u43 Z2103 43) 45),Z3359,Z5825⟩,⟨(R Z588 u16 16),(R u109 Z2320 109),Z3829,(R (R (R Z7382 u16 16) u64 64) u128 128)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u113 Z2605 113),(R Z4555 u32 32),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R u90 Z2990 90),(R (R (R Z5193 u20 20) u22 22) u79 79),(R u113 (R u65 Z1723 65) 113)⟩⟩,⟨⟨(R u65 Z226 65),(R u43 Z2213 43),Z3498,Z6160⟩,⟨(R Z746 u16 16),(R u109 Z2357 109),Z3881,(R (R Z7826 u64 64) u128 128)⟩,⟨(R u91 (R Z1409 u89 89) 91),(R u113 Z2714 113),Z4684,(R u91 (R Z1409 u89 89) 91)⟩,⟨(R u107 Z1815 107),(R Z3073 u64 64),(R (R Z5325 u20 20) u22 22),(R u107 Z1815 107)⟩⟩,⟨⟨(R Z348 u79 79),(R u107 Z2239 107),Z3675,Z6678⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4052 u78 78),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1453 90),(R u56 Z2790 56),(R (R Z4862 u8 8) u32 32),(R u90 Z1453 90)⟩,⟨(R u45 Z1899 45),(R u109 Z3139 109),(R (R Z5468 u22 22) u32 32),(R u45 Z1899 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1964 u40 40),Z3158,(R Z5754 u32 32)⟩,⟨Z381,(R u43 Z2245 43),Z3686,(R (R Z6700 u64 64) u128 128)⟩,⟨(R u90 Z926 90),(R u49 Z2505 49),Z4112,(R u90 Z926 90)⟩,⟨(R u93 (R Z1513 u89 89) 93),(R u23 Z2805 23),(R (R Z4911 u32 32) u78 78),(R u93 (R Z1513 u89 89) 93)⟩⟩,⟨⟨(R u65 Z64 65),(R u104 Z2079 104),Z3237,(R Z5774 u32 32)⟩,⟨(R Z507 u78 78),(R u107 Z2278 107),Z3761,(R (R Z7169 u64 64) u128 128)⟩,⟨(R u93 Z1076 93),(R u49 Z2532 49),(R Z4232 u79 79),(R u93 Z1076 93)⟩,⟨(R u93 (R u91 Z1599 91) 93),Z2949,(R (R (R Z5078 u20 20) u32 32) u78 78),(R u93 (R u91 Z1599 91) 93)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z2155,Z3454,Z5976⟩,⟨Z614,(R u45 Z2330 45),Z3858,(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u56 Z2640 56),(R Z4564 u32 32),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z1768,(R u43 Z3005 43),(R (R Z5270 u32 32) u79 79),Z1768⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R u43 Z2224 43),Z3601,(R (R (R Z6289 u16 16) u64 64) u128 128)⟩,⟨Z821,(R u45 (R u43 Z2383 43) 45),Z3886,(R (R Z7848 u64 64) u128 128)⟩,⟨(R u91 (R u90 Z1441 90) 91),(R u56 Z2748 56),Z4728,(R u91 (R u90 Z1441 90) 91)⟩,⟨(R Z1858 u40 40),(R Z3100 u128 128),(R (R Z5376 u20 20) u32 32),(R Z1858 u40 40)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u104 Z1982 104),(R Z3182 u64 64),(R Z5759 u32 32)⟩,⟨(R u104 Z394 104),(R u43 Z2249 43),Z3710,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u91 Z971 91),(R u113 Z2509 113),(R Z4156 u78 78),(R u91 Z971 91)⟩,⟨Z1519,(R (R Z2836 u87 87) u120 120),(R (R Z4956 u22 22) u32 32),Z1519⟩⟩,⟨⟨(R u65 Z69 65),(R u104 Z2086 104),(R Z3262 u128 128),(R Z5780 u32 32)⟩,⟨(R u43 Z530 43),(R u45 Z2309 45),Z3765,(R (R Z7289 u64 64) u128 128)⟩,⟨Z1128,(R u113 Z2553 113),(R Z4252 u79 79),Z1128⟩,⟨(R Z1672 u88 88),Z2978,(R (R Z5150 u32 32) u78 78),(R Z1672 u88 88)⟩⟩,⟨⟨Z184,Z2199,Z3464,Z6032⟩,⟨(R u45 Z622 45),(R u45 Z2334 45),Z3862,(R (R Z7538 u64 64) u128 128)⟩,⟨(R u90 Z1349 90),Z2674,(R Z4584 u32 32),(R u90 Z1349 90)⟩,⟨Z1780,(R u107 Z3033 107),(R (R Z5275 u32 32) u79 79),Z1780⟩⟩,⟨⟨(R Z294 u78 78),(R u107 Z2228 107),Z3637,(R (R Z6400 u64 64) u128 128)⟩,⟨(R (R Z827 u78 78) u79 79),(R u109 (R u107 Z2409 107) 109),(R (R Z4009 u8 8) u32 32),(R (R Z827 u78 78) u79 79)⟩,⟨(R u91 Z1445 91),Z2778,(R (R (R Z4774 u8 8) u32 32) u79 79),(R u91 Z1445 91)⟩,⟨(R u104 Z1875 104),(R Z3104 u128 128),(R (R Z5381 u20 20) u32 32),(R u104 Z1875 104)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2018 u40 40),(R Z3207 u128 128),(R Z5763 u32 32)⟩,⟨(R Z455 u89 89),(R u107 Z2269 107),Z3719,(R (R Z7008 u64 64) u128 128)⟩,⟨Z1019,(R u113 Z2516 113),(R Z4172 u78 78),Z1019⟩,⟨(R u93 Z1549 93),(R u56 Z2841 56),(R Z5015 u32 32),(R u93 Z1549 93)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u104 Z2096 104) u120 120),Z3337,(R Z5787 u32 32)⟩,⟨(R u107 (R u91 Z558 91) 107),(R u109 Z2313 109),Z3823,(R (R (R Z7369 u16 16) u64 64) u128 128)⟩,⟨(R Z1143 u88 88),(R u113 Z2558 113),(R (R Z4331 u22 22) u32 32),(R Z1143 u88 88)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u90 Z2987 90),(R (R Z5155 u32 32) u78 78),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨Z188,Z2204,Z3489,Z6116⟩,⟨Z688,(R u45 Z2338 45),Z3875,(R (R Z7790 u64 64) u128 128)⟩,⟨(R u90 (R Z1356 u89 89) 90),(R Z2679 u120 120),Z4640,(R u90 (R Z1356 u89 89) 90)⟩,⟨(R u43 Z1789 43),(R u107 (R u91 Z3045 91) 107),(R (R Z5321 u20 20) u22 22),(R u43 Z1789 43)⟩⟩,⟨⟨(R u23 Z317 23),(R u107 Z2235 107),Z3654,(R (R Z6625 u64 64) u128 128)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z2456 u40 40) u64 64),(R Z4040 u8 8),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 Z1449 91),(R Z2784 u120 120),(R (R Z4859 u8 8) u32 32),(R u91 Z1449 91)⟩,⟨Z1887,(R u45 Z3119 45),(R (R Z5465 u22 22) u32 32),Z1887⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u104 Z2026 104),(R Z3232 u64 64),(R Z5769 u32 32)⟩,⟨(R u90 Z488 90),(R u107 Z2274 107),Z3756,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R Z1036 u88 88),(R u49 Z2528 49),(R (R Z4192 u20 20) u79 79),(R Z1036 u88 88)⟩,⟨(R u90 Z1558 90),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z5020 u32 32),(R u90 Z1558 90)⟩⟩,⟨⟨(R u65 Z128 65),(R u109 (R u107 Z2129 107) 109),Z3373,Z5827⟩,⟨Z604,(R u109 Z2321 109),Z3830,(R Z7388 u16 16)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u113 Z2614 113),(R Z4556 u32 32),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z1731,(R u90 Z2991 90),(R (R (R Z5198 u20 20) u32 32) u79 79),Z1731⟩⟩,⟨⟨(R u65 Z232 65),(R u43 Z2214 43),Z3553,(R (R Z6168 u64 64) u128 128)⟩,⟨(R Z747 u16 16),(R u109 Z2358 109),Z3882,(R (R Z7829 u64 64) u128 128)⟩,⟨(R u91 (R Z1410 u89 89) 91),(R u113 Z2720 113),Z4692,(R u91 (R Z1410 u89 89) 91)⟩,⟨(R u107 Z1818 107),(R Z3074 u64 64),(R (R Z5326 u20 20) u22 22),(R u107 Z1818 107)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R u107 Z2240 107),Z3680,Z6680⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z4056 u79 79),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R u90 Z1454 90),(R u56 Z2793 56),(R (R Z4863 u8 8) u32 32),(R u90 Z1454 90)⟩,⟨Z1939,(R u109 (R u93 Z3141 93) 109),(R (R Z5470 u22 22) u32 32),Z1939⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13338 ok13338)
