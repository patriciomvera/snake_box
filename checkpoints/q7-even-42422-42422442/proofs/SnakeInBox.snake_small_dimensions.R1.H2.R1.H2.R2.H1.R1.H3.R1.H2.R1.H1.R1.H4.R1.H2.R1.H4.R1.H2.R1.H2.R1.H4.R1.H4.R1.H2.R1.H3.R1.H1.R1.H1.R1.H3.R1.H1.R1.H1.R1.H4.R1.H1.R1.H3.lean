import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s12572 : Store4 := (node (node (node (node (node (lf 1106053) (lf 44535120437257) (lf 3391773) (lf 738671706507608084)) (node (lf 5435924489) (lf 974871) (lf 15033983072) (lf 5435924489)) (node (lf 123158188531864) (lf 1013431976446263456) (lf 131954281529374) (lf 123158188531864)) (node (lf 64325255864341) (lf 16980484269) (lf 16644636744) (lf 64325255864341))) (node (node (lf 9463472261) (lf 14027415749) (lf 3227973) (lf 12617777212)) (node (lf 810731505810817156) (lf 14564368537) (lf 1080962876816392216) (lf 810731505810817156)) (node (lf 128104447402149) (lf 15638241445) (lf 16644571304) (lf 128104447402149)) (node (lf 1107989974220161174) (lf 132507124957392) (lf 17047617662) (lf 1107989974220161174))) (node (node (lf 4899151881) (lf 131405666967695) (lf 3539297) (lf 103365502009386)) (node (lf 10330573011789929414664) (lf 1728667) (lf 1135043455740772376) (lf 10330573011789929414664)) (node (lf 1062952877763674276) (lf 136904835915977) (lf 16644472884) (lf 1062952877763674276)) (node (lf 8523341855) (lf 16712007896) (lf 1117005970707955784) (lf 8523341855))) (node (node (lf 94567463469188) (lf 16175079633) (lf 3506557) (lf 94567463469188)) (node (lf 10551960965571011592206) (lf 794719) (lf 139650862661660) (lf 10551960965571011592206)) (node (lf 1089971177462849698) (lf 7315742763) (lf 16644489270) (lf 1089971177462849698)) (node (lf 1614019) (lf 2089087) (lf 10738532360) (lf 1614019)))) (node (node (node (lf 1597573) (lf 128106595147973) (lf 3359007) (lf 801722101290909716)) (node (lf 12013707411) (lf 2023647) (lf 16912769148) (lf 12013707411)) (node (lf 1400995) (lf 1925351) (lf 1117009266424315934) (lf 1400995)) (node (lf 103366241173668) (lf 132507192090831) (lf 16644685902) (lf 103366241173668))) (node (node (lf 11074117765) (lf 15906513037) (lf 3359055) (lf 801730897383931940)) (node (lf 954862087250813060) (lf 16711885001) (lf 9297978751853001097240) (lf 954862087250813060)) (node (lf 127554691580068) (lf 7449944167) (lf 12215222326) (lf 127554691580068)) (node (lf 1548349) (lf 68727329169461) (lf 131954818678856) (lf 1548349))) (node (node (lf 110512261243017) (lf 1712209) (lf 3342697) (lf 11945836594)) (node (lf 7969714099905612644488) (lf 6510321749) (lf 12080021532) (lf 7969714099905612644488)) (node (lf 352295) (lf 136904835899561) (lf 131954281709620) (lf 352295)) (node (lf 140200551833759) (lf 16980599027) (lf 1144046260170244168) (lf 140200551833759))) (node (node (lf 647183) (lf 1728707) (lf 3441023) (lf 647183)) (node (lf 105014166282383) (lf 1843423) (lf 98966650126366) (lf 105014166282383)) (node (lf 1482805) (lf 15906726059) (lf 1117015865104793654) (lf 1482805)) (node (lf 14295834821) (lf 140204578889967) (lf 10738565132) (lf 14295834821)))) (node (node (node (lf 1335443) (lf 128107668906181) (lf 3490079) (lf 846758101591228436)) (node (lf 46732801155093) (lf 6510288981) (lf 105563317043224) (lf 46732801155093)) (node (lf 95119098552453) (lf 8929278100447367282850) (lf 12080971828) (lf 95119098552453)) (node (lf 31339772796967) (lf 140203773452495) (lf 16107864148) (lf 31339772796967))) (node (node (lf 13221798021) (lf 1062963874826322060) (lf 3424597) (lf 11006312484)) (node (lf 3691241495) (lf 761883) (lf 116558433779736) (lf 3691241495)) (node (lf 128654404575394) (lf 15638257831) (lf 2031788) (lf 128654404575394)) (node (lf 139101174472877) (lf 16712130791) (lf 1135023667215827028) (lf 139101174472877))) (node (node (lf 1138699) (lf 6510223433) (lf 3342701) (lf 12751192120)) (node (lf 2080612379) (lf 6241820701) (lf 13422362652) (lf 2080612379)) (node (lf 516135) (lf 136904835670185) (lf 1080987067951611956) (lf 516135)) (node (lf 106115691421857) (lf 14020088513050675216444) (lf 1144050659827368032) (lf 106115691421857))) (node (node (lf 86871016292486) (lf 990910679573217476) (lf 10940039198) (lf 86871016292486)) (node (lf 8191210140077751713934) (lf 1843297) (lf 12886196254) (lf 8191210140077751713934)) (node (lf 64325524299827) (lf 139104396091627) (lf 13825998926) (lf 64325524299827)) (node (lf 14295801989) (lf 1148553160883421374) (lf 97865930522636) (lf 14295801989)))) (node (node (node (lf 4630585349) (lf 8560262142083443769480) (lf 3326245) (lf 11141382182)) (node (lf 117110136283283) (lf 5973286937) (lf 864778000074522648) (lf 117110136283283)) (node (lf 127005875314855) (lf 7315693637) (lf 1966248) (lf 127005875314855)) (node (lf 105015642742935) (lf 132507192107217) (lf 138553498501216) (lf 105015642742935))) (node (node (lf 13355786375) (lf 61028331806735) (lf 3375457) (lf 11140530214)) (node (lf 12282159251) (lf 1827037) (lf 138548666662936) (lf 12282159251)) (node (lf 95119232770189) (lf 1908841) (lf 9371765743541136310324) (lf 95119232770189)) (node (lf 1564735) (lf 16712122600) (lf 138554572800124) (lf 1564735))) (node (node (lf 11476787339) (lf 123709085573321) (lf 3219847) (lf 114361826410556)) (node (lf 10478164980977407000588) (lf 16980386013) (lf 2031644) (lf 10478164980977407000588)) (node (lf 909375) (lf 9150666052579047833768) (lf 113261912113206) (lf 909375)) (node (lf 106115624304800) (lf 139105000063164) (lf 14966816828) (lf 106115624304800))) (node (node (lf 1006739465) (lf 974937) (lf 1597632) (lf 1006739465)) (node (lf 123708011454617) (lf 1013431976714764496) (lf 16644292638) (lf 123708011454617)) (node (lf 33538930286613) (lf 16980517101) (lf 2031808) (lf 33538930286613)) (node (lf 15503794375) (lf 3375385) (lf 91268994875406) (lf 15503794375))))) (node (node (node (node (lf 1138821) (lf 57729259970569) (lf 3440925) (lf 738671710534139924)) (node (lf 663565) (lf 1777863) (lf 1966243) (lf 663565)) (node (lf 303139) (lf 843877) (lf 1144019869072605214) (lf 303139)) (node (lf 64324987297813) (lf 1957999) (lf 138551887888456) (lf 64324987297813))) (node (node (lf 10000343173) (lf 15906513093) (lf 3293509) (lf 12751994942)) (node (lf 954846693886673028) (lf 15101272265) (lf 1116991673835356184) (lf 954846693886673028)) (node (lf 128104447402121) (lf 15906676933) (lf 819754099771097140) (lf 128104447402121)) (node (lf 1107986125593821334) (lf 132506990739664) (lf 16913465468) (lf 1107986125593821334))) (node (node (lf 92919001325703) (lf 8781650092566125297862) (lf 3211625) (lf 104465013653546)) (node (lf 10330573028832560988180) (lf 2056395) (lf 136350045290524) (lf 10330573028832560988180)) (node (lf 1062944631225090188) (lf 136904835915945) (lf 138550545711156) (lf 1062944631225090188)) (node (lf 106115691372703) (lf 2056315) (lf 9298086864632337252424) (lf 106115691372703))) (node (node (lf 1171471) (lf 1080987069898670280) (lf 3359103) (lf 1171471)) (node (lf 10551960982613777399830) (lf 778319) (lf 136352864206876) (lf 10551960982613777399830)) (node (lf 8929043885775664726162) (lf 16040960235) (lf 138550679928886) (lf 8929043885775664726162)) (node (lf 1630403) (lf 14093884496544902529118) (lf 103363220307976) (lf 1630403)))) (node (node (node (lf 1138823) (lf 114912455614601) (lf 3408159) (lf 801722105317441556)) (node (lf 1220629) (lf 2023575) (lf 16913031292) (lf 1220629)) (node (lf 1466531) (lf 1990887) (lf 136355549265950) (lf 1466531)) (node (lf 103366241173652) (lf 140203907735783) (lf 138552290541646) (lf 103366241173652))) (node (node (lf 13221601413) (lf 15906414733) (lf 3440975) (lf 801730901410463780)) (node (lf 1237015) (lf 14564270233) (lf 12886147096) (lf 1237015)) (node (lf 127554691580040) (lf 16040927463) (lf 1573036) (lf 127554691580040)) (node (lf 68723570810909) (lf 8523800631) (lf 1008919579114340430) (lf 68723570810909))) (node (node (lf 900803497552822404) (lf 53331750412361) (lf 3195245) (lf 103366038880306)) (node (lf 972865490711134356) (lf 8389402717) (lf 136351521865756) (lf 972865490711134356)) (node (lf 516139) (lf 136905372803273) (lf 1144019870549000244) (lf 516139)) (node (lf 139650863194294) (lf 16980599019) (lf 1135043458961997896) (lf 139650863194294))) (node (node (lf 5301854223) (lf 1728659) (lf 3506559) (lf 5301854223)) (node (lf 8191075032088930599054) (lf 1827023) (lf 1116991674238009374) (lf 8191075032088930599054)) (node (lf 31339638579237) (lf 16040943787) (lf 1135043457754038326) (lf 31339638579237)) (node (lf 15369576645) (lf 140204578824383) (lf 90169349013516) (lf 15369576645)))) (node (node (node (lf 1597587) (lf 128106595131529) (lf 3522847) (lf 103364025614356)) (node (lf 46732801187861) (lf 5973385241) (lf 136349642620952) (lf 46732801187861)) (node (lf 125905692598437) (lf 7315726437) (lf 1573032) (lf 125905692598437)) (node (lf 105015642841255) (lf 1144046262788374758) (lf 16644735060) (lf 105015642841255))) (node (node (lf 9597689991) (lf 1062970472298791052) (lf 3490133) (lf 103365099356196)) (node (lf 10671562903) (lf 1007691) (lf 123155503644696) (lf 10671562903)) (node (lf 1053936882281627786) (lf 16040911015) (lf 100067638165556) (lf 1053936882281627786)) (node (lf 139100905971885) (lf 16712130743) (lf 131956429291616) (lf 139100905971885))) (node (node (lf 2885787659) (lf 14027448521) (lf 3482023) (lf 950328)) (node (lf 10671579283) (lf 8389369885) (lf 14227767324) (lf 10671579283)) (node (lf 319503) (lf 9150666052579048063176) (lf 1144046258828066868) (lf 319503)) (node (lf 106115624304800) (lf 14020088513050138345532) (lf 9372081019704308629600) (lf 106115624304800))) (node (node (lf 113259295359110) (lf 8117540287063797563540) (lf 13087522846) (lf 113259295359110)) (node (lf 106113677910169) (lf 12986944728738600517712) (lf 116558836432926) (lf 106113677910169)) (node (lf 29140480991253) (lf 16980484331) (lf 14228652116) (lf 29140480991253)) (node (lf 8412670170696942895236) (lf 3350935) (lf 9395699724) (lf 8412670170696942895236)))) (node (node (node (lf 2483134469) (lf 1695947) (lf 3350935) (lf 11409817642)) (node (lf 117108257235077) (lf 15101272277) (lf 1116979579207270424) (lf 117108257235077)) (node (lf 1035920284480454790) (lf 7315693605) (lf 2031784) (lf 1035920284480454790)) (node (lf 135802505322663) (lf 132507192074449) (lf 139653010145376) (lf 135802505322663))) (node (node (lf 11208351879) (lf 100948774286038799349235726) (lf 3408225) (lf 103365233573926)) (node (lf 12282224791) (lf 1810635) (lf 139648178307096) (lf 12282224791)) (node (lf 130303739125925) (lf 197919140266084) (lf 12886376500) (lf 130303739125925)) (node (lf 4228309023) (lf 16712122584) (lf 139654084427902) (lf 4228309023))) (node (node (lf 11476885643) (lf 132505178595529) (lf 3391869) (lf 127555966140476)) (node (lf 10478164998020038606868) (lf 1810645) (lf 16912449564) (lf 10478164998020038606868)) (node (lf 909327) (lf 9150666052578913616040) (lf 116560447045686) (lf 909327)) (node (lf 12953567392) (lf 139104999932092) (lf 720652915320127496) (lf 12953567392))) (node (node (lf 122893) (lf 729111) (lf 14228414548) (lf 122893)) (node (lf 105563922088088) (lf 8302034753247350751392) (lf 138549069316126) (lf 105563922088088)) (node (lf 64325524332597) (lf 139104396091565) (lf 16913006716) (lf 64325524332597)) (node (lf 8486430125394151096454) (lf 3408153) (lf 103363622961166) (lf 8486430125394151096454))))) (node (node (node (node (lf 1204357) (lf 99135164195684672269221896) (lf 3490077) (lf 90169885884436)) (node (lf 663561) (lf 2023641) (lf 1966275) (lf 663561)) (node (lf 1351843) (lf 876647) (lf 1080973872335487006) (lf 1351843)) (node (lf 99517816152213) (lf 8523735119) (lf 139651399532616) (lf 99517816152213))) (node (node (lf 11074084997) (lf 14027366541) (lf 3342661) (lf 15973220462)) (node (lf 954862087250813074) (lf 16711950553) (lf 100065759117336) (lf 954862087250813074)) (node (lf 128104447385737) (lf 15906676901) (lf 12081004596) (lf 128104447385737)) (node (lf 1107989974220062870) (lf 16577880243) (lf 17047683198) (lf 1107989974220062870))) (node (node (lf 110512261111943) (lf 8191291231262545068174) (lf 3228009) (lf 11409457194)) (node (lf 84122774184073) (lf 2056347) (lf 1376284) (lf 84122774184073)) (node (lf 1062952877763674252) (lf 136905372803301) (lf 139650057355316) (lf 1062952877763674252)) (node (lf 140200686117047) (lf 8523849851) (lf 136355549610056) (lf 140200686117047))) (node (node (lf 253967) (lf 696403) (lf 3383707) (lf 253967)) (node (lf 10551960982613777399822) (lf 1040479) (lf 131955220398108) (lf 10551960982613777399822)) (node (lf 1089970077883973778) (lf 16846266603) (lf 139650191573046) (lf 1089970077883973778)) (node (lf 1613893) (lf 14093884496544902398014) (lf 720654015100207116) (lf 1613893)))) (node (node (node (lf 1204359) (lf 128107132035269) (lf 3440927) (lf 81371645542420)) (node (lf 29139004497941) (lf 9076798002143725928598) (lf 1135020366734786638) (lf 29139004497941)) (node (lf 1315106069256880132) (lf 1990891) (lf 1135043456143425566) (lf 1315106069256880132)) (node (lf 99517749035156) (lf 140203907735759) (lf 139651802185806) (lf 99517749035156))) (node (node (lf 11074183301) (lf 1062970472298791108) (lf 3457359) (lf 97867541135396)) (node (lf 2080579607) (lf 16711884953) (lf 109961363914776) (lf 2080579607)) (node (lf 127554691563656) (lf 16577798375) (lf 15033794656) (lf 127554691563656)) (node (lf 106115557138605) (lf 16712130803) (lf 131955221332046) (lf 106115557138605))) (node (node (lf 900812293645844612) (lf 5436465225) (lf 3244397) (lf 11946328114)) (node (lf 972861642219094152) (lf 6510321693) (lf 12214255644) (lf 972861642219094152)) (node (lf 352271) (lf 136905372803241) (lf 1117002670830846004) (lf 352271)) (node (lf 1144019871287656606) (lf 17114816755) (lf 136355549659214) (lf 1144019871287656606))) (node (node (lf 113810124955787) (lf 102762089264516544363790356) (lf 1335324) (lf 113810124955787)) (node (lf 8191210140627843104918) (lf 2089183) (lf 100066161770526) (lf 8191210140627843104918)) (node (lf 31339638579221) (lf 1941613) (lf 1144050657008795702) (lf 31339638579221)) (node (lf 125908377215173) (lf 1148555360443678942) (lf 91268860657676) (lf 125908377215173)))) (node (node (node (lf 7158066364012550996100) (lf 128107132035209) (lf 3227941) (lf 9933062164)) (node (lf 99516071190675) (lf 6510288969) (lf 6641539518842936737816) (lf 99516071190675)) (node (lf 8412490009117514285188) (lf 7047258181) (lf 14228455508) (lf 8412490009117514285188)) (node (lf 105015642841239) (lf 1144045712696983758) (lf 16107962464) (lf 105015642841239))) (node (node (lf 10134560903) (lf 1062970472298741900) (lf 3539285) (lf 11006804004)) (node (lf 10268893319) (lf 614427) (lf 16107372568) (lf 10268893319)) (node (lf 128654337392778) (lf 16577781927) (lf 8264961099116549947444) (lf 128654337392778)) (node (lf 138551351550132) (lf 17114783927) (lf 136354475802720) (lf 138551351550132))) (node (node (lf 9597722763) (lf 15101206735) (lf 3252619) (lf 104466221613116)) (node (lf 10671579275) (lf 15101305045) (lf 15033171996) (lf 10671579275)) (node (lf 909351) (lf 8855486620552901755048) (lf 12886392886) (lf 909351)) (node (lf 12953567420) (lf 114852565098911132447113276) (lf 1144052860461236348) (lf 12953567420))) (node (node (lf 113260302033034) (lf 990910679573217428) (lf 1597608) (lf 113260302033034)) (node (lf 123705863954585) (lf 1585320401457348696) (lf 123155906297886) (lf 123705863954585)) (node (lf 64324987412517) (lf 139104396091621) (lf 15033958496) (lf 64324987412517)) (node (lf 5302198343) (lf 3244301) (lf 103363488743436) (lf 5302198343)))) (node (node (node (lf 4630618117) (lf 1925323) (lf 3547567) (lf 11946688562)) (node (lf 117110136316053) (lf 14564368585) (lf 11543969816) (lf 117110136316053)) (node (lf 1035927981061849222) (lf 6778560549) (lf 16912810108) (lf 1035927981061849222)) (node (lf 855784546461073558) (lf 132507124990184) (lf 2031856) (lf 855784546461073558))) (node (node (lf 13356032135) (lf 100949364644900102929465358) (lf 3440993) (lf 104464745218086)) (node (lf 12282159239) (lf 2056413) (lf 1008911879848591384) (lf 12282159239)) (node (lf 103915460010125) (lf 1621353597059760200) (lf 123157382692916) (lf 103915460010125)) (node (lf 8523341879) (lf 136905708339416) (lf 139654621298814) (lf 8523341879))) (node (node (lf 1155085) (lf 132506252353743) (lf 3416479) (lf 129754989428796)) (node (lf 10478164998020038557708) (lf 16980353237) (lf 16107700252) (lf 10478164998020038557708)) (node (lf 7449403407) (lf 1925227) (lf 123157516910646) (lf 7449403407)) (node (lf 12953551008) (lf 1139548160517701820) (lf 720654014831771656) (lf 12953551008))) (node (node (lf 122889) (lf 778263) (lf 14228676692) (lf 122889)) (node (lf 123156108132504) (lf 1013431976714764448) (lf 139648580960286) (lf 123156108132504)) (node (lf 31339638464533) (lf 16175177901) (lf 17047224446) (lf 31339638464533)) (node (lf 1646665) (lf 3424537) (lf 10738630676) (lf 1646665))))) (node (node (node (node (lf 1335429) (lf 99135754527527676485877768) (lf 3522845) (lf 93468420816916)) (node (lf 10403094675) (lf 1777815) (lf 2031811) (lf 10403094675)) (node (lf 1368227) (lf 1892581) (lf 1117005967889383454) (lf 1368227)) (node (lf 846776247694688404) (lf 140203907735787) (lf 116562057658446) (lf 846776247694688404))) (node (node (lf 13221568645) (lf 15906611409) (lf 3424585) (lf 1310836)) (node (lf 954862087049461892) (lf 15101272217) (lf 864791194214252568) (lf 954862087049461892)) (node (lf 92919873962120) (lf 15369543845) (lf 927840490828185652) (lf 92919873962120)) (node (lf 31339772813337) (lf 16846315699) (lf 139654889193596) (lf 31339772813337))) (node (node (lf 92919001325701) (lf 8781650092566125297806) (lf 3309929) (lf 97864319959090)) (node (lf 88520954912905) (lf 9224371956932425629850) (lf 16107536412) (lf 88520954912905)) (node (lf 1062952877763625100) (lf 136904835899593) (lf 954868686199095348) (lf 1062952877763625100)) (node (lf 140200686117023) (lf 17114833147) (lf 1135039060915486792) (lf 140200686117023))) (node (node (lf 5301854223) (lf 1745107) (lf 3408255) (lf 5301854223)) (node (lf 10551960982613777367054) (lf 778271) (lf 138555109113884) (lf 10551960982613777367054)) (node (lf 1089971177395601554) (lf 15906726091) (lf 1144019870683217974) (lf 1089971177395601554)) (node (lf 11953940559313576148996) (lf 14093884494345342271550) (lf 81373255860236) (lf 11953940559313576148996)))) (node (node (node (lf 1204363) (lf 114912455598217) (lf 3473695) (lf 9932570644)) (node (lf 46731190542357) (lf 1777753) (lf 10200776728) (lf 46731190542357)) (node (lf 99517413531813) (lf 1990851) (lf 1409192) (lf 99517413531813)) (node (lf 103366241058964) (lf 140203773485263) (lf 123159530176596) (lf 103366241058964))) (node (node (lf 13221666949) (lf 990906280788394124) (lf 3391829) (lf 90167738564644)) (node (lf 3691192343) (lf 1007709) (lf 113259898847256) (lf 3691192343)) (node (lf 94569476931722) (lf 15638257863) (lf 1966252) (lf 94569476931722)) (node (lf 139101174472885) (lf 17114800375) (lf 1144027567935701070) (lf 139101174472885))) (node (node (lf 7379454317793297612932) (lf 6510223439) (lf 3309933) (lf 12616958008)) (node (lf 972865490711134344) (lf 8389369941) (lf 1572892) (lf 972865490711134344)) (node (lf 909355) (lf 132506789159081) (lf 1117005969365778484) (lf 909355)) (node (lf 139650796011678) (lf 17114816747) (lf 1135039061318139982) (lf 139650796011678))) (node (node (lf 113810124955783) (lf 102762974726248130400632852) (lf 1597468) (lf 113810124955783)) (node (lf 8191210140627843072142) (lf 1826975) (lf 864791194616905758) (lf 8191210140627843072142)) (node (lf 64325255864371) (lf 200118431989860) (lf 13423345736) (lf 64325255864371)) (node (lf 15369674949) (lf 1148555360443547838) (lf 93467883945996) (lf 15369674949)))) (node (node (node (lf 2483101701) (lf 8560262142083443769540) (lf 3309861) (lf 11007164452)) (node (lf 117108257235091) (lf 6510288921) (lf 86871619387416) (lf 117108257235091)) (node (lf 8412526037914533249156) (lf 7047258149) (lf 15033761888) (lf 8412526037914533249156)) (node (lf 135802505322675) (lf 132507192107241) (lf 16644833376) (lf 135802505322675))) (node (node (lf 11208302727) (lf 1695823) (lf 3318163) (lf 93469628776486)) (node (lf 12282175639) (lf 1007643) (lf 16644243480) (lf 12282175639)) (node (lf 103915460059301) (lf 15503777959) (lf 1116992775226048564) (lf 103915460059301)) (node (lf 138551150149804) (lf 136905708339416) (lf 1144037463540351072) (lf 138551150149804))) (node (node (lf 11476770955) (lf 16174948559) (lf 3449251) (lf 107764756545596)) (node (lf 10478020865789331144716) (lf 1843421) (lf 1966108) (lf 10478020865789331144716)) (node (lf 516111) (lf 9150634525732254580904) (lf 109963377180726) (lf 516111)) (node (lf 106115624304800) (lf 139105000063196) (lf 14161510460) (lf 106115624304800))) (node (node (lf 113260302033030) (lf 972894631594852500) (lf 1573027) (lf 113260302033030)) (node (lf 123708011454623) (lf 1585320401457348688) (lf 16107421726) (lf 123708011454623)) (node (lf 64324987412501) (lf 16175177957) (lf 1966272) (lf 64324987412501)) (node (lf 13893181639) (lf 3293453) (lf 10738581518) (lf 13893181639)))) (node (node (node (lf 4630814725) (lf 15772278987) (lf 3195205) (lf 1310776)) (node (lf 117110136283269) (lf 16711885013) (lf 98966247473176) (lf 117110136283269)) (node (lf 92919941079177) (lf 15638241477) (lf 17047027838) (lf 92919941079177)) (node (lf 1107989974220161190) (lf 132507124990160) (lf 16913399932) (lf 1107989974220161190))) (node (node (lf 1122313) (lf 100949364644900102929432590) (lf 3514795) (lf 11408965674)) (node (lf 1253401) (lf 1810587) (lf 1144019868669952024) (lf 1253401)) (node (lf 130304812884133) (lf 136905372803303) (lf 16107601972) (lf 130304812884133)) (node (lf 69823216672799) (lf 136905708339416) (lf 1144052856703139964) (lf 69823216672799))) (node (node (lf 1206980094170578948) (lf 15101206729) (lf 3441021) (lf 130854501072956)) (node (lf 1302559) (lf 2072797) (lf 16644571164) (lf 1302559)) (node (lf 819754100241744018) (lf 7449976939) (lf 16107618358) (lf 819754100241744018)) (node (lf 565315) (lf 139104060407996) (lf 81372987424776) (lf 565315))) (node (node (lf 106505) (lf 974919) (lf 15033720928) (lf 106505)) (node (lf 123158188531870) (lf 1013431976714698912) (lf 927847086958428190) (lf 123158188531870)) (node (lf 64325255864357) (lf 16980484325) (lf 16107765832) (lf 64325255864357)) (node (lf 57729796874309) (lf 3375389) (lf 6567779561946705330196) (lf 57729796874309))))))
set_option maxRecDepth 524288 in
private def p12572 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x38237ac67308760bd2379c26d0ce610ec14e46cf878a0b921e8c2af07a100fe01f80c08ceb0a7433a82648d9b0ccc08e46cb876a0fba217c42f01811a9616a829b05f106160c2812103451a76200826e85e70b34179421783ee085a344c2d505f919a621e82f288b3008c0138272889700e414642e383de1af205cc0b9002908ee171823a81a702ec06942e185c21b2a173c2e70d111126168869c87cb0b24352426f85a61b3a0f3c2e10d99043618e810c81cb0b9c07241df83be079a132c26504dd0bde17082f685cb0b941f240e185ce03821f1c2e507c508fe171823e847b0b8c11e441f88b2107a212c4590895106e20d844887cf106c21240e385ce038a179c297053b0b841794271853a0b6c138436585ca0f9a0afc10b02bd0cde08383648213042419b435b82120d6a333c10b0cd10fb60848666822f041408b41f383c207ca08ac10502290476083811c825f042409742ff85d20bfa17ec2e905f90bee17482fa85f30ba417c411b820e046a139c26704e509de133827686030ba418041fb83c607ea09ac109026904c60848130848f0bac123424385d6090a176c2ed07d90596085816482cf042c0b34161821605820b1c10b02c51bc605b846a81d70bbc07540ed85de03b21f7c2ed07dd0fc617683f084bf0a8c12f468d878e1a3236ec1c50db919b6151866c8ddf0f3415ac699077103c617780f083f307e4146423b81c20ad411d46ed843608ca375c1bd033d119605d81a088430ea4232425f85d20b5c12f82fa87bf0dbc1ef842087170ea41c546c781a21b1a232c26505a606ac23246d185d21b42353c32106a911961e880930d4d1146170845083db07b4188440988ca102436b438b85a606ac1c542f585c20bd2374c0d10dad115e17380ad01c5109e1d7846287930f2c1e48310883b115c2134407883a101a349c2e90d251b9e1bc83d888c70ab41dd427988c609ec13c841084db099413646e585d203ec17e46a9853e1aa2371c10503110e2e049838a8dc30ebc1dd46db8126036a0c5c1890db6062a209c2cd01a20b9c2094133821204ca331c2e7037e198a36dc02d02291b5e17386d68853119421446af85b21a8617480f50d410abe15b82af01b51aa613386a884e3099c1384691850e1a4219fc3b1067e0eda230c2df07ad0dc61ec837107750dd614986da86e30dd41b886c8887f023c06d427584ce09d2208c2e50821067e17082cb078a1aba0cec19d0516067a202c405087e1182208c41101c51b761da82ed0db91b7e17486a08d57090403a46a1854e0bf215cc2bf05721a82229c2b70d5510b6229842c8dbb0f1c1f746d981a20b9c36c46db811e030a363c2e7037e1b1a36cc2cd05ea10e423284090daf06ec33146d5835e0772357c3e50d5e0bd213ac09d04e91b4e19883548da30b5c13082f88d9f02340d580da8d03010406040ef86e20f2c1eb40d385de070c069803301dd034e17781c30d6a1a0406980148d8f0f1436386628d9b0a5412882f28d530b7413a4451859a1aa2220c26708a1104e35480ad0882038c20e84128d970b3414b86a9018610f41fec45707f91b261d883ad06211b1e1bf86aa8d8b0bb40e380ed058a0fba35bc6b708111b0e1e783cd06211b0613382db04e91afe133827484e307a413846bd84ce09c20afc08902bd1aee06d83fb88020fea344c0d1015a1a2407143f987f2030a34cc3450d31039e173806501cd1a76047838b84ca1a721c3c38707160c4235cc2ad0195118e17284628d6f119421c46b585de070c350c0bb01d9118e17a843908ca102423186a08d2f0ab434b445d85d21172351c29304ca1a8a359c2a90d630d2c1df46af88721ab623284628d570b941d581bf07c91aa614b82f488bb0a7c16a82fc88b7117422d46a788be10c41374433886610fc23083d08d370ab434d443188ae10c2352c265052209bc33a86648d4709bc061842f885e11741fd46a181c60a041f2469f885e1174205469d84de10c422b840301b51a6e07980b301951a661d782ed067e0c441e7838707d91a5e05b80ca8d2b0ecc1dd440188ba1002349c2d905f91a4614583ba8d1f02dc1da81a08d1b0bb41d783ee8d170f141e8468981b61a1e204846507fd19e617486788d0b0ebc341c29f07751a0606a80ec821b007c086433780ae04ca19ac337066a0a3222ac32b0725114616a8274886f0ecc1a8c2a906a20ef2211c43708450c360858309061a04740068166888b042c005800f023a0c2c0b343c1853a0a321dcc3b9050a0f021f9c45508890f6e16f83da87bf115422643d987b20af41ef4367807a0a321b2c03b02350c9e1f98450806304140188327022d0aee1b28367058d08d60f08031064e07ca118c235057608c21fbc43707ed19fe1fa867d88aa108233dc44d082b115420a413386d604ca33cc2d505360bea1b4c465081101de18f835280eb01d4005807686b701641b4813486b30d6c18383588cef0ba4133829b0519091617482a505f90846174825504360912104c21104120a3233ac43b0ce7117421746718802117421d427d850209f41f2466f83ee0ba412c82448cdb0ba412f82d705f119ae10d822c8cd30e9c0b2466786d604d21fcc40908ca0fe2235c2ad019d10461f2837f882210fc235437386e60dfc188466585c20a4416482f48cc702c407141638112058a330c1030219) (q (ReplayFast.packedGroup 6 0x1bdc17b478b804a1e261908116861f09ac13380a685170c3c0048165014e0a2c0d040c98542026c064413580b204d238ac00300e509d61508274847b10a4356823c84e70ec41d68273062118061c68714809f00dc08f804e82ef18040bb862e8e470cd43914787811a0b9a3c2c6150ca605f431a42b3810e028211ec23f047a09fc159476f8406077a361c2cd05e9111604782e6868f02dc1d9876e86830d1c1a086c285970b2c17b42e3853e0b8a186c193088a0c3409a474780221d1a3c1c2cb03cd1e0614f869481cf070407344118752164a15bc0b10821039e1b482b701cd0a8e02c82a2856f019415b477f88a61b4a13ec0910591039e3568369038209f4073477d87620efa369c43905ed1b061a083be87a70f141e94411875610421a2c29f0d8106161d9818907720eec19082870552068c0c286d284e70d141dc41878216061a123c21b048d095e10d8257046507c60f8827288870f9c2b2441f883e110a129c21b04a6090a14ec3e70949092e1da81c507e108161258205053912a604782648867001c00880a0864704ac0c2812681cb070407242cf859e10ca17dc0ad016212a2117c323045d0be603a85f6854700ec038421984aa0bea0f7c1ef0ecd0816102843c8093012410c42598546096417c444185361102219c09108651dee19783528ef300cc0384777821e063a33ac67503111dd602a80708ee702240b2417182e21922022c04b008a04b2365c1c50d9504a6094811d02590f2e0568390878307042cd42eb82820f2c09841f785d607dc1e0404b809604b2386c0410aad012e386804a8ee307140eb4459806e013208ec0370239061e0828186856f0adc07240c988b20322134c001000601c20f1c1e304d20a32145c28505151dbe085810703451c9e1668726885f0a4c21740c3815e030a315c1ad03a90b26164862a8e6b0f8439a471d859a1c72382c1af07b1182e16b860a8c5302cc314412f80b204ba086c2930e09040e081810c8de70a4416486f28eb70a6c3ad4609854e1822362c0f70d891db605b80c48ce3024c338476b81f21a221e0c267078110861c582b7084119c616482910ce110ce1d484328ed3116c345476785360b5435e4765835a07723b1c3af0cf518360f082a10d79180e158860d02d6180a34fc2d10d3d1d861bd81b307b11d7e15686948d3f024c068869e8ebb043c096421784b6085a3adc2d504e51c461a1871088930a4c224427981a209e2014c321005204523acc321024a009408a4757842a01323aac35f06dd1d4e01b811a8ea300dc198811a84f30f1413c474f806e0ccc08d471786660cda33dc2ad077d0c1618d83030cf60dba181c01b0cc1032e181830506dd031615380f9019500d601a80c50e2d1d3614f82dd0d79009e109831f004e07ca2b5c2ad013a1b0214ec29504960a72098c56b02611d2e1a483bc8ad3069c2b447178046013a33ac18f0112059a323c001001a028a315c2910ce918a607980ec8c17095417c460981f21a4a2ffc3db0d1a06c4298434f82d6185a158c2b1069e18ac0c085fe869f05fc0be860a8563191c30481830c510376199871681af035c15880dc84330d3c10c4749874609041ce4747800e028435f47278e4e0bd2331c29b05aa1af433186be8e8b1afc35e80890cc700bc0504365837e0d943314743866a04723a0c05907d91cfe1d5819e8e7b0ea41f246f585921bd21c7c38f03bd0f7616f838107b91c260a0856b828e015c09a45378ad60ea429b46c58e120bf414282870d891c2615f82bd038e1c240e383ee8bcb0b5c2f2473b811e17f239cc0d108ad1a8e04886a2847707d411d44338866099239bc5610e6b06ec0de84fc87f302b41fc84568477010411d432f865e0cb414646a3859e1a8a2f2c26105fd17762f2807f0bb908660fb825b0431030e04680c28e670de433543e781620f9a373c1af0dcd1aee35d80c081530a9436840a587661aca002c0a9000a0292377c52f0dde14c2351c0af07521a8a377c3b9069a143a1bbc3af0dde0fba0f5c1eb06ee08b2398c33102391cbe15286948d3f038c34f82648dc30a9437042e1811a069c17043db878e0f6a396c3c508411cae06886d706d210e422846a3834e1a8a394c1af03a9030e0d380c28e4f114c21c40e78382039a1bfc3690872079a1b2c37f06c91bae1d586ea87cf06ec073439180ce03821c7c3e7083103561c8838f062101b606a806d01d5198e06886628e4b0344071472383f60a32390c0930c2518461d480930356184238fc06501c919c638e867105e9018602a8060819f02dc067424383ee090a1b9c37307920f5a1e8c43b0802116c1e8471d81a2036a145c28b01951c6e1568719869a0efa37ac6f504c90c8e0f9832304651c5e01d811c8cd7095c33546b78d6e0a7238ac3c705db0ebc176471387561b3a388c34906211c3e05980ce8d130a6c344470d806e04a2385c2d704891c0e05680d10e0508ee056806701820ff411d4709851603b2383c34d077110be048842f0e09081620e82048e0b0b3c04883a904c91c0e03280e08e0300cc025442d8096103e00680a087c710b420742b385660f8a229c3690d5a114c331442586be0c4c19e836f084a110a37fc02300951bf600780a088570164099423b881a10ac11d40b9817a02e237dc0ad01a2038237cc2cd05ea034437bc43906d2) (ReplayFast.packedGroup 6 0x5be0b5816f0c69092e002823f0311092615483af0d6106ee07a80b30d710166019824100b101ce18c801d03bd016602c807281e30b6c37640e182421c5a055c5fb00cf054c31d40018002103a001c0030df9018e031857900c611e41e68477056a15da031c24b01560b1418f8063090a120c033859501c213dc15884b5011a16741d783410d0615fc2c883a904a20b22070c59d01c2109c25a40e18b3a0ebc068829707161a0c2c8406780c61b842ce406380c602a403183af04920c7c12580ab079a0af423f84810d3219ec25980670aba06ec27a81c707e20e1c351858f053e0382033c3af09020f3423f86990cf612cc0d5868501e2163c27a83a90791018e12480ab04960c7c03380bf00c5019e15e8067096d0926055824b063e06ac124827d05860af413284b701a21afc04580970e3a0e241ff84090ac10b0e13e80bf05e20b0c2b081c503b603c407e42c3863e0b84125428784e2160213ec6850491099616284b7056213e2124c31f049602ac132827d0492164a13ec24b063e02ac132808d0356092413e84f3015a1c7418883ff03720da41f88629071a161a13ec31f0156092c16981c701e20fc42ad838d0cfe161c1fe824f0cd1092604681ab05a60b0c1e182bd07520434124827c84cb0f0c0d582d305860af414383a901260a4413282c9049310d42188249080e117c06b83d500ba0db41194287879a164c23e847b050e12c218fc5410a7e0bce3838510859f03f42fe40e181aa0eda033c2030b2d018e16184b70b2e023436284f901a202b413783ff08060da41fe80e100c6019c21f85890cde1602125c24b091e109c26c42878d321d8a125c4cf09b2092c37084d4849702ac26c84c90496133435184d3053e11bc23683af079a0f3c1df87110989092e237846d09b2132405586810d0a134426983a904a209f20f5c293059d03c6125838d038a0ed416280bb08ca03c4006866681570f1c05584da81ab0c7c35e40ab850e0f1c2bd80d507d20bcc05586d303d60a5c04683c70372071427d832f034e158a0f5c3c707d503561e381eb0b320fa436982f3011a02ac1e3824b09f6158c0d380d503720fae1f885a287d30f1c2bd82f30d8a1b4c05586a9078e15ec228843d07fa19fc125856285e70f1c25c40ab878e02ac25c8287884e0f1c2d141eb878e15ea055c3c70156166437085a281ab0cbc14c868e81571b4c17980ab078e162c03481ea81570fac1e382c501aa02ac05680f109f5035624683e907d60f341e382c50916122406a828701e2019427d448d852e0fa41f583cd078e0b14245848901aa0a1c07886f909f50a1e14385a30e961472179c063078e07ac1c6859e83d70e0c1e683c705860af407282f30492094412785cf0b8612340f5838685e703941e382f3087210f4244857b0b1610a41fe81f50cfe160c2b186810b451b4e1e3854283cf0b340f346bf85421afa076c0b301ea03b235bc0dd0c7500b601687888d530f1c2cc468f8cda160a330c0050e4105e60bd817907c9111e07480fe82370ccc08d800b80160fb219ec423089e111c065833c883f107c19e423f8112028a0ffc1ff0639015602a8241047d1836168868e85ef0b3417b431d803e0c7223ac29108e912a602c86a884770a6411d4243852612a210fc21f0485013e012804e85c70b6c1714045800201121c7c2cd0c190c7618e838f0205121e18d866083e30b6c0f843d1855a03cc387424d859a0f4211dc24d047509de0f080090026028413b4475811e1bd211ec23d0da5039624384850e0e11d2035c06b01c91a7614f82db0d7918be34e843a8c5302b406883908563071c314417787021c120b9c173056205bc0ba81768c1b1adc39242d985b20a9437241e38766078a301c2d50c1905ce158860302da05cc317471585a2070434741e385d20a940f146e3824a1e2a13cc1c104f10f460d58451011a0f42354c0e90ef11a7e03d85fa8bb701ec2ed4693814e000438a418b8dc6062a344c1270e6204b2170c0af05c11a1e1d987188d0307141da834107dd112607b86888603019437c425d84ba0c0221fc2990d0110ce16b820287f70b4421f436786ce1c8a1e4c0d108910c46068871d0d0e038a15dc1230ea10ace16f873285130fec060402f85ba099c3a686a907721a0c0f0831f005e10cc14483b1075a0acc18883c9057510b6011842c86830ebc1548341077d06ee0dd850c8cff0a5c061450d85a606ac3c3444581a20e2a1fcc2610d490f5e1688444865f03441fc40fb81f61a2215dc2bb07ad006600c832e847f00ec03941f583ea093411f42e5855e0b92284c08b068912a616884a881b30b4404780d8889703dc349441180ca03920cec1b90e3d041e085810703390cbe18a876e80f301e4060432d8a8210442d1420989d614341d4850883f719fc02f40b5816a112a01cc20b007207ea0f9c32d065e08240f9829f06b11a3e14980ad01a2024c3c383f902f61a7a1c4c1c5076a1a3c33383ee84870e2412146db85a21b6a3cac0e900e906861d981a0833f0a5c0cf421985ae08623c9c6970de2008c0534791800a184a3c7c1b103a91e361568370807b00f408d4205852a07d410243f1875e0fc237bc331066d1b7e18f81f28617084c185435782761d62185c31f06ad05961858164840703e436f400f8bc6080c32b400d801a003c03942f781a2))) (q (ReplayFast.packedGroup 6 0x3d429e80c50a8606c40458000818b0b4c0cd808b8116023c22083b480e30314006801501f603d403880bf01be07042cc40df801a005407d80f500e2165a062c00d002a031407a4071818a01c405f81c10152167a038c1a3011a000605f80df0c26000c00080710405068e0d885a281eb151407d800d002a02fc07a81a30382174c006801501f603d41e0850c8347003400a80fb0ba203d607a81a30e5e069a101c0650bf5069e04680bf0baa06c430980030002069c0f9c1b903a9069e04680df0e72102c20080710d3e035a0d1c08d015a0344075826f076a0ffc20182d506d20ff41c8843f034503d607a80bf034e169c0e0c1b103e5069e0d380df039e1cdc32841a7834e15b20d1c58504b2163207dc00d002a068c2ba820301f6151c0e083d68407080c07d80c5017e037c16c87150b61080e29d80fb0e2a164a07dc0bf01be03ea0d1c015017e003406f85b70b7a068c16c85be8347152c07ac0d104de0ffc1b48702818b07042864015802a14b40d180c50ebe005425940c58346005400684b30b3603d4327827d0c9614f40b680c50ab903d6006801501ea166c0d8806d0b31068e00a8596818b0344062845307fe0aba07ac575002b003406f80150dde03d40d881a300ca17ec13280748347182425b40c5837e0ada00ac00d01ea068c10180f90e1600343b580150eda022c1da82d10189005607c83b5002a189c2a180d10db614dc22983fe802b034400a82338d8e14ca062c0d1018a036a101c4b709721b1c15286950949068e07a8433097503d62bc80d3815215da062c0e707fd00561d486db080a0052006c00d01a6031407a853d001a034c06280f509ea003406980c501ea14b40d181c30f1d068e0d880bf034607ce017825e834715a40d141eb829a17ea0d1c1b10c9d03d637781b1034603d414d844b09d103d605f80f483471bbc0d880bf011a068c37780bf0362097c14d844b09f1031629d800d01a615d4062872f0af1068e0178790818b15f42aa81bd011a02fc2aa80af034e0eac06283fd06ea15e4017857281db022c04783450769034e0d1800d01a603b40e541e38c76054c0a481550bf619043a0865e83b30b6c3a241cb8a2e1c1c2ca41a3801a034c076859681eb0ed4002823281db03d407680a909ed03b605f80f708ba03b207ac0f509d6023407a80bf034600141048614834703d41fc850a81eb03dc05f844901db0e2c1da40d3801a15e42ba853b01a603b405485b881db15f41e281eb0ae5034e0da866d0ade02fc02080d3088103ae149842081a710b42f140c5880611a4172400d801a031425980d30a5a06c427a80f303b9034e0068575018b1bbc06286090d5e13c2067c0f703b1031624b84ab0362096a00ac2d30d1500360068015096615d427a80b781e6034a00ac0c5002a02dc39784f8816f03e405b81c3019e180c0f9401589e215e407a80b7054e0ecc00a86970f2609ac04481e303450316255849701ee1ad415f80f7048a12da006c00d018a12cc29e84f50b2e1a6c1e8815f057a0542062c575001b03b40e5800d039e03e40ed400d801a157c062800d01d603e4385854081d703e40de80eb0e16168a075c2d301d61c4c1da846707521da2075c45d0b39031607c870b0b49003605982a701f2080c12e876b057e03ac00680c4839703b424b80f70e1612da076c4ab09e2072c076425f8cc20ed212dc0f70c4108f632f86b70bf5087e16d827484330c4c3aa420b862e0c0a04bc2a1012d07d612d821e83e7004c14541f1860e07ca0f4c3290849078e174825f04320d9a0ddc5dd00fa176a06ac0d506a5027e04f81f082cb0e140fa40c9849e0e1411e409d829a190204dc34b03d2085a04bc09b03e100e638e8311080209ec1d2401581ea02cc16a80c90cf2027413382a505de0ecc0f183470d2e1bc433b8097002a082c1b3803902ca068a04ec09d03750aae13884ac816b0d3416083bc80930aac024406f89d208bc27d406d8d8e157200ac0b305de01b403780b500290b061d88128851b0d2c10b4233811e184a0d9c3ab06c9063616f837281830e041ec40818182020406c40b5846602d201ec28d066a00f2085c1b307b9028e04782d101b6016e06884f880230fb43a0805a800f042c0038011020a028c0c64233858203aa117c0930e7903b635082bf01d901be036806f002907d603481f4830f0ab40c380e506e104a61a6810f025108b60d881dc80c30184117421d811a10fa015c397073e00ac10d821c820f070c0ea402b874608b40158232819f070c08380ce843b08741ca43b781fa1d921bfc37f08210ed62c985910e0e14521d2c43b0d8509e60e1832f03a9066e0e082e683330b3413c4183844a051a069c1c303b5033e07a82a7019e034c011876c82eb06640cd836682a30544324862d02fe19320b7c6170c3a057c31381830bf905460b7863102ea194a0a5c1510c7a052c31b4151829205443214397873e0cac1d1438f800e0044053427384e6118a1c6c6c90775016e02d80ea8717001439d43898eb20ee21c3c363072e11521a0c08f093d0cbe0d886ee8143031c01180a0863f1e14164c2c902fe060430242c98c1e060c31842c58ebe09f2015c02b0dbd075e15881ad03ad0b0e0568297071d0af637183b8856b018c36542b1875e018c1f7427d82c20e94231400d801a1a4a132c2a50c15) (q (ReplayFast.packedGroup 6 0x74410d83ef04d2018c0d68060803b182c141821105ae095417f80f70d4a086c33681ad04d20182007c4b70af20cbc007801d0d4a09842e6401d89b2003c33685c1008215e40d483b5011e007428380f70bca009a00ec0d1015a0072007c00f0d4a09842ce400f89b215e41da866d001e0ed404781a90042009e2fe86470dfe178402085c4804303dc02d83fb07fe0da41e584f8801f023c33681a90bca03dc00f800f004210d420380a28043023c121810d041208ec2e5401f835a1bba00ec29307f6023c144401b81620e4200bc1270232035200ac767025a049c106833100ed003e275854d0476153a005c00b0cbe009c00d400b8016178c00a83990051002e00a801d003e005c32f85e30016196c03f800f0be9005e00b81d4803f17ec0e085fb003a00541b1833302ae05341c9801f0ca9002e00e800b0cbe0084013c01506b60312010c65f02b617ea005c01503aa0e1c0e2800b00e2190200fc641038a002a00ec0ab0c7600540a4835b0c81005e1b183330726071406e401583c600540108027023e178c00e81e3002a197c00b81dd03aa056c00f85fa802f00840f180270242197c00a839d0c9e005c2d981c10bf6056432a830d0c9614ac087854902da00e407a8500804f078c00a811b03c6005432f815b0bf60cdc184813480430054010836b0261008601081e30cbe009c00a865f02b60212010c0150a56051c02b83ed0a56051c0f1865f02b2056c32a85fb00421882013c14702b2056c32a85fb0042077200dc5fb00fa178a00ac1e30066009c00a811f0bc607740ea809d0bf6008412c4015828214bc0f186410066009c00a803503ba075400d81ea806b048c1cd80290bc500ce32081e3004e00cc08f85e30a5602740a285fb002a01540144033828214aa013c64103c6068c38b81ea804300ec0748774803f03a4151401d820a096200dc7490f2900660788234801f0ca42f1822b0cae003c18a841f0031005e00e801f0036005c0108325004a04ec215803280430864320401d8c66008432d801d0cb2009c00d401f8cbe031400e801f006a0e8400d813b098d00d600d81fb002d007e00e8659003618cc00f865b004f020c2fa822b03fe195a00fc01f0bf6032c033401f8cbe037c00f8016803b006c00e8017004a08a42fa82230cae089c013865f073204bc32d8315006a190402981df03fa083c31d81530bf6090438082630d421aaa01ac017003a009c32f801b064a009409d8059006704542fd811f00cd009e00d801d064a005c012814f0c8204ec12e401d8036088c32b825b004e197c00d82290bea088c32b801d002e01ec02f85fb00a601643204027803608a42fa82230cae007400b8103082e0fdc03d805f0bf6014c0cd401f82461bda00dc0370cb203ec00d80170212197432f8037004e0e8c32d80170036007c06f80330cbe009401a40378036005c01b865f041e038431d40378cba005c00d802700a217d403980df004a00dc08f804c80e7005c039817e80a30144084c20f0c760524320810582720422028c65b0cbe037c012865d006e00d608f804d03fa07a2013c01b020a005c1908759024a01440a28035065604bc1b5823103c2009c185829f071900d6028801b002e049419080250bae1764099839f0462009c109835506b207c401a83448267005c00d8125004a0854099863b048a00cc0264133842a1162097c2150405014600d80170eb204e432081250ea208f200dc01b0cb2014407dc0830be90146319802100360e8c32e805101f6050426340fb86d61c2408440518cb60c6c32f8755065211341f9833a8043032c0f1401f8cbe19642fd8247034d006e32e8633003e17d40a3801b004218ec065865b04160c1420b835f06c20fdc32f864100be0144099402180360c6c00b848708320c9c0a4802081970aec00b402180f61d5407d8640803f1974319831b002e089432b801f0042196c2438419064e106c065833a804318cc00f865d0636008431d848708320c9c3aa865f01c308e402c8244804300dc0918020802f005c2f180290452096200bc5e3002e0962042c12f0bf5005e2f180170053021432c40178cba005c2f182250cae0c6407080290cb6003c19e801880531974100865f0052048431d81090473052432040e1844a195c18c80170bc604e4320836101c2196c1ef801881c3005c09c86410bc6080432f80170bc601f407085fa8403089432b83190eaa113433e8155003218ec32d8331024200a409c8641029a08e200bc5e3002e096431982290456196432b82010639005e32e86330636178c00b848708320c9c1b7835d06c204c4320425d822a047c06f425b87ea1054081419b8c82066c310425980fe17d2122c1530bf5080e1cd820281c3038411ec1490c7500860108756843305340a485fb0c76047c38b41fb86ae08f4320407383fa0c6403984230106077c03d844f0cb2014c2fd82190c81077e00e81fb03bd086610a80590cb6086432f423d829218ec0a68331024208e619b85fa8207040c319420f823e1d3a101c32b024a1a9a0e0c15b0cbd069e11c84e483470054320419b8952056432a417f841e195a07dc65f00b217ea07ac0e90c41002e00586cc81bf055431d40c5829e1902045c06500d213fa038c149029a053c11e4015829e197a006c6270c2e05fc30f40018dde01c4006801501f6) (ReplayFast.packedGroup 6 0x39c2214011800e13ec0238011084e0044003875f09fa0ed414880070071010e047840b081a10041fe80808023010c1da82910cca013424f83b50522010c332804d09720ed43328291009a10e41b4829d003e0ed41488665009a0bc400380fd00221dc425d404d887a0ff421d840108720da4068808f015a1bec03c80d88087001c02184e8808f001c27c4043803e0bc400380fd03b901060e281d6807f001c27b4037800e0bc4017403586d2034401a86d70a7100d6393855e805f00141674029805200ba019c1b9082612ec0cc84b8805301343af870508c61d843838095075a059c014402f81fa1b52010c00700dd007600f83da802300dc003c0110af2004400e857d084e001a00ec0110af2004423b83e1004200bc2b98007003a15da017c02f000e0ab400882cd0522199421d8673006a00cc29d809304da079414685768067001c008847707c2008423c8032806b00442b78251005e11dc1f08021000e00d429d80930de607941598576806b11e423b803380f615da017c011059a00d42b84021804200442bc4021802215f40198021000e0ab400880b305de0b3423c857b0a7608bc01a85730ae2099c3c085550dd60a542b7834b03ee085c0fa802f075a07b2019c033002215f2019c0070ad600442bd85730522001c0088032806b01a40644021802215da00ec2dd0e9a03bc0f082728027004c0f0874d014d00460088021000d004601f801d000e0044079822d006a14c4079861f07a209f41c4834f0c3900d6079822d0a490046003801d0082004401a8291052a0a1c1da401181e602cc15683d1067e047430c815502921894008861a806b00d42d140418b3a001c28c8041008e010c05980f3003a0bbc156869b007e057c18787430abe187c30e81910c31010600380f3016611ac2ce403f800e03cc01ec01f03b900be1d881f8805301f41928076803b02dc003c0070af2001c0518577000f001c01481c70562018c00e802f0d9600fa017c0070052071c158854080530104014801d052e001c228843d07fa00f404680c30a5206c42b0802f076a001412f81790c1d00f6003803d05e61502027c37b07b1010613c802980a2020c00385430b460074228843d07fa0a5c06185630176070c0468007014a0ecc0148583034a0ed4002804108ea177c02782c88107014400e800701061694228843b08b6100421c8429059a150404681ab049a0f4c06b832d06da017416d827104ae16040b285888107014400e8451087a0ff414b8007010a151406180eb01061592042c01d08a210f41fe843b08b6100414b82cd010a023406181ab01d60f4c06b83b506da017401482db0d3a09c412b81e50aae1c341028558810b001c179408380520ed2028c01d08a210f41fe8297000e00f4061859f0abe03ac0e180bb0b3a01441da403d800e14fa00ec007003a071c15884b6805302ec0e182ef053e0ecc34380290349007625b84b5007a020c003801d005e12e200ec4bb094a0eac04284390d5a0074367409b859a021421d84010a12036a042c29f0596079c12784ad013612ba041c4b70176070c0038051853e07640d0403d807a0ed414884bb0e5a12e419783d90702127201fc451087a0ff414b80c30ac100f6003849e803b06f425d4007813a001c02887610105001e028803d010a020c003801d053e02d4289401d8aaa02bc228843d07fa0a5c2898573069a043c047803f0259001e01e801d010a020c01e8479000e15f42bd83b308a210f41fe843b0ce610e43568429052e014416682f1011e09b40f286b30ade0df40808165087e15c4140866b0d9e06e415c400783921e04003837681471c1c289409d807a15e2042c03d0955020e01e857680a314ac01ec085007a043c0288082807b00f404287070a61020e0418085007a1c1c2d14085810600f4373851c8107007c04e80a3007a020c01d87070109028e01e80830e0e12da041c01f010602760e381d4810700ec041851f010a00f4228843d083a0ee419c834b0a1e18ac0dc82970dd6067c2ab870d04fe09441034085852e00d601a85a4810700ec25d84a50dd60a4414a82ab096100f6297803d038e18aa03ec01f0ce901ee00f878c80ef007c0c54073803e0002038c01f03a901ae1d6868280cf007c0db4061803e06d202fc16902dd016600f877680af007c0c44055803e0612029c01f031d01360d78186807b013401e4051803e0e04175810a809b05dc297403d8b3e12d401d855f052e1bac2d0403b803e041a01cc4ed0e6a1cfa01bc199092d00d6375856080671d7c3758554804f1c9c2b1401f803e009a014c267053e00f2013c513003e15e41dc8579069a15da010c1c701e6076a007c0210dc2003c2198578804319b4007843305ae1a8415386d10c1600842dd85010b5216b4068816507c601aa010c00f054e1b4421984dc801f003c05484b5001e00843708027006600a416b82a505fa0cbc07b860b015206a402082990abe02bc27b80d101da08ec35d82d30b9d00ce397800e80530b5c15282fd065e03dc054866d03521cbc28285c70b92157c0df82d301da0b9a013c00f0152135a010c0d3001d00763c08572801f0b5c33682f10af2003c12a860b05fe1a941418285051e03dc19783b50422008400e80270926128c24d84450981009e1da81a90002130c27384cb09c602b4020842e8043)))) (q (q (ReplayFast.packedGroup 6 0x7400784b9086e07540dc8739081a0ff40178582803b001402180f7000213ec002800f03aa06e402180f90016000406882fb01c610341fe8021005e1a3a001c0010a86001400e8027000213ec0198005003a005c005800f004207540dc860d00060ed2010c017000212e200ec017001600140008543003a003c0ee80f709f5007600782fb03aa06e4392840d07fa12e4017866d0b95005e21980048017000426d4005800200d426d40018066000400580050536005c3b586d1002b1a943c0810f0536099c17480310cda07bc025801500a61dec05e86fe802f0004005872f000200143b58033001e0754005800385361b4414d827705aa1d1c3528267002e044c0888441000602e4174866d0c16007200bc00f002e008200ec42d0ef605d4095401785aa0a6c138842d002e04b2002c0330002002c002810f001e1d940ea80f90037014c02b824b032e06540c98023064500160058001001e077407c872f076a001400d8540800b001424784c90752024430a400b8002002c00e801180661a94087800f00221d9a010c0110eb50076000800b003300cc087876501f2016432386890cda1bfa005c001001e07740ea80f700161b840e7400b8002003c0ee80f703aa073c000800b00c6003c0ee80f90d4a0b5413382e908821d9c331808704420b1a005c001001e077407c8541076a006c015400986861df2000c05100720004004800b00760082004c00900a200e400080fd008200f4010400980a2002401c8001076600cc38d8594800300640198001021e00e402a801d069a04a43ae8045008e1bfc029401d80a200242ca401980a2002401b800100721d9421380fc8017071c027400180160144004801d0072006402780008033002400e81c70001002e01c80330e0e014400480390066002c07e803f039e018c1d781dd05da0d44026813f027a0ee437181bb00ea090400c8230809b03f430f86170aa205ac02f400b80a2002400e80390066002c02d8009003a0134000405b80720144004803f084e073a01fc04f007d002e000876303ba193c005827d0246031c092864b0c7605cc0c88534807300e4028405581e61d92028c4d700661c1c26c404f8c560ac2019c519006602a428d404d803e0744158404787620aa4360403f807e074a019c0330989010e00781dc807f06a403940398012165a01bc4f500da166a010c009004100d600485988067002428b40318536027a013c00f004d00ae24784cd0d461322013c1c3019d00860008599003b06ac29e401b876a001430840138cda09841be82d70055004611181828013002400d801d00c6004400986cb0ac209c405880650b02094417b401b8022168c00885a50332004a008c01b0022169c010801301a20b340188563004e1dfc0d98295049e0e0c2c182530b1500c6052805080230084004801301a2007401980350356004404d827d0d3a1c1c0188150806b08cc2a240338f020022010c0210b3d00be056821c8043004c0cc85a08027001c27c800905c6001c00e84e9007e004c04b8707058a045c0a8401380120a7c34a8012803b007410f8008803b0bc40038009004200742d182f1000e0024010801d006600bc2b0872b096d00be178800701fa007c3b8802e80670bc40038009004213e400ec2db003a09d41db402180120b6c13a8020805f06642d24021801200843428047096e00a614b80ad0601008600384f705e203f400f803303a500761718781068a1c1c03b806b0132059a00dc6850011004e003849709d20b8427640118c5e1142004c01b00220ed414882cd05ea10e41b48009000e011c02d801280370ed40048291059a0bd421c804701ce1692009c19d0bfd002600982ad076a006c04982f1000e004400e8029005e00841c7800906e100be197801080270ed400d80930025006e017875f05e2001c008801d006a013c1da8291059a0bd401b80d108720da417880070022007401480390c02006a01cc2cd007100de17880070022007401484e8806b00a40d88524805f0bc40038011003a00a41da834100270bc4003801d002200a401740098012004a010c3e50c1e05ec309401d876a00740b4803500421d7c13e80930ce20f940bc8170806b004400e81690042118c16283b907620eb4003815108e211cc190818c80430ed400e809302d200da00ec011076a008401a868d0372010c213801c8087034414880ad0086115a00ec011003a128201ac021076a001c026805505220b3417a84390ebe00d2026c04d000e0bc4034802e8087010c161406985e2001c07e86d50021013601083b50522001c0268055059a0bd4034843880ab1d7c0e78070809b0ed404780210522034416682f508720da420884ba804300441da800705e2008402680bf011e0074017404d802200840038427003a1252010c0070042073c03884e8804300441da8007004202fc04782f101fa1b742fe802f00aa08fc1dc87050e52064c13483870c3217dc0ae862480431d7c24b401180420ed414882cd05ea01340088439045e168c25c842701ce169a010c3b5002205a4010401b8a46006c293406981ce154a028c5a706fe160a008c051076a0a4416682f508720da4008806907ce14ca034c01100a20ed414882cd05ea10e407382b50a8901461da8291059a0bd421c83690022034400f81f30e3d00e617a843906d2) (q (ReplayFast.packedGroup 4 0xc2f0800b00fe17a2005c0210069000e000800b0056000c00680268017009c18f800380420004001800b003e17bc00886e3029217b408f83b90a41004600185f3004e007c2f5817d02d6179c2f88089014217a2001c0010006009c18f802b0019000e00f86e30772000c000852080070174000800b004e000c008861b0056181c0c086448023052408f800b029a052c2fc86190002003c22340038016007c31f8019003600940018117060e05243a986388007047c001400b803a00d2004c0090ebe0ab400f802708c60ee434883ad001600b400a400b804e007c06686e302c205ca004c00b08c60eb4004801107720d2400b40378922001c25e4035801600d400c8027003e05443b983a708c100d618f802680130ab40044033815200c60008578805f137c00385b48057003c06381008033006400540278002007c29d4023800215da010c13d0ddd007609b86ee8037050c377401987021bba00bc0e50319002e0058060802b058c0a84013865e002a008c47700030004377400b8002019a002c0070ae9000e0a48638800300040d880c08003000400280030c56071400583f90025002e01980030002007c3158017000a043c00a801a800700040028019000a0044000c0010a86001402180f7000213ec0058001000a00cc001804301f2) (ReplayFast.packedGroup 3 0xda421c82490f060042016c1cb005200b4383800e804b008c001c3790005002601b8024800300040044037800200da002c0010009011e0008502808b000404540438002159a020c0010b5d00fe00084fe807b00042d5403b800212f201cc001094d00d600084be805f0004255402d80021402015c00109dd009e00084f0804b000424c40218002073200fc0010b6d0076000857c803700042bd40198002138400385b6802f00042674015800200542ba86e10af100560008007099d004e2138030802300042b7400f8002144a006c00101fd002e00085748013001c2d5400387b2004c001800f01fe0404004802e8007))) (q (ReplayFast.packedGroup 2 0x2401e8001008200fc0cc8003003500260048049001d00660098008802b00b401080090026005400f8043008e0a5436c4015802a0062010c02d000a0f840108035005606f40068622806b002c06882cd06fd00260118033000a0024016c033004500260188025003600b425a8039001200ec36386e9006a) (q (ReplayFast.packedGroup 1 0x4c00e4005800a00040054005805200ba000c0310e5e0002001c02d0009000601180330016001c0008237008a003417c40018046005400880330032) (ReplayFast.packedGroup 0 0x2e000400180268003000400580050332009400d4005800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12572 : (runProg 5 (evenMask 217) (s12572,get4 s12572 0) p12572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h29 h60 h64 h72 h78 h87 h92 h93 h102 h122 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u22 := (R u24 (R u23 (R u8 Z1204 8) 23) 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12572 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1850,Z3452,(R Z7192 u92 92)⟩,⟨(R u8 Z366 8),(R u43 Z2224 43),(R (R Z4536 u29 29) u93 93),(R u8 Z366 8)⟩,⟨(R (R Z829 u72 72) u78 78),(R Z2486 u128 128),(R (R Z5273 u32 32) u56 56),(R (R Z829 u72 72) u78 78)⟩,⟨Z1323,(R u102 Z2780 102),(R (R (R Z5722 u29 29) u60 60) u93 93),Z1323⟩⟩,⟨⟨(R u65 Z62 65),(R u102 Z1970 102),Z3635,(R (R (R Z7369 u16 16) u64 64) u128 128)⟩,⟨(R Z506 u78 78),(R u107 Z2272 107),(R Z4987 u56 56),(R Z506 u78 78)⟩,⟨Z1019,(R u113 Z2552 113),(R (R (R Z5379 u20 20) u32 32) u60 60),Z1019⟩,⟨(R Z1409 u92 92),(R (R Z2891 u88 88) u128 128),(R (R (R Z5749 u29 29) u56 56) u93 93),(R Z1409 u92 92)⟩⟩,⟨⟨(R u8 Z159 8),Z2032,Z3764,(R (R Z7604 u64 64) u128 128)⟩,⟨(R Z587 u16 16),(R u109 Z2324 109),(R Z5054 u60 60),(R Z587 u16 16)⟩,⟨(R Z1143 u88 88),Z2662,(R (R (R Z5605 u29 29) u60 60) u93 93),(R Z1143 u88 88)⟩,⟨(R u23 Z1592 23),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z5799 u60 60),(R u23 Z1592 23)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u102 Z2089 102),Z3878,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z746 u16 16),(R u45 (R u43 Z2383 43) 45),(R (R Z5156 u32 32) u78 78),(R Z746 u16 16)⟩,⟨(R Z1302 u93 93),(R u49 Z2688 49),(R (R (R Z5660 u29 29) u60 60) u93 93),(R Z1302 u93 93)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3211,(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1866,Z3460,(R Z7238 u92 92)⟩,⟨(R u65 Z440 65),(R u107 Z2236 107),(R (R Z4546 u29 29) u93 93),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2511 113),(R Z5300 u60 60),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1355 u92 92) u122 122),Z2816,(R (R (R Z5735 u29 29) u60 60) u93 93),(R (R Z1355 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z67 65),(R u102 Z1985 102),Z3680,(R Z7434 u92 92)⟩,⟨(R Z511 u78 78),(R u107 Z2276 107),Z5000,(R Z511 u78 78)⟩,⟨(R (R Z1037 u88 88) u92 92),(R u49 Z2576 49),(R (R (R Z5443 u22 22) u29 29) u93 93),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1519,Z2965,(R (R Z5757 u32 32) u56 56),Z1519⟩⟩,⟨⟨Z187,Z2049,Z3800,(R (R (R Z7696 u64 64) u92 92) u128 128)⟩,⟨Z613,(R u45 Z2330 45),(R (R (R Z5116 u29 29) u78 78) u93 93),Z613⟩,⟨(R u24 (R u23 Z1149 23) 24),Z2669,(R (R Z5613 u32 32) u56 56),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z1617,(R u109 Z3137 109),(R Z5813 u56 56),Z1617⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R u109 (R u107 Z2139 107) 109),Z3883,(R u23 (R u8 Z310 8) 23)⟩,⟨Z758,(R u109 (R u107 Z2409 107) 109),(R (R Z5236 u29 29) u93 93),Z758⟩,⟨Z1307,(R u113 Z2714 113),(R Z5699 u60 60),Z1307⟩,⟨(R u102 Z1768 102),Z3248,(R (R (R Z6931 u16 16) u64 64) u128 128),(R u102 Z1768 102)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1877,Z3465,(R Z7263 u122 122)⟩,⟨Z475,(R u43 Z2243 43),(R (R Z4911 u32 32) u78 78),Z475⟩,⟨Z921,(R u113 Z2521 113),(R (R (R Z5341 u20 20) u29 29) u93 93),Z921⟩,⟨Z1362,Z2830,(R (R (R Z5739 u29 29) u56 56) u93 93),Z1362⟩⟩,⟨⟨(R u65 Z71 65),(R u102 Z1992 102),Z3710,(R (R (R Z7452 u64 64) u92 92) u128 128)⟩,⟨(R u43 Z531 43),(R u45 Z2301 45),(R (R Z5006 u29 29) u93 93),(R u43 Z531 43)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u113 Z2605 113),(R (R (R (R Z5461 u22 22) u29 29) u60 60) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1560,(R u107 Z3033 107),(R Z5777 u32 32),Z1560⟩⟩,⟨⟨Z194,(R u8 Z2067 8),Z3817,(R (R (R Z7747 u64 64) u92 92) u128 128)⟩,⟨(R u45 Z622 45),(R u45 Z2336 45),(R (R (R Z5139 u29 29) u78 78) u93 93),(R u45 Z622 45)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z2674,(R Z5643 u56 56),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z1654,(R Z3181 u64 64),(R Z5867 u60 60),Z1654⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z2202 u122 122),(R (R Z4210 u29 29) u93 93),(R (R Z347 u72 72) u87 87)⟩,⟨Z776,Z2435,(R (R (R Z5258 u29 29) u32 32) u93 93),Z776⟩,⟨Z1314,Z2762,(R (R (R Z5710 u29 29) u32 32) u93 93),Z1314⟩,⟨(R u102 Z1775 102),(R Z3262 u128 128),(R (R Z6991 u64 64) u128 128),(R u102 Z1775 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1888,Z3496,(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨Z495,(R u43 Z2251 43),(R Z4927 u32 32),Z495⟩,⟨Z971,(R u49 Z2528 49),(R (R (R (R Z5369 u20 20) u29 29) u56 56) u93 93),Z971⟩,⟨Z1403,Z2869,(R (R Z5745 u29 29) u93 93),Z1403⟩⟩,⟨⟨(R u65 Z118 65),Z2006,Z3758,(R (R (R Z7530 u64 64) u92 92) u128 128)⟩,⟨(R u107 Z554 107),(R u109 Z2313 109),(R (R Z5010 u29 29) u93 93),(R u107 Z554 107)⟩,⟨Z1127,Z2628,Z5597,Z1127⟩,⟨Z1572,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R Z5784 u32 32) u56 56),Z1572⟩⟩,⟨⟨(R u65 Z232 65),Z2080,Z3868,(R (R Z7786 u64 64) u128 128)⟩,⟨(R Z693 u16 16),(R u109 Z2358 109),(R (R (R (R Z5145 u29 29) u60 60) u78 78) u93 93),(R Z693 u16 16)⟩,⟨(R u24 (R u23 Z1157 23) 24),Z2679,(R (R Z5656 u29 29) u93 93),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z6600 u64 64) u128 128),(R (R Z1675 u88 88) u128 128)⟩⟩,⟨⟨(R u8 Z354 8),(R u43 Z2213 43),(R (R (R Z4516 u29 29) u32 32) u93 93),(R u8 Z354 8)⟩,⟨Z822,(R Z2482 u128 128),(R (R (R Z5265 u29 29) u60 60) u93 93),Z822⟩,⟨Z1319,(R u102 Z2774 102),(R (R (R (R Z5714 u29 29) u32 32) u60 60) u93 93),Z1319⟩,⟨(R u107 Z1818 107),Z3432,(R (R Z7094 u64 64) u128 128),(R u107 Z1818 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1853,Z3454,(R Z7200 u122 122)⟩,⟨(R u24 (R u8 Z369 8) 24),(R u107 Z2228 107),(R (R (R Z4538 u29 29) u56 56) u93 93),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u49 Z2490 49),(R Z5276 u32 32),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1327,Z2787,(R (R Z5723 u29 29) u93 93),Z1327⟩⟩,⟨⟨(R u65 Z63 65),(R u102 Z1981 102),Z3639,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R Z507 u78 78),(R u107 Z2273 107),(R Z4988 u60 60),(R Z507 u78 78)⟩,⟨Z1025,(R u113 Z2554 113),(R Z5431 u22 22),Z1025⟩,⟨(R Z1410 u92 92),(R (R Z2892 u88 88) u128 128),(R (R (R Z5750 u29 29) u60 60) u93 93),(R Z1410 u92 92)⟩⟩,⟨⟨Z175,Z2043,Z3794,(R (R Z7611 u64 64) u128 128)⟩,⟨(R Z588 u16 16),(R u109 Z2325 109),(R (R Z5070 u60 60) u78 78),(R Z588 u16 16)⟩,⟨(R Z1144 u88 88),Z2663,(R (R Z5606 u29 29) u93 93),(R Z1144 u88 88)⟩,⟨Z1604,Z3105,Z5800,Z1604⟩⟩,⟨⟨Z300,(R Z2100 u72 72),Z3880,Z300⟩,⟨(R Z747 u16 16),(R u45 (R u43 Z2393 43) 45),(R (R Z5162 u60 60) u78 78),(R Z747 u16 16)⟩,⟨Z1304,(R u113 Z2708 113),(R (R Z5661 u29 29) u93 93),Z1304⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z3232 u64 64),(R (R Z6855 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1870,Z3462,(R Z7246 u122 122)⟩,⟨Z459,(R u107 Z2240 107),(R (R Z4548 u29 29) u93 93),Z459⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2512 113),(R (R Z5307 u56 56) u60 60),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1356 u92 92) u122 122),Z2818,(R (R Z5736 u29 29) u93 93),(R (R Z1356 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z68 65),(R u102 Z1988 102),Z3683,(R Z7442 u122 122)⟩,⟨Z512,(R u107 Z2277 107),(R (R (R Z5002 u29 29) u32 32) u93 93),Z512⟩,⟨(R (R Z1040 u88 88) u92 92),(R u113 Z2602 113),(R (R (R (R Z5454 u22 22) u29 29) u32 32) u93 93),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1538,(R u43 Z3018 43),(R Z5769 u32 32),Z1538⟩⟩,⟨⟨(R Z189 u72 72),Z2054,Z3811,(R (R Z7704 u64 64) u128 128)⟩,⟨(R Z614 u92 92),(R u45 Z2332 45),(R (R Z5124 u60 60) u78 78),(R Z614 u92 92)⟩,⟨(R u24 (R u23 Z1150 23) 24),Z2671,(R Z5616 u32 32),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R (R Z1620 u87 87) u93 93),(R u109 Z3139 109),(R Z5814 u60 60),(R (R Z1620 u87 87) u93 93)⟩⟩,⟨⟨(R u23 Z320 23),(R u109 (R u107 Z2141 107) 109),Z3885,(R u23 Z320 23)⟩,⟨Z772,(R u109 (R u107 Z2419 107) 109),(R Z5244 u60 60),Z772⟩,⟨Z1309,(R u113 Z2720 113),(R Z5705 u60 60),Z1309⟩,⟨(R u102 Z1769 102),Z3252,(R (R Z6945 u64 64) u128 128),(R u102 Z1769 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1879,Z3467,(R (R Z7264 u64 64) u128 128)⟩,⟨Z478,(R u43 Z2246 43),(R (R Z4918 u60 60) u78 78),Z478⟩,⟨Z922,(R u49 Z2523 49),(R (R (R (R Z5363 u20 20) u29 29) u32 32) u93 93),Z922⟩,⟨Z1397,(R Z2835 u87 87),(R (R (R Z5740 u29 29) u60 60) u93 93),Z1397⟩⟩,⟨⟨(R u65 Z115 65),(R u102 Z1993 102),Z3713,(R (R Z7460 u64 64) u128 128)⟩,⟨(R u107 Z545 107),(R u45 Z2309 45),(R (R Z5007 u29 29) u93 93),(R u107 Z545 107)⟩,⟨(R Z1091 u87 87),(R u113 Z2614 113),(R (R Z5587 u29 29) u93 93),(R Z1091 u87 87)⟩,⟨Z1563,(R u107 Z3035 107),(R (R Z5779 u32 32) u56 56),Z1563⟩⟩,⟨⟨(R u1 Z200 1),(R u102 Z2076 102),Z3830,(R (R (R (R Z7768 u64 64) u92 92) u122 122) u128 128)⟩,⟨(R u109 Z657 109),(R u45 Z2339 45),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u109 Z657 109)⟩,⟨(R u24 (R u23 Z1154 23) 24),Z2675,(R Z5649 u56 56),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z3182 u64 64),Z5868,(R (R Z1672 u88 88) u92 92)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z2203,(R (R Z4212 u29 29) u93 93),(R (R Z349 u72 72) u87 87)⟩,⟨Z809,(R Z2457 u16 16),(R (R Z5262 u29 29) u93 93),Z809⟩,⟨Z1315,(R u102 Z2768 102),(R (R (R Z5711 u29 29) u32 32) u93 93),Z1315⟩,⟨Z1781,Z3328,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1781⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 (R u102 Z1918 102) 109),Z3613,(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨Z500,(R u107 Z2269 107),(R Z4934 u60 60),Z500⟩,⟨(R Z985 u87 87),(R u49 Z2529 49),(R (R (R (R Z5370 u20 20) u29 29) u60 60) u93 93),(R Z985 u87 87)⟩,⟨Z1404,Z2872,(R (R Z5746 u29 29) u93 93),Z1404⟩⟩,⟨⟨(R u65 Z126 65),Z2018,Z3759,(R (R Z7538 u64 64) u128 128)⟩,⟨(R u107 Z557 107),(R u109 Z2315 109),(R (R Z5011 u29 29) u93 93),(R u107 Z557 107)⟩,⟨Z1128,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z5598 u29 29) u32 32) u93 93),Z1128⟩,⟨(R u23 Z1589 23),(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R Z5785 u32 32) u56 56),(R u23 Z1589 23)⟩⟩,⟨⟨(R u65 Z237 65),Z2081,Z3874,(R (R Z7790 u64 64) u128 128)⟩,⟨(R Z694 u16 16),(R u109 (R u102 Z2360 102) 109),(R (R (R Z5146 u29 29) u78 78) u93 93),(R Z694 u16 16)⟩,⟨(R u24 (R u23 Z1158 23) 24),Z2680,(R (R Z5657 u29 29) u93 93),(R u24 (R u23 Z1158 23) 24)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z3207 u122 122) u128 128),(R Z6715 u16 16),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R u43 Z2214 43),(R (R Z4530 u29 29) u93 93),(R u24 (R u8 Z356 8) 24)⟩,⟨(R (R Z824 u72 72) u78 78),Z2483,(R (R Z5266 u29 29) u93 93),(R (R Z824 u72 72) u78 78)⟩,⟨Z1320,Z2775,(R (R (R Z5715 u29 29) u32 32) u93 93),Z1320⟩,⟨Z1833,Z3433,(R (R Z7144 u64 64) u128 128),Z1833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1859,Z3456,(R (R Z7201 u64 64) u128 128)⟩,⟨(R u24 (R u8 Z372 8) 24),(R u107 Z2229 107),(R (R (R Z4540 u29 29) u56 56) u93 93),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2495 49),(R Z5281 u56 56),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1341,(R u23 Z2807 23),(R (R Z5724 u29 29) u93 93),Z1341⟩⟩,⟨⟨(R u65 Z64 65),(R u102 Z1982 102),Z3641,(R (R (R Z7396 u16 16) u64 64) u128 128)⟩,⟨(R Z508 u78 78),(R u107 Z2274 107),(R (R Z4991 u29 29) u93 93),(R Z508 u78 78)⟩,⟨Z1031,(R u113 Z2555 113),(R (R (R Z5432 u22 22) u29 29) u93 93),Z1031⟩,⟨(R Z1411 u92 92),(R u113 Z2934 113),(R (R (R Z5751 u29 29) u60 60) u93 93),(R Z1411 u92 92)⟩⟩,⟨⟨Z177,Z2044,Z3795,(R (R (R Z7632 u64 64) u122 122) u128 128)⟩,⟨Z593,(R u109 Z2327 109),(R (R (R (R Z5077 u20 20) u29 29) u78 78) u93 93),Z593⟩,⟨(R Z1145 u88 88),Z2665,(R (R Z5607 u29 29) u93 93),(R Z1145 u88 88)⟩,⟨Z1605,(R u45 Z3108 45),(R (R Z5811 u56 56) u60 60),Z1605⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R u45 (R u43 Z2103 43) 45),Z3881,(R u23 (R u8 Z308 8) 23)⟩,⟨(R Z748 u16 16),(R u45 (R u43 Z2394 43) 45),(R (R Z5174 u56 56) u78 78),(R Z748 u16 16)⟩,⟨(R Z1305 u93 93),(R u113 Z2712 113),(R (R Z5662 u29 29) u93 93),(R Z1305 u93 93)⟩,⟨Z1731,(R Z3234 u64 64),(R Z6885 u16 16),Z1731⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1875,Z3463,(R (R Z7255 u92 92) u122 122)⟩,⟨Z471,(R u107 Z2241 107),Z4666,Z471⟩,⟨(R (R Z906 u20 20) u22 22),(R u113 Z2515 113),(R Z5310 u60 60),(R (R Z906 u20 20) u22 22)⟩,⟨(R (R Z1357 u92 92) u122 122),Z2821,(R (R Z5737 u29 29) u93 93),(R (R Z1357 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z69 65),(R u102 Z1990 102),Z3684,(R (R Z7443 u64 64) u128 128)⟩,⟨(R u43 Z519 43),(R u107 Z2278 107),(R (R Z5003 u29 29) u93 93),(R u43 Z519 43)⟩,⟨(R (R Z1041 u88 88) u92 92),(R u113 Z2603 113),(R (R (R Z5459 u22 22) u29 29) u93 93),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1556,(R u107 Z3028 107),(R (R Z5770 u32 32) u56 56),Z1556⟩⟩,⟨⟨(R Z190 u72 72),(R u8 Z2056 8),Z3813,(R (R (R Z7732 u64 64) u122 122) u128 128)⟩,⟨(R Z615 u92 92),(R u45 Z2333 45),(R (R (R Z5127 u29 29) u78 78) u93 93),(R Z615 u92 92)⟩,⟨(R u24 (R u23 Z1151 23) 24),Z2672,(R Z5622 u60 60),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R Z1621 u93 93),(R u109 Z3143 109),(R (R Z5847 u56 56) u60 60),(R Z1621 u93 93)⟩⟩,⟨⟨Z341,Z2177,(R (R (R Z4146 u29 29) u78 78) u93 93),Z341⟩,⟨Z773,(R u109 (R u107 Z2420 107) 109),(R (R Z5247 u29 29) u93 93),Z773⟩,⟨Z1310,Z2734,(R Z5706 u60 60),Z1310⟩,⟨Z1771,(R Z3258 u128 128),(R (R Z6958 u64 64) u128 128),Z1771⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1882,Z3491,(R (R (R Z7292 u64 64) u122 122) u128 128)⟩,⟨Z488,(R u43 Z2247 43),Z4924,Z488⟩,⟨Z932,(R u49 Z2525 49),(R (R (R Z5367 u20 20) u29 29) u93 93),Z932⟩,⟨Z1398,(R Z2839 u87 87),(R (R (R Z5743 u29 29) u56 56) u93 93),Z1398⟩⟩,⟨⟨(R u65 Z116 65),(R u102 Z1995 102),Z3715,(R (R (R Z7488 u64 64) u122 122) u128 128)⟩,⟨(R u107 Z547 107),(R u45 Z2310 45),(R (R (R Z5008 u29 29) u56 56) u93 93),(R u107 Z547 107)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u113 Z2616 113),Z5593,(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z1568 u78 78) u93 93),(R u107 Z3044 107),(R (R Z5780 u32 32) u60 60),(R (R Z1568 u78 78) u93 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u102 Z2077 102),Z3854,(R (R Z7775 u64 64) u128 128)⟩,⟨(R u109 Z659 109),(R u109 Z2356 109),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u109 Z659 109)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z2677,(R (R (R Z5653 u29 29) u32 32) u93 93),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z3183,(R Z5872 u60 60),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z2204 u122 122),(R (R (R Z4272 u20 20) u29 29) u93 93),(R (R Z350 u72 72) u87 87)⟩,⟨Z810,(R (R Z2458 u16 16) u64 64),(R (R Z5263 u29 29) u93 93),Z810⟩,⟨Z1316,Z2771,(R (R (R Z5712 u29 29) u32 32) u93 93),Z1316⟩,⟨(R u43 Z1789 43),Z3375,(R (R Z7008 u64 64) u128 128),(R u43 Z1789 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 (R u102 Z1924 102) 109),Z3620,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z501,(R u107 Z2270 107),(R (R (R Z4955 u22 22) u29 29) u93 93),Z501⟩,⟨(R Z988 u87 87),(R u49 Z2532 49),(R (R (R Z5371 u20 20) u29 29) u93 93),(R Z988 u87 87)⟩,⟨(R Z1407 u92 92),(R (R Z2888 u88 88) u128 128),(R (R (R (R Z5747 u29 29) u56 56) u60 60) u93 93),(R Z1407 u92 92)⟩⟩,⟨⟨(R u65 Z130 65),Z2020,Z3760,(R (R Z7545 u64 64) u128 128)⟩,⟨(R u107 Z558 107),(R u109 Z2316 109),(R Z5016 u32 32),(R u107 Z558 107)⟩,⟨Z1138,(R (R Z2651 u20 20) u56 56),(R (R Z5603 u29 29) u93 93),Z1138⟩,⟨(R u23 Z1590 23),(R (R Z3102 u92 92) u122 122),(R (R Z5787 u32 32) u60 60),(R u23 Z1590 23)⟩⟩,⟨⟨Z247,Z2083,Z3875,(R (R Z7793 u64 64) u128 128)⟩,⟨(R Z697 u16 16),(R u109 Z2361 109),(R (R (R Z5153 u32 32) u56 56) u78 78),(R Z697 u16 16)⟩,⟨(R u23 Z1167 23),Z2681,(R (R Z5658 u29 29) u93 93),(R u23 Z1167 23)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z3208 u128 128),(R Z6732 u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R u43 Z2221 43),(R (R Z4532 u29 29) u93 93),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z825 u72 72) u78 78),(R Z2484 u128 128),(R (R Z5267 u29 29) u93 93),(R (R Z825 u72 72) u78 78)⟩,⟨Z1321,(R u102 Z2776 102),(R (R (R Z5716 u29 29) u32 32) u93 93),Z1321⟩,⟨Z1837,Z3434,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1862,Z3458,(R (R Z7226 u64 64) u128 128)⟩,⟨(R u65 Z437 65),(R u107 Z2230 107),(R (R (R Z4544 u29 29) u60 60) u93 93),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2506 113),(R Z5295 u60 60),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1354 u92 92),Z2815,(R (R Z5732 u29 29) u93 93),(R Z1354 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u102 Z1983 102),Z3654,(R (R (R (R Z7397 u16 16) u64 64) u122 122) u128 128)⟩,⟨(R Z510 u78 78),(R u107 Z2275 107),(R Z4992 u32 32),(R Z510 u78 78)⟩,⟨(R (R Z1036 u88 88) u92 92),(R u113 Z2558 113),(R Z5436 u22 22),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1416,(R u113 Z2937 113),(R (R Z5752 u29 29) u93 93),Z1416⟩⟩,⟨⟨Z181,Z2046,Z3799,(R (R Z7695 u92 92) u122 122)⟩,⟨Z602,(R u109 Z2328 109),(R (R (R Z5098 u22 22) u56 56) u78 78),Z602⟩,⟨(R Z1147 u88 88),Z2668,(R Z5611 u32 32),(R Z1147 u88 88)⟩,⟨Z1608,(R u109 Z3134 109),(R Z5812 u56 56),Z1608⟩⟩,⟨⟨(R u8 Z309 8),(R u109 (R u107 Z2129 107) 109),Z3882,(R u8 Z309 8)⟩,⟨(R Z749 u16 16),(R u45 (R u43 Z2395 43) 45),(R (R Z5190 u60 60) u78 78),(R Z749 u16 16)⟩,⟨(R Z1306 u93 93),(R u113 Z2713 113),(R Z5671 u32 32),(R Z1306 u93 93)⟩,⟨(R Z1754 u38 38),(R Z3236 u64 64),(R (R Z6916 u64 64) u128 128),(R Z1754 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1876,Z3464,(R (R (R Z7256 u64 64) u92 92) u128 128)⟩,⟨Z472,Z2242,(R (R (R Z4910 u29 29) u78 78) u93 93),Z472⟩,⟨Z920,(R u113 Z2518 113),(R (R (R (R Z5316 u20 20) u22 22) u29 29) u93 93),Z920⟩,⟨(R (R Z1359 u92 92) u122 122),Z2827,(R (R Z5738 u29 29) u93 93),(R (R Z1359 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z70 65),(R u102 Z1991 102),Z3708,(R (R Z7451 u92 92) u122 122)⟩,⟨(R u43 Z522 43),(R u45 Z2300 45),(R (R Z5005 u29 29) u93 93),(R u43 Z522 43)⟩,⟨(R (R Z1089 u87 87) u93 93),(R u113 Z2604 113),(R (R (R (R Z5460 u22 22) u29 29) u56 56) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1558,(R u107 Z3031 107),(R Z5773 u32 32),Z1558⟩⟩,⟨⟨Z191,(R u8 Z2058 8),Z3816,(R (R (R Z7740 u64 64) u92 92) u128 128)⟩,⟨(R Z616 u92 92),(R u45 Z2335 45),(R (R (R (R Z5138 u29 29) u32 32) u78 78) u93 93),(R Z616 u92 92)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z2673,(R Z5635 u60 60),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R (R Z1624 u87 87) u93 93),(R u109 Z3145 109),(R Z5848 u56 56),(R (R Z1624 u87 87) u93 93)⟩⟩,⟨⟨Z344,Z2178,(R (R (R Z4148 u29 29) u78 78) u93 93),Z344⟩,⟨Z775,(R u109 (R u107 Z2421 107) 109),(R Z5248 u32 32),Z775⟩,⟨Z1311,(R (R (R Z2757 u22 22) u38 38) u56 56),(R (R (R Z5708 u29 29) u32 32) u93 93),Z1311⟩,⟨(R u102 Z1774 102),(R Z3260 u128 128),(R (R Z6970 u64 64) u128 128),(R u102 Z1774 102)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1884,Z3495,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨Z489,(R u43 Z2249 43),(R (R Z4926 u29 29) u93 93),Z489⟩,⟨Z933,(R u49 Z2526 49),(R (R (R Z5368 u20 20) u29 29) u93 93),Z933⟩,⟨Z1399,Z2867,(R (R (R Z5744 u29 29) u60 60) u93 93),Z1399⟩⟩,⟨⟨(R u65 Z117 65),Z1996,Z3756,(R (R Z7500 u64 64) u128 128)⟩,⟨(R u107 Z548 107),(R u45 Z2311 45),(R (R (R Z5009 u29 29) u60 60) u93 93),(R u107 Z548 107)⟩,⟨Z1126,(R u113 Z2617 113),(R Z5595 u60 60),Z1126⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z3099 u122 122) u128 128),(R Z5782 u32 32),(R (R Z1570 u78 78) u93 93)⟩⟩,⟨⟨(R u65 Z226 65),(R u102 Z2078 102),Z3861,(R (R Z7781 u64 64) u128 128)⟩,⟨(R Z692 u16 16),(R u109 (R u102 Z2357 102) 109),(R (R (R (R Z5144 u29 29) u56 56) u78 78) u93 93),(R Z692 u16 16)⟩,⟨(R u24 (R u23 Z1156 23) 24),Z2678,(R (R Z5654 u29 29) u93 93),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z6598 u64 64) u128 128),(R (R Z1674 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z2205 u122 122),(R (R (R Z4514 u29 29) u32 32) u93 93),(R (R Z351 u72 72) u87 87)⟩,⟨Z813,(R (R Z2459 u16 16) u64 64),(R (R (R Z5264 u29 29) u56 56) u93 93),Z813⟩,⟨Z1317,(R u102 Z2772 102),(R (R (R (R Z5713 u29 29) u32 32) u56 56) u93 93),Z1317⟩,⟨(R u107 Z1815 107),Z3378,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u107 Z1815 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z1930 109),Z3633,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨Z505,(R u107 Z2271 107),(R (R Z4980 u29 29) u93 93),Z505⟩,⟨Z1018,(R u113 Z2551 113),(R (R (R Z5372 u20 20) u29 29) u93 93),Z1018⟩,⟨(R Z1408 u92 92),(R (R Z2890 u88 88) u128 128),(R (R (R Z5748 u29 29) u56 56) u93 93),(R Z1408 u92 92)⟩⟩,⟨⟨Z141,Z2021,Z3763,(R (R (R Z7596 u64 64) u92 92) u128 128)⟩,⟨Z565,(R u109 Z2317 109),(R Z5020 u32 32),Z565⟩,⟨Z1139,Z2659,(R (R (R Z5604 u29 29) u56 56) u93 93),Z1139⟩,⟨Z1591,(R (R Z3103 u92 92) u128 128),(R Z5788 u32 32),Z1591⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R u102 Z2086 102),Z3876,(R (R Z7795 u64 64) u128 128)⟩,⟨Z724,(R u109 (R u102 Z2363 102) 109),(R (R (R Z5154 u32 32) u60 60) u78 78),Z724⟩,⟨(R Z1301 u93 93),(R u49 Z2682 49),(R (R (R Z5659 u29 29) u56 56) u93 93),(R Z1301 u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z3210 u122 122) u128 128),(R (R Z6763 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R u43 Z2222 43),(R (R Z4534 u29 29) u93 93),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z827 u72 72) u78 78),(R Z2485 u128 128),(R Z5270 u32 32),(R (R Z827 u72 72) u78 78)⟩,⟨Z1322,(R u102 Z2777 102),(R (R (R Z5721 u29 29) u56 56) u93 93),Z1322⟩,⟨Z1849,Z3451,Z7191,Z1849⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12572 ok12572)
