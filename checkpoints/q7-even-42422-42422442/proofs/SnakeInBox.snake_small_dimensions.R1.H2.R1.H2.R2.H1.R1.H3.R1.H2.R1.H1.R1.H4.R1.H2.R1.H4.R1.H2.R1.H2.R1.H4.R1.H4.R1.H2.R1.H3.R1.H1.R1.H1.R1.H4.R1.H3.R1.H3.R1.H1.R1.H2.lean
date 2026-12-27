import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s17766 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116562057658446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130304812884133) (lf 2023641) (lf 3227973)) (node (node (lf 5033271307) (lf 6567707499954620760076) (lf 5033271307) (lf 5033271307)) (lf 855784546461073558) (lf 16980353229) (lf 13423370312)) (node (node (lf 99516071190661) (lf 104464342564920) (lf 99516071190661) (lf 99516071190661)) (lf 117111478853765) (lf 15906726091) (lf 10603446300)) (node (node (lf 8191210140077751713934) (lf 1098992666072973368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100948774286038799349235726) (lf 8389615675) (lf 13691617356))) (node (node (node (lf 872488965) (lf 1071979316256817164) (lf 872488965) (lf 872488965)) (lf 1466419) (lf 6510288921) (lf 3539285)) (node (node (lf 112709673787525) (lf 8781505941087655018510) (lf 112709673787525) (lf 112709673787525)) (lf 105015911211163) (lf 15101206689) (lf 113259361976348)) (node (node (lf 12282175639) (lf 6567806592340562624548) (lf 12282175639) (lf 12282175639)) (lf 99135754527527676485861384) (lf 139104127590573) (lf 13690830876)) (node (lf 1351843) (lf 53331750412361) (lf 16980484285) (lf 123157382692916))) (node (node (node (lf 7231862348606289805445) (lf 1004400584444756004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 31339638579237) (lf 614427) (lf 3252619)) (node (node (lf 927828394321764490) (lf 6567806583544469602324) (lf 927828394321764490) (lf 927828394321764490)) (lf 139100905971885) (lf 8929278100447367282850) (lf 123158188392544)) (node (node (lf 720660063086346376) (lf 9002866882067200196644) (lf 720660063086346376) (lf 720660063086346376)) (lf 13893214411) (lf 16443662515) (lf 102265185058846)) (node (lf 100616656707719) (lf 1008921229322191048) (lf 3375385) (lf 109963645616186))) (node (node (node (lf 92918464454791) (lf 122608297689144) (lf 92918464454791) (lf 92918464454791)) (lf 103915996881045) (lf 2056347) (lf 138551552344092)) (node (node (lf 936836693155217544) (lf 9002947938064399990804) (lf 936836693155217544) (lf 936836693155217544)) (lf 105565935583390) (lf 16040927463) (lf 98966247473176)) (node (node (lf 10478164980977407000588) (lf 1098976173398360114) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130305886871749) (lf 16443416757) (lf 123158188589152)) (node (lf 1400875) (lf 134704470204565) (lf 3309861) (lf 1008922877649223764)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 1062952877763674252) (lf 1728663) (lf 3424585)) (node (node (lf 10403045515) (lf 6567779557548658819084) (lf 10403045515) (lf 10403045515)) (lf 1107989974220062870) (lf 778271) (lf 14228414548)) (node (node (lf 810731505810817156) (lf 129753110380600) (lf 810731505810817156) (lf 810731505810817156)) (lf 8412670170696942895236) (lf 16040943787) (lf 1376284)) (node (node (lf 106113677910161) (lf 1098982775300456510) (lf 106113677910161) (lf 106113677910161)) (lf 114912858300559) (lf 16846315707) (lf 7822239241346715402292))) (node (node (node (lf 4630683653) (lf 1004407180038225934) (lf 4630683653) (lf 4630683653)) (lf 133602945179827) (lf 1777877) (lf 3318163)) (node (node (lf 1171471) (lf 103364831641620) (lf 1171471) (lf 1171471)) (lf 7010609527555859234970) (lf 1925349) (lf 1008893187614048286)) (node (node (lf 12282224791) (lf 846774597486788644) (lf 12282224791) (lf 12282224791)) (lf 128106595147913) (lf 1135037413930598572) (lf 15033171996)) (node (lf 1315106069256880132) (lf 5436448841) (lf 2072769) (lf 954868686333313078))) (node (node (node (lf 11208302727) (lf 1071979317867429924) (lf 11208302727) (lf 11208302727)) (lf 64324987412517) (lf 1810643) (lf 3391869)) (node (node (lf 88520417992845) (lf 7231925398996240449556) (lf 88520417992845) (lf 88520417992845)) (lf 1564735) (lf 7852564549) (lf 14228258900)) (node (node (lf 972865490711134344) (lf 9002812839971183280166) (lf 972865490711134344) (lf 972865490711134344)) (lf 13893197963) (lf 2007157) (lf 112160789856286)) (node (lf 1035927981128999074) (lf 679955) (lf 3375389) (lf 123157785346106))) (node (node (node (lf 84122371432581) (lf 122608298721342) (lf 84122371432581) (lf 84122371432581)) (lf 846776247694688404) (lf 8389402717) (lf 13087522846)) (node (node (lf 12013707411) (lf 801730904363253796) (lf 12013707411) (lf 12013707411)) (lf 12953575585) (lf 16040911015) (lf 954868684320047128)) (node (node (lf 1279072873654419468) (lf 8781505960878864318514) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 114912724033677) (lf 7986798647) (lf 13691584588)) (node (lf 129204227498123) (lf 9002984002601856041108) (lf 3309867) (lf 7600977402648716738632)))) (node (node (node (node (lf 1597575) (lf 1004393985764278284) (lf 1597575) (lf 1597575)) (lf 352271) (lf 2023623) (lf 3359055)) (node (node (lf 7453250302387237781643) (lf 1098955282677432332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11585104751532957843482) (lf 1843297) (lf 15033720928)) (node (node (lf 954862087250813060) (lf 1071971071261786192) (lf 954862087250813060) (lf 954862087250813060)) (lf 15503794375) (lf 1941613) (lf 105565330522140)) (node (lf 123708011454609) (lf 8191291231262545068174) (lf 14020088513050675347548) (lf 927847088434823220))) (node (node (node (lf 11074084997) (lf 122606687879206) (lf 11074084997) (lf 11074084997)) (lf 133603213631667) (lf 15101272217) (lf 3473761)) (node (node (lf 87420906365063) (lf 1098966279941685268) (lf 87420906365063) (lf 87420906365063)) (lf 9224218816401005428890) (lf 1925351) (lf 1409168)) (node (node (lf 31337759285257) (lf 8781451909986754379812) (lf 31337759285257) (lf 31337759285257)) (lf 128107668971721) (lf 131407344877774) (lf 11275583518)) (node (lf 99517145063557) (lf 114912858316945) (lf 3350935) (lf 7822347328837284118582))) (node (node (node (lf 13355835527) (lf 1004407181648838694) (lf 13355835527) (lf 13355835527)) (lf 64325255864341) (lf 1827019) (lf 3539325)) (node (node (lf 114909770817679) (lf 882786895388934164) (lf 114909770817679) (lf 114909770817679)) (lf 4228309023) (lf 15638241477) (lf 10200776728)) (node (node (lf 3959676955) (lf 9002812842170206535722) (lf 3959676955) (lf 3959676955)) (lf 59928820162629) (lf 16980549875) (lf 138549069316126)) (node (lf 92919941079177) (lf 1728659) (lf 3522845) (lf 954873085050912840))) (node (node (node (lf 110512261111941) (lf 1099000917376532542) (lf 110512261111941) (lf 110512261111941)) (lf 31339772796967) (lf 6241820701) (lf 1597612)) (node (node (lf 1220629) (lf 1098968479770247204) (lf 1220629) (lf 1220629)) (lf 1614019) (lf 15638257833) (lf 109961363914776)) (node (node (lf 10551960982613777367054) (lf 9003074055346641010738) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8707854109071898132676) (lf 16577880247) (lf 15033761888)) (node (lf 1053936882281627786) (lf 974937) (lf 3359035) (lf 116561655005256)))) (node (node (node (node (lf 1335443) (lf 1004407179904008204) (lf 1335443) (lf 1335443)) (lf 909351) (lf 6510288981) (lf 3391829)) (node (node (lf 95117487743115) (lf 846767998940528654) (lf 95117487743115) (lf 95117487743115)) (lf 138001394393267) (lf 1585320401457348688) (lf 16913031292)) (node (node (lf 3691241495) (lf 1071986464424575084) (lf 3691241495) (lf 3691241495)) (lf 15503777927) (lf 139104127639757) (lf 116561118134300)) (node (lf 1008911880453079184) (lf 1712209) (lf 1711436585663037532) (lf 7822347327737772490804))) (node (node (node (lf 13221601413) (lf 122608298491966) (lf 13221601413) (lf 13221601413)) (lf 8929043885775664726162) (lf 761931) (lf 3309923)) (node (node (lf 113810124955783) (lf 7674584206371291693076) (lf 113810124955783) (lf 113810124955783)) (lf 139100906021045) (lf 1990891) (lf 1008908580776837178)) (node (node (lf 10330573028832560988168) (lf 936838887815708708) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8560262142083443769480) (lf 909421) (lf 7822239229252087496734)) (node (lf 6641602578041397330052) (lf 123709085556937) (lf 3244301) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 116010422566962) (lf 1122313) (lf 1122313)) (lf 134702859460787) (lf 2056403) (lf 13087473688)) (node (node (lf 114909770817673) (lf 855787293226024980) (lf 114909770817673) (lf 114909770817673)) (lf 105015911309471) (lf 15906676901) (lf 927833892416241688)) (node (node (lf 12550627475) (lf 855781789896474674) (lf 12550627475) (lf 12550627475)) (lf 100344827885064449117683724) (lf 16980549845) (lf 12215189558)) (node (lf 92919873962120) (lf 102762089264516544363790356) (lf 3473695) (lf 1008918479602712652))) (node (node (node (lf 110512261243017) (lf 9002677715489687502856) (lf 110512261243017) (lf 110512261243017)) (lf 105015642841239) (lf 15101305045) (lf 12483584058)) (node (node (lf 46732801187861) (lf 97867272749106) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 1049465172316979368) (lf 116558433779736)) (node (node (lf 8191075032088930599054) (lf 1062953972912341048) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8707854107422429315212) (lf 2007257) (lf 12215222326)) (node (lf 130303739125925) (lf 974943) (lf 3522875) (lf 116561923440716))))) (node (node (node (node (node (lf 1106053) (lf 123159127523406) (lf 1106053) (lf 1106053)) (lf 846771849111306380) (lf 1777815) (lf 3293509)) (node (node (lf 9597722763) (lf 666609714423037964) (lf 9597722763) (lf 9597722763)) (lf 1107989974220161190) (lf 1135030266232471756) (lf 13691805772)) (node (node (lf 117108257235077) (lf 107762877497400) (lf 117108257235077) (lf 117108257235077)) (lf 125908377247941) (lf 15906726059) (lf 12886278172)) (node (node (lf 88521357598865) (lf 1099005860212703288) (lf 88521357598865) (lf 88521357598865)) (lf 100949364644900102929465358) (lf 16980599027) (lf 14228488276))) (node (node (node (lf 2483101701) (lf 122606285078542) (lf 2483101701) (lf 2483101701)) (lf 32439284441139) (lf 5973286937) (lf 3359067)) (node (node (lf 112711552868493) (lf 738678309751390228) (lf 112711552868493) (lf 112711552868493)) (lf 138001528610987) (lf 8302034753247350751392) (lf 123154966773788)) (node (node (lf 10671546515) (lf 765702100364902436) (lf 10671546515) (lf 10671546515)) (lf 128106595147973) (lf 130307497500845) (lf 13825064988)) (node (lf 1368227) (lf 5436465225) (lf 16980353213) (lf 138550545711156))) (node (node (node (lf 2617319431) (lf 116009483042852) (lf 2617319431) (lf 2617319431)) (lf 31339638579221) (lf 1007643) (lf 3449251)) (node (node (lf 927828394321764486) (lf 765693304271880212) (lf 927828394321764486) (lf 927828394321764486)) (lf 1135012671898730676) (lf 7852630117) (lf 1573008)) (node (node (lf 7969714099905612644488) (lf 9002947946860493013028) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 15772262603) (lf 16577880243) (lf 954868684722700318)) (node (lf 127005875314855) (lf 1008921229322158224) (lf 3408153) (lf 112162668904506))) (node (node (node (lf 110510650499207) (lf 134154579509304) (lf 110510650499207) (lf 110510650499207)) (lf 134702859460773) (lf 9224371956932425629850) (lf 1335324)) (node (node (lf 82814444134824463330082835) (lf 9003056024455457079316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105565935550622) (lf 16577798375) (lf 100065759117336)) (node (node (lf 1279072873654468628) (lf 855787295239290930) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 112713566560397) (lf 139104664330421) (lf 138551351378044)) (node (lf 10994736881380117200906) (lf 9003002018649834406084) (lf 3326245) (lf 14228652116)))) (node (node (node (node (lf 1597573) (lf 138553498501216) (lf 1597573) (lf 1597573)) (lf 1062952877763625100) (lf 1827015) (lf 3375437)) (node (node (lf 11476787339) (lf 9002749775282748817420) (lf 11476787339) (lf 11476787339)) (lf 31339772813337) (lf 1843423) (lf 14228676692)) (node (node (lf 954846693886673028) (lf 134151156957240) (lf 954846693886673028) (lf 954846693886673028)) (lf 8412670172895966150788) (lf 16846250155) (lf 1409052)) (node (node (lf 123705863954577) (lf 1071971073140834384) (lf 123705863954577) (lf 123705863954577)) (lf 131405666967751) (lf 16846250171) (lf 100067638165556))) (node (node (node (lf 4630814725) (lf 1004417075643023374) (lf 4630814725) (lf 4630814725)) (lf 102816485367955) (lf 14564368537) (lf 3375457)) (node (node (lf 5301854223) (lf 882793497827508244) (lf 5301854223) (lf 5301854223)) (lf 9224227824150620029098) (lf 1990885) (lf 10604380190)) (node (node (lf 12282159239) (lf 7010564478907416199204) (lf 12282159239) (lf 12282159239)) (lf 128107132035269) (lf 909391) (lf 16912449564)) (node (lf 99517413531813) (lf 6510223437) (lf 1843393) (lf 12886392886))) (node (node (node (lf 13355786375) (lf 1098994318561935396) (lf 13355786375) (lf 13355786375)) (lf 64324987412501) (lf 1810635) (lf 3416479)) (node (node (lf 114908697059469) (lf 8707664924895688933396) (lf 114908697059469) (lf 114908697059469)) (lf 4228341815) (lf 6778560549) (lf 15033565280)) (node (node (lf 972865490711117960) (lf 1098969576328593446) (lf 972865490711117960) (lf 972865490711117960)) (lf 8634004080183119200394) (lf 68727329415221) (lf 113260301500446)) (node (lf 1035920284480454790) (lf 1745107) (lf 3391773) (lf 138550948364346))) (node (node (node (lf 92918464454789) (lf 130856850522222) (lf 92918464454789) (lf 92918464454789)) (lf 1098981675319574692) (lf 6510321693) (lf 112163273637964)) (node (node (lf 12013723795) (lf 90170691354660) (lf 12013723795) (lf 12013723795)) (lf 12953559201) (lf 15503777959) (lf 12886147096)) (node (node (lf 10551960965571011592206) (lf 9002893911361545863218) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 130306960662733) (lf 2023667) (lf 1008919577503727694)) (node (lf 129205167022219) (lf 9003002017000365523092) (lf 3326251) (lf 8265060189303468556360)))) (node (node (node (node (lf 1204363) (lf 1004396184787566604) (lf 1204363) (lf 1204363)) (lf 909355) (lf 1630359) (lf 3408207)) (node (node (lf 1155085) (lf 747685508603494414) (lf 1155085) (lf 1155085)) (lf 11585104749883086422042) (lf 12986944728738600517712) (lf 15033172035)) (node (node (lf 1237015) (lf 1098992669026058320) (lf 1237015) (lf 1237015)) (lf 13490512007) (lf 8389501035) (lf 12214255644)) (node (lf 864779649745617040) (lf 8781650092566125297806) (lf 1711436586065756268) (lf 12886376500))) (node (node (node (lf 13221568645) (lf 122606956314666) (lf 13221568645) (lf 13221568645)) (lf 133602945163411) (lf 1777865) (lf 3490145)) (node (node (lf 113809185431687) (lf 6567779561946705330196) (lf 113809185431687) (lf 113809185431687)) (lf 106115557187765) (lf 1990887) (lf 12080775220)) (node (node (lf 10330573011789929414664) (lf 9002812838871671652388) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7969930299079227113608) (lf 16040935630) (lf 11544018974)) (node (lf 125906229469349) (lf 123709085573321) (lf 3547567) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 122608164356138) (lf 11208417415) (lf 11208417415)) (lf 64324987297813) (lf 2056415) (lf 3383707)) (node (node (lf 88520417976457) (lf 936830091722686484) (lf 88520417976457) (lf 88520417976457)) (lf 106115691405495) (lf 15638241445) (lf 756691609017630744)) (node (node (lf 10671579283) (lf 1098971775351849002) (lf 10671579283) (lf 10671579283)) (lf 59928820162573) (lf 16443662549) (lf 1409192)) (node (lf 128104447402149) (lf 1744981) (lf 3359007) (lf 1008916280579457096))) (node (node (node (lf 92919001391241) (lf 1071979320014913604) (lf 92919001391241) (lf 92919001391241)) (lf 34638307680295) (lf 8389369933) (lf 12080930868)) (node (node (lf 29139004497941) (lf 103365234393126) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 15638241481) (lf 7600977376260437671960)) (node (node (lf 86441664369572064459407374) (lf 9003083062545895768114) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8117504253868195217548) (lf 16577781943) (lf 16912810108)) (node (lf 1053944578863022218) (lf 729111) (lf 3391803) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 1004410478438940684) (lf 1597587) (lf 1597587)) (lf 516111) (lf 5973385289) (lf 3424597)) (node (node (lf 112709673787531) (lf 846770197963816974) (lf 112709673787531) (lf 112709673787531)) (lf 105015911276715) (lf 1585320401457315920) (lf 1008889889079164952)) (node (node (lf 10268893331) (lf 6567788577942053109796) (lf 10268893331) (lf 10268893331)) (lf 8486430125394151096454) (lf 139104127639725) (lf 123158187999260)) (node (lf 1008911880453030032) (lf 44535523156041) (lf 16980598973) (lf 113261777895476))) (node (node (node (lf 11074183301) (lf 130856850292846) (lf 11074183301) (lf 11074183301)) (lf 8929061900174174208146) (lf 1007709) (lf 3244397)) (node (node (lf 711647915559436422) (lf 9002749779680795328532) (lf 711647915559436422) (lf 711647915559436422)) (lf 139100906021037) (lf 1925315) (lf 12483428410)) (node (node (lf 88520954929301) (lf 1098968476816965668) (lf 88520954929301) (lf 88520954929301)) (lf 8560262142083443753096) (lf 909417) (lf 8264961087021922041886)) (node (lf 8412490009117514285188) (lf 114912724066449) (lf 3293453) (lf 138550679928886))) (node (node (node (lf 40133852209159) (lf 122607492333618) (lf 40133852209159) (lf 40133852209159)) (lf 99517816152213) (lf 1728667) (lf 116559171977244)) (node (node (lf 720655664502898824) (lf 1098981673104474132) (lf 720655664502898824) (lf 720655664502898824)) (lf 864796144299327646) (lf 16443547845) (lf 1134999475275661336)) (node (node (lf 12550627467) (lf 882803388063350834) (lf 12550627467) (lf 12550627467)) (lf 100344827939109294114947084) (lf 16980549813) (lf 12483625018)) (node (lf 127554691580068) (lf 102762974726248130400632852) (lf 3490079) (lf 1135019269169315916))) (node (node (node (lf 7379382255801213173892) (lf 9002812823478508863496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 135802505322675) (lf 15101305037) (lf 13087752250)) (node (node (lf 99516071190675) (lf 103366039699506) (lf 99516071190675) (lf 99516071190675)) (lf 97926681115943859833552900) (lf 7315742763) (lf 9298167903037351002136)) (node (node (lf 8191210140627843104918) (lf 1071961172301299768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8707854109071898083468) (lf 1908953) (lf 12483657786)) (node (lf 103915460059277) (lf 581655) (lf 3350935) (lf 9298167931624653324364))))) (node (node (node (node (node (lf 1138821) (lf 138552290541646) (lf 1138821) (lf 1138821)) (lf 1062952877763674276) (lf 1728711) (lf 3342661)) (node (node (lf 10403029131) (lf 9002677717688710758412) (lf 10403029131) (lf 10403029131)) (lf 1107989974220161174) (lf 794719) (lf 13826023502)) (node (node (lf 117110136316053) (lf 114359947362360) (lf 117110136316053) (lf 117110136316053)) (lf 117111747289221) (lf 16846282987) (lf 123156577386524)) (node (node (lf 106113677910169) (lf 1099008059235991608) (lf 106113677910169) (lf 106113677910169)) (lf 100949364644900102929432590) (lf 16980599019) (lf 15033794656))) (node (node (node (lf 1409392645) (lf 1004396184921784334) (lf 1409392645) (lf 1409392645)) (lf 102816619602099) (lf 15101272277) (lf 3490139)) (node (node (lf 112711552835717) (lf 765699907515662356) (lf 112711552835717) (lf 112711552835717)) (lf 102816351084699) (lf 106994141370981130044981282) (lf 1179676)) (node (node (lf 12282159251) (lf 9002776810074652622884) (lf 12282159251) (lf 12282159251)) (lf 128107132035271) (lf 139104127393965) (lf 14227767324)) (node (lf 1400995) (lf 6510223439) (lf 9335178535360133824700) (lf 7822257256844736544822))) (node (node (node (lf 9597689991) (lf 122606552809508) (lf 9597689991) (lf 9597689991)) (lf 64325255864371) (lf 104576584825608356753915930) (lf 3187075)) (node (node (lf 927828394254614662) (lf 9002776801278559600660) (lf 927828394254614662) (lf 927828394254614662)) (lf 1135012671898730668) (lf 7315693637) (lf 13422952520)) (node (node (lf 972865490711134356) (lf 846770199574429734) (lf 972865490711134356) (lf 972865490711134356)) (lf 13758980235) (lf 16846315699) (lf 12886196254)) (node (lf 127005875298439) (lf 1008921229187940496) (lf 3424537) (lf 113262180548666))) (node (node (node (lf 92919001325703) (lf 134155384815672) (lf 92919001325703) (lf 92919001325703)) (lf 134702859460757) (lf 6510321749) (lf 1597468)) (node (node (lf 10134659219) (lf 8781713109969049321492) (lf 10134659219) (lf 10134659219)) (lf 105015844192414) (lf 15638257863) (lf 864793393237540888)) (node (node (lf 1279072873654468620) (lf 1098981675117740082) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 130305886871693) (lf 9298262528114529304756) (lf 1573032)) (node (lf 102815948431499) (lf 8117540287063797563540) (lf 3162411) (lf 15033958496)))) (node (node (node (node (lf 1138823) (lf 1004380791624548364) (lf 1138823) (lf 1138823)) (lf 352295) (lf 2023647) (lf 3391821)) (node (node (lf 11476885643) (lf 801717703244398604) (lf 11476885643) (lf 11476885643)) (lf 1531963) (lf 1827023) (lf 1135030264486920288)) (node (node (lf 954862087250813074) (lf 130854501482606) (lf 954862087250813074) (lf 954862087250813074)) (lf 5302198343) (lf 15772246187) (lf 1135006070465789980)) (node (node (lf 106113677861009) (lf 8781587032269226901566) (lf 106113677861009) (lf 106113677861009)) (lf 113813078204559) (lf 1135045111048913082) (lf 864793395116589108))) (node (node (node (lf 9463472261) (lf 1071979316391034894) (lf 9463472261) (lf 9463472261)) (lf 133603213615283) (lf 15101272265) (lf 3408225)) (node (node (lf 87420906365067) (lf 936836693356052500) (lf 87420906365067) (lf 87420906365067)) (lf 9224227824150620029082) (lf 1876163) (lf 123156577779808)) (node (node (lf 6715326495144419672198) (lf 8560090981101837107236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 128107668906181) (lf 131407344877774) (lf 105564391850014)) (node (lf 95119098552453) (lf 6510223433) (lf 16913268928) (lf 109963377180726))) (node (node (node (lf 10134610055) (lf 1099000915631702052) (lf 10134610055) (lf 10134610055)) (lf 31339638464533) (lf 2056413) (lf 3441021)) (node (node (lf 88520417992841) (lf 9002812830075578630164) (lf 88520417992841) (lf 88520417992841)) (lf 34638576148511) (lf 15906709733) (lf 16912613500)) (node (node (lf 2080612379) (lf 8781505954281794551846) (lf 2080612379) (lf 2080612379)) (lf 1679437) (lf 68727329300533) (lf 116558836432926)) (node (lf 8486322021408760414342) (lf 1728707) (lf 3440925) (lf 918844288031883336))) (node (node (node (lf 110510650499205) (lf 1004417078864248894) (lf 110510650499205) (lf 110510650499205)) (lf 1098981675319574676) (lf 6241820749) (lf 1376419)) (node (node (lf 12013756563) (lf 103365100175396) (lf 12013756563) (lf 12013756563)) (lf 106115624304800) (lf 1908841) (lf 7600959361861928157208)) (node (node (lf 10551960982613777399830) (lf 9002947954557074407474) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 130306960629957) (lf 2023655) (lf 13825802318)) (node (lf 837764100167843978) (lf 729171) (lf 3424565) (lf 112163608428616)))) (node (node (node (node (lf 1335435) (lf 122608164110348) (lf 1335435) (lf 1335435)) (lf 516135) (lf 2023575) (lf 3457359)) (node (node (lf 1207006482449645572) (lf 1071944681774759950) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 105016045559987) (lf 12986944728738600517712) (lf 15033983072)) (node (node (lf 2080579607) (lf 1062977066146562152) (lf 2080579607) (lf 2080579607)) (lf 15503843527) (lf 8389501005) (lf 105565598990364)) (node (lf 1008894837821472912) (lf 8781650092566125265038) (lf 1711436586065756252) (lf 109963242962996))) (node (node (node (lf 10000375941) (lf 14966587448) (lf 10000375941) (lf 10000375941)) (lf 6863008549520194945170) (lf 14564270233) (lf 3514795)) (node (node (lf 113810124972175) (lf 738671706507608084) (lf 113810124972175) (lf 113810124972175)) (lf 106115557187757) (lf 1892547) (lf 105565331259446)) (node (node (lf 10330573028832560988180) (lf 103365099323428) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8560226109437932765320) (lf 16040902862) (lf 6715425577628246376478)) (node (lf 99517413499013) (lf 114912858284177) (lf 3227913) (lf 9298113876334496874550))) (node (node (node (lf 13356032135) (lf 1004407181917274154) (lf 13356032135) (lf 13356032135)) (lf 11363446580124630417428) (lf 1826971) (lf 1335440)) (node (node (lf 114908697043081) (lf 1062930883168108564) (lf 114908697043081) (lf 114908697043081)) (lf 106115691405471) (lf 16443613413) (lf 7526983234382605828120)) (node (node (lf 10671579275) (lf 1071960076816597034) (lf 10671579275) (lf 10671579275)) (lf 59928551661581) (lf 16443662517) (lf 12080971828)) (node (lf 128104447402121) (lf 64327135043605) (lf 3408159) (lf 13423345736))) (node (node (node (lf 110511187435657) (lf 1071972723750453328) (lf 110511187435657) (lf 110511187435657)) (lf 93696104730989123407855638) (lf 6241755165) (lf 13087703092)) (node (node (lf 46731190542357) (lf 1071947981517602854) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 15638241449) (lf 112160387203096)) (node (node (lf 88521357615247) (lf 104466221613112) (lf 88521357615247) (lf 88521357615247)) (lf 8707800064226900869260) (lf 2023657) (lf 12081004596)) (node (lf 103915460059301) (lf 680007) (lf 3440955) (lf 138551887888456)))) (node (node (node (node (lf 7158066364012550996100) (lf 1004417075508805644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 909375) (lf 5973385241) (lf 3473749)) (node (node (lf 112711552835723) (lf 9002812826777043746830) (lf 112711552835723) (lf 112711552835723)) (lf 105015911276699) (lf 15101304993) (lf 10201727000)) (node (node (lf 10671562903) (lf 747687701855387684) (lf 10671562903) (lf 10671562903)) (lf 99135754527527676485877828) (lf 130307900154029) (lf 1572892)) (node (lf 303139) (lf 53331750412365) (lf 16980549869) (lf 116560312827956))) (node (node (node (lf 13221666949) (lf 134155385176180) (lf 13221666949) (lf 13221666949)) (lf 8929061901273685835922) (lf 761883) (lf 3342701)) (node (node (lf 7600770206283894702214) (lf 6567788569145960087572) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 106115557138605) (lf 1925283) (lf 109964048859208)) (node (node (lf 84122774184073) (lf 855787294299766820) (lf 84122774184073) (lf 84122774184073)) (lf 1663051) (lf 893033) (lf 100066161770526)) (node (lf 8412526037914533249156) (lf 123709085556881) (lf 3326221) (lf 1008911882130292794))) (node (node (node (lf 1188963496369373188) (lf 1098994319501459506) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 134702322573477) (lf 2056395) (lf 116561319460892)) (node (node (lf 936828446616682632) (lf 9002893894868871446548) (lf 936828446616682632) (lf 936828446616682632)) (lf 105565935583414) (lf 16443547813) (lf 11275534360)) (node (node (lf 837756402512576650) (lf 1044932977064607794) (lf 837756402512576650) (lf 837756402512576650)) (lf 100344827939109294114897932) (lf 16443547861) (lf 109964049055816)) (node (lf 127554691580040) (lf 121510330671253) (lf 3522847) (lf 13691781196))) (node (node (node (lf 7379454317793297612932) (lf 1098953083654176776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 105015642742935) (lf 14832804045) (lf 1573027)) (node (node (lf 117108257235091) (lf 1098976176351641650) (lf 117108257235091) (lf 117108257235091)) (lf 117111747322053) (lf 16040960235) (lf 123155503644696)) (node (node (lf 8191210140627843104910) (lf 1098982770468175928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1695823) (lf 135256306680024) (lf 1573036)) (node (lf 130303739125901) (lf 1827033) (lf 3547567) (lf 123158993305676))))) (node (node (node (node (node (lf 1204357) (lf 123159530176596) (lf 1204357) (lf 1204357)) (lf 1062944631225090188) (lf 2023635) (lf 3408201)) (node (node (lf 11476770955) (lf 87970325921804) (lf 11476770955) (lf 11476770955)) (lf 1107986125593821334) (lf 778319) (lf 1008922877850550356)) (node (node (lf 117110136283269) (lf 127554087092280) (lf 117110136283269) (lf 117110136283269)) (lf 8412634141899923931268) (lf 16040943819) (lf 138549740404764)) (node (node (lf 123705863954585) (lf 1071961177536184382) (lf 123705863954585) (lf 123705863954585)) (lf 114912858300615) (lf 16980598971) (lf 16912842876))) (node (node (node (lf 4630618117) (lf 122608164126734) (lf 4630618117) (lf 4630618117)) (lf 100617462112403) (lf 14564368585) (lf 3539291)) (node (node (lf 918813498284261508) (lf 87970862792724) (lf 918813498284261508) (lf 918813498284261508)) (lf 138001260109995) (lf 1892581) (lf 105563720646686)) (node (node (lf 10671546503) (lf 801730897383931940) (lf 10671546503) (lf 10671546503)) (lf 114912455614601) (lf 1135037413930598604) (lf 1135030259721961500)) (node (lf 1466531) (lf 53331750395977) (lf 2072801) (lf 102266795671606))) (node (node (node (lf 10134560903) (lf 1004407181514620964) (lf 10134560903) (lf 10134560903)) (lf 29140480991253) (lf 1827037) (lf 3375485)) (node (node (lf 79724190736521) (lf 801722101290909716) (lf 79724190736521) (lf 79724190736521)) (lf 1135011022429913260) (lf 7315693605) (lf 13691387980)) (node (node (lf 972861642219094152) (lf 801731996895559718) (lf 972861642219094152) (lf 972861642219094152)) (lf 15772278987) (lf 9224480056519836713138) (lf 109961766567966)) (node (lf 819747502366670982) (lf 696403) (lf 3522841) (lf 116560715481146))) (node (node (node (lf 110511187370119) (lf 116011228954686) (lf 110511187370119) (lf 110511187370119)) (lf 134702322458773) (lf 6510321741) (lf 10940039198)) (node (node (lf 10403094675) (lf 9003074038853966594068) (lf 10403094675) (lf 10403094675)) (lf 12953575613) (lf 15638257831) (lf 102264782405656)) (node (node (lf 10478164980977407000588) (lf 8707718984583891894322) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 130306155323589) (lf 2023543) (lf 1008918477992099916)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3244331) (lf 16913006716)))) (node (node (node (node (lf 1204359) (lf 122606285062156) (lf 1204359) (lf 1204359)) (lf 516139) (lf 1826967) (lf 3457357)) (node (node (lf 13624500363) (lf 9002812825677532119052) (lf 13624500363) (lf 13624500363)) (lf 11585104751532957909018) (lf 1826975) (lf 15033172003)) (node (node (lf 954862087049461892) (lf 134153036365940) (lf 954862087049461892) (lf 954862087049461892)) (lf 13893181639) (lf 9224444023324234301610) (lf 12080021532)) (node (node (lf 123705863905425) (lf 9003074061943710777406) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092566125297862) (lf 2072701) (lf 102266661453876))) (node (node (node (lf 10000343173) (lf 122606553661476) (lf 10000343173) (lf 10000343173)) (lf 102816619585683) (lf 1843417) (lf 3440993)) (node (node (lf 113809185431691) (lf 1062937482922655764) (lf 113809185431691) (lf 113809185431691)) (lf 9224227824150619963546) (lf 1876131) (lf 1376400)) (node (node (lf 1253401) (lf 8707664933691781955620) (lf 1253401) (lf 1253401)) (lf 128106595131529) (lf 16040935654) (lf 1134999475678314526)) (node (lf 125905692598437) (lf 123709085573325) (lf 3293443) (lf 112162400469046))) (node (node (node (lf 11208351879) (lf 1004396186532397094) (lf 11208351879) (lf 11208351879)) (lf 64325255864357) (lf 1810587) (lf 3506557)) (node (node (lf 114908697059465) (lf 103364025581588) (lf 114908697059465) (lf 114908697059465)) (lf 4228341791) (lf 16443580645) (lf 105563317043224)) (node (node (lf 3959660571) (lf 801734195918815274) (lf 3959660571) (lf 3959660571)) (lf 42336231399437) (lf 68727329169461) (lf 123155906297886)) (node (lf 1035927981061849222) (lf 1990867) (lf 3490077) (lf 927851487286640712))) (node (node (node (lf 92919001325701) (lf 1071979319612260414) (lf 92919001325701) (lf 92919001325701)) (lf 1098981675319459988) (lf 8389369941) (lf 1409187)) (node (node (lf 7748434236364146507923) (lf 855774099891798052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 565315) (lf 15638257865) (lf 8265042148516679974936)) (node (node (lf 10551960982613777399822) (lf 9003056040948131495986) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 130306960629901) (lf 2023607) (lf 14228455508)) (node (lf 1053944578930204834) (lf 729159) (lf 3408183) (lf 8265069196502723313736)))) (node (node (node (node (lf 1597579) (lf 950363984375562252) (lf 1597579) (lf 1597579)) (lf 319503) (lf 9076798002143725928598) (lf 3375445)) (node (node (lf 9887797112474035109892) (lf 6567779558648170446862) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 103916399648923) (lf 1585320401457348696) (lf 16912769148)) (node (node (lf 3691192343) (lf 1071984265401319528) (lf 3691192343) (lf 3691192343)) (lf 13893165191) (lf 13429788191944845590604) (lf 12482723868)) (node (lf 1008911880453079192) (lf 8781650092016033906830) (lf 1711436586065690716) (lf 112162266251316))) (node (node (node (lf 11074117765) (lf 116011228725310) (lf 11074117765) (lf 11074117765)) (lf 8929061901273753084066) (lf 1777817) (lf 3539297)) (node (node (lf 113810124955787) (lf 846766899831537684) (lf 113810124955787) (lf 113810124955787)) (lf 103916399665325) (lf 1892515) (lf 12214992950)) (node (node (lf 84628054252196339615170568) (lf 855774093315080228) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8560262138234951729288) (lf 131407344877774) (lf 98966650126366)) (node (lf 125906229502117) (lf 123709085573265) (lf 3178765) (lf 116560447045686))) (node (node (node (lf 7305658333200028598407) (lf 1071979318270083114) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 103915996995749) (lf 1728715) (lf 1597584)) (node (node (lf 114909770817677) (lf 1098959680723943444) (lf 114909770817677) (lf 114909770817677)) (lf 106115691372703) (lf 15906676933) (lf 86871619387416)) (node (node (lf 12550660251) (lf 103366038847538) (lf 12550660251) (lf 12550660251)) (lf 100344827939109294114947140) (lf 139104664576213) (lf 105565331456054)) (node (lf 128104447385737) (lf 102762974726248130400632900) (lf 3440927) (lf 927853686309896268))) (node (node (node (lf 110512261177481) (lf 666607515399782408) (lf 110512261177481) (lf 110512261177481)) (lf 105015642841255) (lf 8389369885) (lf 13087719478)) (node (node (lf 46732801155093) (lf 93469226237994) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 15638012073) (lf 113259898847256)) (node (node (lf 105014166282383) (lf 134153036005432) (lf 105014166282383) (lf 105014166282383)) (lf 8707854109071898132620) (lf 2007273) (lf 954863188104085558)) (node (lf 95119232770189) (lf 974931) (lf 3506491) (lf 8265069198701746569292)))) (node (node (node (node (lf 1089541) (lf 1062972117002059788) (lf 1089541) (lf 1089541)) (lf 909327) (lf 6510288969) (lf 3490133)) (node (node (lf 95117487743109) (lf 1071960074937548814) (lf 95117487743109) (lf 95117487743109)) (lf 138001528610995) (lf 15101272225) (lf 12886081564)) (node (node (lf 10268893319) (lf 9002758795676143108132) (lf 10268893319) (lf 10268893319)) (lf 99135164195684672269221896) (lf 139104127590605) (lf 13422362652)) (node (lf 352291) (lf 5436465229) (lf 16980549821) (lf 9298167918430513791028))) (node (node (node (lf 13221798021) (lf 950357388916310052) (lf 13221798021) (lf 13221798021)) (lf 1482805) (lf 1007691) (lf 3482023)) (node (node (lf 927820697673220230) (lf 747678905762365460) (lf 927820697673220230) (lf 927820697673220230)) (lf 139101174472885) (lf 1990819) (lf 113262583742542)) (node (node (lf 88520954912905) (lf 1098981674178215972) (lf 88520954912905) (lf 88520954912905)) (lf 5302231115) (lf 893009) (lf 864793393640194078)) (node (lf 8412526040113556504708) (lf 123709085524113) (lf 3424531) (lf 12886425658))) (node (node (node (lf 84122371432583) (lf 1099000916571226162) (lf 84122371432583) (lf 84122371432583)) (lf 134702322573461) (lf 1663131) (lf 123158389325852)) (node (node (lf 936836693155233932) (lf 8781587009179482718228) (lf 936836693155233932) (lf 936836693155233932)) (lf 864796144299327646) (lf 15369543845) (lf 11543969816)) (node (node (lf 1279038238836817932) (lf 1062947375842525234) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 114912724082885) (lf 16443547829) (lf 116561118822484)) (node (lf 127554691563656) (lf 134705007206549) (lf 3227941) (lf 13825998926))) (node (node (node (lf 2885787659) (lf 720657313635139596) (lf 2885787659) (lf 2885787659)) (lf 135802505322663) (lf 16980353237) (lf 1597632)) (node (node (lf 117110136283283) (lf 12617777208) (lf 117110136283283) (lf 117110136283283)) (lf 125908377215173) (lf 16846266603) (lf 138548666662936)) (node (node (lf 8191210140627843072142) (lf 1098986069003108408) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100949364644900102929465414) (lf 2056315) (lf 13423181896)) (node (lf 103915460010125) (lf 1777863) (lf 3178821) (lf 138552156323916))))))
set_option maxRecDepth 524288 in
private def p17766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c50f4029805213224e8c1a313a118f60d1863c937706944dd49bf834e26fa188c1a3062114c627485308a67069429941bf834206fa0dec1a103790c2617883088a8f0f3c2a340ef87a203ba0ddc1a1037506e60d081b8839b068c0e641cf8346073a0f6c1a503d9128e24584a28397068c0e541c9834607220e3c1a3038d0fae1e583ea87cb0f2c1f243e987960fa21a5c2f506950c1e1788306872312341c8431b85e60c6a0f9c1a503e507be0d281ee83e306940f84393891a0e4a1c7c48d071d0e562468394872f12341cb423b834e08ea11ec1a7047908e60d38238846b069c11a4237834e08da4cac1a7132929ee09082aa82ff123c0bf4179891e05e20bdc48f02f505f6247817c94d310b45344a4585b2291228fc48f0a3d29e608d81428303123c0c04a77861e0ed419c4a7586820dda539c48d061e105a538c5490af929be1288253126929b60a2814901fa17ba504c48f14110ca6194841694d714441ba461f8a9e187a534c48b08f60ee42514a67829a058a532c477143918a62a786288c3f0f1c23b861e940f15bc503461f8b2a03e430f49df890a277a056c0ad016200722e9c6530ba6265a314c4770c51125e242849694c705344cb4a61830e28024f5c48b030e27aa52fc489022a05b252ec47101ea287252dc5850b061302304c6430c1117462fe85d09453123c18783b514510f9e21583e694b3028400e43d9878e0f624ffc18f136d27de21489fe8c5303e44fb45af81f2058a000c0010c5216ba2eec46b029a158e24485dc87cf158c1f34a57878e03c41ed49978912265a308c6530c2129562c382b91425270e0d289c294a7110c21d816293ff0f2c4ff43e387960f8a4f3c3cb13cd27fe2ac89fe94a315bc14443e7879611fc1f34a4f823a123c0c181790292051405680fb0bdd293607a816294970f2c1f34a4988ee03cc51985c30269291e08380ff00392916247812902ae0602521c14f146529062098411050928fe1a084628507040400e4281850210541414a3d8b9e18d43274a3b824228e62158144946f113422782ac9403123c5004a0b889e111c50545f380ea26a22f7c06900be007213ac275051e17bc32585f28c2b18fc30a499785a2265a51ac22302950f9e08283e68927107c1d68492946703cc0b1499b891e0b544cd49ff88fe0f9a4efc46b13fd18de21783cb13bd17764ff81150c6e05b42fe85dc946323fc487824f11d928be23d83bd094528b6235842113fe04d431785c58c861712515c56d0ad61302507ca0f0ba517961e585e4945302d41c84a27879611f41f34a2587960f9a1f1c2fd07c5288e29f859694430f2c1f146338c6a18ca50fc0e9046928760a781628b87172c2e149ef829a04544f7816c9437133427c49f7878e27da50cc2250551285e2c08594942b088c4b14a13844a0ab2508c4370289283e329862a941b123c16b8a0b825205ea4f9c43713e528260aa80ad02f127e620e83c713f1281e0908a02940b15bc0948a03844a0a12500c2d90252266a4ffc421092d27f60a885810912046411182cd051e17cc32585d502d9192632586488c3f193430d83da8c3318b44cc46078c3e18d4327859486430c8430c864b0c0d27d621b89f48c37190c30d49fb878e10641ed89a7133127e61ed81350c32192c2e149f787b6186c32185cd02c527d60c2811d0289267e4cf864893e704840a245db8c6a176a4f8c9a102c5172e32585ca93df058c4f6c5d30ca617224f5c11d133526f624589bc93d305540bd41a9805606a24f3c47d05fa0f924f2c5090a5d275e0d184eb13ad27562b689d493a3139c4e849e38866105a4f0c1a701d2097c4df49df88f20f9a4eec56f136710cc27b857c8c07069c13b823d136612cc00681ce86df18a4301436586ca0dbc231451789f6145a189c3130039276e0d3800d0026073c259823c93b3109c20b49d780aa07324eac4eb082d0f8601e83e093a7056c0ac801c93a3013c0e749cf809e07c425881ce8b8f1424270852e89930bbc26483d505f50db61b6836108c516ce2d985c686170bc418549cd80aa105a31ec04f039516c62d8863c9397068401f84df0379130e26182ef004e0d5417d854f0a2d272629384ff89fe140423141c5898200740e284c1003a15cc4e3c12b0511271600981e50475270e28181f093830bc401f84df060d1916178803f09be0c222f2c42907d10dee32285e486eb0dec22583748b7718a42dd46018c8218024dfc541047517fe0d0803f09be06ea2efc6410bbd16de2db85ff012e03e417d49bd88f2109425140c38ca6174a060c0c1001a030a4ddc08b0a0607ca4dcc4e909fa14da4dbc48b085a0efc25149b589160f2c2128416865b0cb419184168a6314242984817902e206420b49b3853608f425c81f293630ac44d7c58b0b1213024d6c51f03020cee0aa801c86230c4418981ce866b0cec1ff833487c30bc41f084db06151416283850508c526ae21a8146935310d40a449a78c5a269632586189347055404849a18b96267e325862c933b122c1d9830f072914d62c385a48a6714240f944618a6a12c429942ab886e05220a5c14f051d05060a5840302810aa615584610551147e09181530301146628c851f0981146e28d85210981266e0ab817a9333121420c8465092d265e08c816c932b03a411c4993833a06a24c8c035014d) (ReplayFast.packedGroup 6 0x6ac246876d0d5e035c05180c90ed20e7441546ad9066203c0d5848d09161dac35680d7014603243b3839f10552d762b08b5c95f3106457c4853891e1cc2419c21103fe214a05ec0450179203e0d5880f03ee20cc1098b7310752dd6246846096e708441068823106213a431e4b71891a123c045804f01892dbe28f82e902f12db6126893e827b04f458f49938046264a019c9c1060e00cc0ef4b6b8862063c50f4b498a560e941c1402d805a031c5a447e987561fa23f5c39f07461faa3f4c3a5075a1fa227ec4fd0a4d2da6214847f0ab228824d1c0b713450cbe19784d100660c225aec437020a289c5ae83e88743107c1d0849496cf039c044801c96cb04a416b818902fd2d8e21580690206050a5b0c1ef03e6021c1054b5f89ea15f25aec56f024215f40a38919806613441978306922f246429e891696b7034c06c837296b307cc1014b5788fe12041854b5584de03a411e4b53800a004c08549618006003c08548bf849622fa499cb051485174e2e985c8919b004c08748c79442043a459c8c7119a24cc12888b2919b093c12688cc918f25844638253124d2b2601a810e82d313a4564415f82be10f40b44b51807a00725a7c383087212525a6c46709292d2e23383ab09292d2604180a6968f00ec01f83e4968b0b242ee4b4194422d045124b43944a28840748b41807a042259fc44d089e0aba4f3c9d5039d23d621389e68677085c47a4039806a00e41f240ad966202b4598817f02fa049c19d4b3d80d6018400e4b3b810602fa59cc421092d2cde2558236966b055c0be43378806104c19b4af795ee29fa599c31701660e42598c153024605ea311c54f0c451876232861c9623045c5884b2f873a2cb619f8382951b049c5464b2b829a297a594c5150b02165a4e1c0f713852c9e1a58462960702ac5818172964b183c32746078c0e0f6a591c41d08de153c552861b0c9a285a590c2031376082a58fc0e502592c7616882cb0e810cc61988325082d139627284e3082d2c6e23283da86430ea419046ef8832107420d86ee963302d40bc4b17891e0b924fcc00503e1270e23789f883fb07f44e14b1583ce1302589c14f08ee0592588c0f30c692c060798b00961f0b4c1598225146d18662e785f68223172c30c410d8222001c0864b0d8c620e124fcc1170a9e27e2585c4e7039d2c2654586490ba918362d5877c8a27106c306449b8116126a000c51300012c1e2e9862a93e327c44ef4b059342277a581ca9d070927e614589f896030a2c09a4aff85ea118a57ec0ab02d52bee089828495f3119424a4af7941e266257ac2cd02a218ac0618a7e95e7143404781f095e3100c20082d3140529560ab8a5495df05441678a5e8bc717ec2f14aed89ae0c1a575c155016e05e2574c14d02d92b9e18d841695cb22a4476824d11fd0a3e14785f98bf21942571c34506f12b865338adf9342125a56ec12102912b6e504863895b318b42cac5cb0c92165256bc39701a20e3a56ac64f0c661262569c33f0b7d2b462b58546959f10540a24a8f88ca10641d382f9151d2b36059801c8c3b18741ed4acb8612135c1bb4ac9809e073a551caa30b492b1e2c382b90b492b165078494958701cc0a04ac180e6052255fc2310a8d2af625384a90a5d2aee1ff8413028d2ae627a84c0956f10dc0a349fb861a27ea55ac4df06152ace20a81488c6318543184ab1823a0522557c2cd02a229fa556c56b046d2aae02481da86430be4236832107b12aa601c8306954f27140ef45b38b661942552c46f01ee153c1ed4aa388ba0de2550c4f709ea0c1a54fc00f02112a7630a85d894af152452b4a9b8ae208a42a3407180e20c04199418182ae060254cc02f00f52a5e00981088273045c1458138952b0d141b94381861a0e02294c4d50a5118fe095863e934f04540a6816a87af269c1eb4a9388d6125c0a68a918c56030c0b54a7780ee10cc27b8a768c3b269431684968c1b0be41ec83570c1a1872547c3d9134a18b424a4a8d824600722caca530b290c7e02c831e894b0164099400180021292545c477142d271e0e089c6837f00fc26f81be86ff0cfc1bf4a898b96180a53ec46b14f92a1e1128280950b12442d64a83944228940838306863b15f417b84ed063910fe1ab843f0b2d2a065108a6d807a0c1a519c341072128b621984f7066e10442be49fb8a560e124f7c56f0af9273e03e802f00660fa24e2c02f00660f924d6c12b0ca7012c20b464b8ac22882321c3031441190628885968c7f049400e460b873e14542dbc35706fe184430542ef85de16da31cc42b14d918d62428a2c8c4f12244f74625891e26b2311c46513f5180e23b8a328353132c0d445fd8536180a24dc1a5139d005600a89c482df12240b741e3890a126a0cfc19f03c50bee17782fa8703121c1c043db878e0f6a1ebc3c707ad1266242849882e712240b9416b891205aa0b8c48902e10e16243838486ff121c1bf4383890e0e0a2fcc5fd0bf1183e31a86228b9f18d42e745b58c8216d2306c63f0c1d038e32180e28bdb190c2f646058c9618322dfc6530b7d17c632985f08bf717ec30244a58c721292222c6270889188e31284448b7f188c22240e38b7e038a249c485092529fe08c816d891205b253ec421092b121424a43e3884e11f41f14a2f823a05ea50fc48b145d27a624789e88993)) (q (ReplayFast.packedGroup 6 0x2eae166856297532c14589430b88260c2a303c46f0c0d158e234856293b705644ed4acb95960dca4e2c0730292077c0ec811f161512b6037810102810c06256801c80830d041d8837680730c044e28039168e01025d3c0a301c12e961d784a297470efc4de4ba18862128a5cfc469092d20c61c5841688e720c421d443f88e610fa5ceca3d02c92e6e18783b506152e6603c89aa869714341a54b97844a2052189c2f306252e560618aee9727110c0b54b91968a082a5c7c3b7166520c617b854910612e361db89bc8c0f03dc3034b8b8b021efa1fac1ab16f507060e0801c862f0e7c0558a78838318fc0e0806101660c5c02b4173873e02ac0b98a9d14f10dfe19f86110b7e0fd41bf428f851e285a5b0c4a716c127460ec89d103bd20a625a82f309760bd44144b898106011405d4b8785120a042b8823a956b00fc55a4b85807606f25c1c07703b92e060d5826e96ab2d541354b7f810602ea0e4c0e90475071e0e381c900a627525bec08f03e52dee03081c103b110e60d081a504050d760d3822f03890d661ac843906b92de614d820496ef08841494b758356082a5b9c0e905592dc60d5881516df0a6c101450189ae140429344d989b206f25b6c5030a4d2d8625885269573140c0f9427b83b62ae40ef427984f609e420b4b45895612e42934acd815e2b32594c1e5055d2c062888208959f13740de4ac1859e1f2242ac48d061e2152555c99f142d01ee40d81ab155601ea1ebc30f0b310e9e1d382f907ae125255cc049039d2a964e2814294f314ac5964a6785e60f3420b4a558132027c00e4a13885603f453c49db8456276608d80ee93731004567465d834e068c143430b86720ccc268830a8cb7196c32e801c885b0484560440384de09a42a0823c876710b41d984a287ff0edc25183ff08060e4422f8178934711cc594441b822e2c02190c41b06411fae1d287ea9177048c5b743c984a22db2038c42700e104f62358a6681c70f240714047808e04f21a4c349134521be04581ec90d70b6452a41a9883a2a920cec19d0351215e08e885690d3088414981e10412095c103483381f220ca40cc225036606c440c4857830a266a42ac3cb13b116de19f85b68c170cfc239860a90a718a4221861e90a3055c24785870902118a427c15702f120ee0c1811d029228242f7483388ca106457046078a9e181a418c42508f22882416c2f509760bcc25a83b71059208e1dd8822905b14bc1c7482b9166235c12088ba905314bc1cb48278542118a412cb610409208e17882f300ea10d4199482188520f9240fc437079a0bcc2b78121082d207653e89a11485206e0d581de90330a040e081c313a626bc1564815856e20360d5826a8b3302bc1a483908b2713c455c443b8b2610ec2cc476b89ee077a1fec0bd0916123c1fe86df0e661e143858b45017a123c39983fd0e161b7c24587850ed617721fec0bd101a103c1fe88150292205e0c686b0902b02f43a980730d61204e24c8a0f02dd203e21d84430ac5203605e877c8edb000c00280c48ed702f42478733017a0b3c168877b0a661de23b3cb1d0e7907f60d381a50561021e04381fc8d5b139c0e4466b891e17f658e87aa8b3b13a40e4453388aa114c50943518092072a10ec767101d05a602480cd89ce072a05ec169017a033424682e908c220ec100c48d0a561db2066c0bd02d21ab410080930356080c5ba80cd043a0ba4411421d843e2032066cb7101161dac0ec40bd82d21ab41008093019a06ac10182ed16ea205c04580bc819b1ab42298455019a0ab41128869091e085639882d10eb1033610a821d091e0d444148731015603321a8c08b0a6619ac437421d90a60b3c3ad42158d5a08040498209042a0d4442a4215891a083c10a821d109e26e442b40cd891a1db205ec48d091e2dc40ec80cd017905a63b2859d10261ab41008093091a122c247820b040605a440a819710322dd40398011002e006c0ec80c50bfa205a0b4c81b044a0a6c41c866b042a086c41d883102d2208a40dc48f05c226ec41c821b1045206628181a70916123c40a819700e607640ef84cd09ce1304114822d13b607ca40bc8170cd708743354817905a086c437459d8d5a08040498813041609ac245859d0b592056245848f0331204e0d5876490230b8414246ad85820af424585ac8cd7087c10c882916e22142298c2cf0e89103627481ca86a3084c246886f041a26e4428420184020adc15e8351081a123424782e10a62083c10d82150d5914c6246848f10aa084410688290cd62142206c40b081a103c24783fd1026083c170881686a307ec1a8853110410d46247835105c2204410a881884031234230820110d5203e42b821110592036174883a8ed71234247804501890806100876b0432087c413848d091e03040648b7110611dae1008767891a123c1098219043e1ab642788250cd7013c04180c48403080410185318432087c4088b711019114628e84c086a312342984201840207dc0fa881484031ab4100881484c70534235816084031d9c356880f035606dc0da81a108aa1144245840f091e111c1fe82bd0402095c1318261032e066440f80ef144a01d402f80cd01b20c24048881d06ee206c00e83510cd51d9e407848b081e123c1fe876b057a09843b3476b8d5a20523b3c147032d1ab640788330d5a) (ReplayFast.packedGroup 6 0x19940a78ad313460fb44cf4c738b5619fa05fc017002204745588179019e02fa638c18b143d31be2c0869898bb060c62e465b88d6196a346c46b08ca196a343cbe30d091986178868d16d21a1a32dc2f10016006c00b80110cb62da43304c6d8ac204225fdc56f17f5315e2c38c568c0f10743034c6b885215bc5334c5b8852316a415c5611055315e247815715fd24ee15e8b74905710ac62b4247916620ac121824712752fee245842f14cd075e0eb8bfa98d315bc22cc48f0252299a229c45908a6105a050c44708921392036c0a100da0382633c52b0fbd319623f8a208c170c3417c860a95b3277c0798ad898c70af41364a39820a28e255fc54f157d318614580f3114d317e1738a4a966f2cdc0de4b0b83b22c2c0ef4c5d823a312a1c5c38b08c1316e2b083e898b3274406d4c57820a0fa262ac2d302422eec629c22f18252fbe0828c3c8c6f158431b4b51823a17ca592cb25134527b632389a29297068c0d081da923b11c452641d5939a2fba0b6c14d027a27b40b6416983aa05a22a0c94b123a09244a3425f8a82097a2e1c5c302652646259857304760a12041c0831321019e03a85f300ce050408d8b50960f11ac0a68b06825b004400d812d14cd05c6168817098a30b446264c4f8842106a626c47717d9176e2ed8aae8c2b11c430a42998856288212bc29904ae151411d4c4b80e60aaa56dc11d15b531262ff83e8988f062c5004a3d947a29922f1c5e303393116546841687b303d41ec4433861e0ed4199c4330665310e0c482ec9883055c2314039820e00e261fc429144130f62b08bda987700340534c3981e230ca61bc47101ea058261ac4f7184530ce2a48bda9863291c5124c2f88fe118a60ac55b1829293e21b8a4e985b01bc0a349658ac22592615c43710752eb62888bac9853139427c4c2780e6051a251c42f094530960a8856294e710cc5394aa3890214945514c2388660ce25c2c4dd1709308612d84c8983f069c0d18280983b133429340fb823603ec5084c1b84061df25b2c24112e129be1e7823a8ca7047c329404b864e012c18d42db8242047416d4a0585b228124f1c431031e10b2271c4e309ca0cb4214830892ef13e42b789e2926b02d45b2415582aa05e2467c977119d24a649a8245049e24a249ac9350492255a4bbca6f12ed3066074899505a608ea60bc01d13a62ca22d7c4710b5d30562408525158d213e08e8187109d304e2b78284982304841424ba588f62e92607c3ab09312eee4f98a7b005e043a2b2c4a709ce15942be4b4d83c20822581c30d1605267e4cf8b4c94072ffc0bf49f181e627c20a5c5810295275e2b78a02851f01540e540a58b020a3a033c11f00ce26a204ec09d014a007244ac39d169a2b4c31548939152243c12888fe906f20e441b8416833f13ec0cf41cd93ae073402984168677224c19d88949127087c10c889282e302ac08c8170955312cc11d43ff876e0ffa058c11f030602c40bc4a9580ea10d423e82fd11ea0eec5dd833301fa0c4c04d8a9489b7136c554425f84be2652606c00f002602fa605cab904150576073815c952305345488498981306840d181d88ff711d423b87fa84c711ac1318c078b9618b424c4813829a204a602c18d00ea0502601c18b136d30064d08a6497ff10dc5fec149028a01140178b668603068418081bc97f700c45fcc4d303792fde1e883cb021d2a96215810315492fd62a08236970b099c5c24a4b964200ec26c81bd041212a40f9c08b03e525962158a4a8073109c01c481985a6206249fc965127e09044bb4bb98b92191c5328a8b01e22ee25f9c999133e2a2a5f8c8210ac901f602481d100f922d645a824b12752fbe4ea8ae697db03cc3134ad3890e119c56944c581ce04221ffc0b507fe062c225844f0722104c0bc42ef898a0d541774a4f949e054c41d4beb831a10b25a7c46b092d185607a86268bb304842b7865c87df17645a7861507de0e125bec46909312c6e0268b1e8c871574214864294f30e7c53c43ff83160ffa55fc419163514062b88abe86c30d8428048bb82a622ea286c50d16f920660d0881885df009c17743438686143a555c46915562e7a5f4c55907c52f9e2348bcc97cb13a44f24be3874a12625f0c20909b2080a5efc4d50ac911062208b4897bb16242c58593135e15b42be435d85ea0bc41bc423184620d722e0c3d1079e08e221ec5c10b8a030c317843c8f9f0eb43e74a5f8b26077a21ecb39087a297a5edc429144d2f6608a8170872b10441ca43d7876a0f5a5ebc1ab04d102461a2809095ff0f3457f46bd875a1af25eac37906ea0d041e14bd385c20a225e8c0a901b92f3e29285a4979b267c2cb4a3f891a28fa182c30507c92d3e2ec80c30c2a18ac5a74ae188d62b82077c22f01dd2c1e583849495bf11ac56f82628f9f0e943e74bcb862a105a5d7c9a102792ace5d7862a880310045594143823603ec0a14bc98a4a1df25e3c2cf0bb92f16004801902112f0e03b8ba687d728941f5842713811f361d683ab0f992f0652a80da977f0eb40f14bbd8902028c29280408a332a6c28c85a493b703ec4ed4bbb886a040c01c4bb98a9218da2abc557157d1b6605586d8976f069c0d282a8974f0eec5d34bb59666274a185c30b0be52ece26b84d514412ec601a810a975f184418b4bad947a165a519c3b11465))) (q (q (ReplayFast.packedGroup 6 0x1be42d489df0c5a172c1e6c8090e9a0f343ce46758cea1e243f1409b813629623c4c7c70f6e1c943c482d505661e9662186c886d30da410547898df2277c31580c314c61d323bbc1890cf519d639286f9021a2bcc4ef862d0b962bf43da87890f4a1ea430180f30886053433a8777056a22a457fc1890d912bf64ef862f0b8a313c3ce4af38b521f8a202c26708092a9e105820317662db24c1c08f104d251e15e882484cf270413346e9968e2a9a31eca010c7910165a38405159e0faa32cc1030cb1178e2f1802a8473123c11c82350b82151462046cf84061d4a07bc6e901ee1b3a45fc8bf128d238e4c1896f0486238a572c0bf091a2bfa4aac18d1585087e4aa821f11352b662c382b095830bcc17a838f017d27e64fc81ba928b2b043a74217842e251256ac25111e1263e1e58c2e918b0b2c3dc40098012006408748c3983e24d405f80ac806f00d401b824690df23340ae41ed83da21bc04681789183230446189530496253a460c8c1118a090c4a848c184a209144604979895607224b3c96712f209144c74a3196ce118a466c005119920fe122883e931300c40dc490f92be09244c2446d867e11b2296c52d0a7523ee082814091db27541a8425d91da097451889e115c9097612e88ed91fe23ec12082450486243c4768b851151258e2c3889389022f3a12ec1bd112626fc003825c837b00ec0e484ab037923664ba893d12c6093c126898913c223624b1c975127a09044b14ad3829e029231ecb31025205fc34289910c7901a60c6806902812b161168546956711f461f43bb877614941ba4a9f93ea03c40888a649407061408e8a03145d2a5e23489a307562b52548c00303622c2a544c42913dd29f60ea828683e30434416826a83df07c457981ef02b6118a2cac4770b2929be0c3811d1421097612e8ace8aa315442a3437789020dda52ec47d147d2936214841681df274c31f80ee82bf11ac603815e947b2d04086490192ea0bac48049cd829e11dc5ce8a8a938b10945a049ab80062a7a4cfc3ab133e268a26ecb8509b918a620c86289337070c14446e981f203cc374497b800a2a5a4b6cbcd0929102614584088e33138c27c40f781ee1c620a8c1511755255e2958968929b13442678a20927f107c1d68b068bb70b342ed8a349267053c23a837f0b92290a294c0a30a51245e23589328be7063409085f28c33299430c814a82f704740c3817a922b013c4f344dd939613745f845db8bb617da486c3d114dd23ce0ea82888813088c4ab4407880e102414248db83a20d42467c177032d09c61388756916f13742be440593822e1451040bb849e2d92008c011002e02ea14ac3c9052a091a1c6c48d080a0e34231445788ae0e3a1e4c8cf079222dc12788da878b2f541e248278546209a416c0e90215078e5f381e28c3b11c45f6451788321872036c3bb00d90f6620e83d88997131c28b43a788ce0e9a015c4cb005520a60638b8880fb00c403e47fb88d61fea2abc5890aad190e41480be869720b405f408f811e0d2a28cc47d0c85144e2408518838b307c0e24487885a27121bfc48706fd11b62368512910b107c5df45578ae2155a17dc26100760422015c02b05f5220e5848aae91032c5c0e7805313990fb623583ec90fb04640b648798dc203d438745018b12140212cc259052e03b44df430588fa0c12409c96d11c2090c4c0473990fa21e4121887a8e6b220c4428245110114ee48b85390a762452342c129170d0866479821912191a0e23588128cf70b5405a8b348cef10dc0c28ab08ceb1ce439a84190c3d1966087801d023e18e21f2c46b15b1099e510826707c9187607a861c8a6f11fc62b416f829a05ba05fcc73017e1a5210ec42f18e102fe10e86570a6e1a0c05f81570d0a0cfc33f818910ae0b540be8659015210845a48631169514de10e85370d0519c603a89aa8a6f1a141ce84670cd22acc24c43cd829a180a1aeca0f16f9087632b821d017f02fc33d421d8cca19d433b821d103e111c090843705e20bd44f98b5b028d087633a83cd0ce219dc40f84b5097614dc00b8011018a111c17882f506ba0dcc1b8808704390d76078849106ba0e645d784988cef1a14248835d0ce219945f1862b018622f432c46758cca19c4248835d0d0a0e9433b811901562a42338c3cd0cd118d6178800b003610a423e8a2118da11f441043cd879a280433b86650cfe215c16a899b0cb2044c3388635051619d415982ec879b062424882f5079a21442d6467181e619c433a4929951218b245ec115029a2bf245ac46b149922ce07885491039208e0c18b50903b28f45454699960a2972346c581090e0cfc592468781e2152463143a788320e9a340c56107c502fe05f8c730d0a19fc1ae86590d2a19941d28a7d103a18b433a85cb0ce229942d486988ce30bc407880f518b61a2a330c8c1041a22f2123c2471166091412488b4817f02fc32b465f929a09c44bd465b925224fa1f6cac515d10e8627c857c86bb0d7432f847708e2198205fc685017e18ac32d83a507da2be41d0465b98e61a521f6c0bf0c561a1a1d0c4690cb502fe6398695017e0d76234868c817f030c342867f031a10dc17883ed10461a041d0862d0c9216a434c8c6f0b2e19c428880a306ea0d74223844f103e02fc33b8aaf0cd10fb6342867f0b520e94341869918de) (ReplayFast.packedGroup 6 0xa1c2b289ad11b6029c6058c1a847305ec2d58a610e8905ee2d586ea816302c40bd82390dfa1d3c40587c90f421ee411182cb13ea03c430c423982f602c437e88570e9d05ee2d680b1816216ac375874505860b740bd844f08be054c11c82dd0f261eac3df82cb142902c62d587450dd61b0c3f387930862061c50f83ff109e02a405887df0fba1f8c53c87c70c2515ce2b9899a90ab18fc42a49cf835e082a32cc0731426196456149c9817e02d432149b995da082a1a2c005068a2b2a4dacb15055d16262af8b5e8097298402543bb81460eea0dec25b037915462c48ac488e315ac2a843d988e20f622b2c4b30ac9138e25384e280cf0bc40334819856620624d6c48b14d22e940ea462591ea09941f140b7803a02dc3124983854a118a4bec48d0ae62f2a1c0c33f070117e62fc814a92b311dc5694937831e2e32454c97d126e09244ac4557865a1c6229ac42908fe15642b7857d129a17645b482f113ee155c15d88a90a6a29b4277851a923328ac53e44ff886e15840828bef105605044dc84fe8a1f143c1a1844b150228921cdc0bf091a31aa1c0c39b070123ce1e589ad139d203620f8ae087db046420f83ad07d91e260788631980222122d9c0f102db04f40b685cb07e61e22193c0f30279012e0c3811d08f22a944de85b3079610bc247856f17f617644f98a7b136a03f405c832703aa012c55482868b670414537451f981a147a2c5c4430b6514de2148561186113fe48c857c873b0e743188b2e880b28fc2c589af14562f2a15cc561150625344f741fd8ade10a41e589dd11e5032e29b82b90ac2055c1e5848f0b0e07f423f8b6906da14d2058c48f085e169c23c815709fe062c4de8ba307960ffc05f811d18ba27ac42780b114122d8c20289830196033c1038a130cde007227fc3cb176627220fec58702ae0ae40fe848f08fe055c1e589f716d200f42ac8429101a2b1c57684ff176628ac2608a7d89de15f24ecc9d9003929d62ec881f0c7118c6318849893b303f44ec4a71872202fa459c8f511660f8a4dfc9bf1685296628e8b58900f06e44034a5785ee0cf41b8487990f209aa519c437184e066450848b7851e0a22329c2b7116d02e608e848f15d602e4329801c907729c428b4283823a123c21b818310760a0c0a98b18940715bc60841698ade04840b449db89d604f24b6c28f050d25560358b0a92232d34148405f823e017c0a4480d8b0e15ac11685508e9b0b0440646538e9a194a0aac155003922de0d5881510f3295c134428f882e27541474809945615f23e3c0f90f8d13ae07c887888a70b740564283823a10dc2b7828313e62eec41183d101d229f21a8c9d3024208944ed8287003a0d440f284eb08a60ac23e3c54f0b29148e218818f090d114629184508f6f040461643af875e29d23cccb3d03b11dbe007811b15cd1d3622d81788e4b02d451946c98af607522d9c5b30b2d078e52981e281732bac05c801c86ff0dfc4d14689856e2f5a18bc317153a22f233ac3470a1d0d761ae87248ae315c4142435d8b520d7221ac43500ea2e6a1aec35d0d910f3609082d313ad0d763cc83cd10ae1d341ae83cd0d121dbc3db435d8cea1fe41e687990d120d740c68c5486bb063445b8857101225b41d5835c8f63047c0a447a9820201a23d2c81f1405121e0d584868f3316a43e386750ff2202454b86888df3000c61d467b873e24421e6c5ab07990dfe323852b06fd0f3639285a90df21e943d48955079a19d43fc880713be18ac31786110b8a1b2416a8189166a19ec05487b1189e29e43cc47b194f21ec23d2c95505660f3416a87a48f5325543d483cd8df20f3440389df0c56030c4b6c74d14c61eda4b1c45d08be0ab21e6c80713be18b42e583cd100e2554169842113ae044c3a689630bb925564aa87c692c7086c54949558df2201c2d48675101210844cf87f88f3b06243ce48b785661fc616982ec8f3b0b5c176468b83c22c0233ac34d0cea1a262d588068d0f11a42c0896c8ceb06e439245db80ea2e9a141c48f0bb2207c5274169886e15f40a38169051106e60dc87e283db0b3c0a541b98ff219d434386c90b5207b433b805f13ea00bc62e818d023a282414681b883db063423581ed0be627cc07888090fe229944d0849283db06344aa874d10121edc55785db01861e7431580fb050506e63458689031a04740f6802f058e06e408788bb1003031c367468b8cee017c4fa802f18ba063408e8a09051a028c344810f1662317c45d468981f61a2c344801c8f0706d431f46878fc61a1c33a86f9116e277c31580c315de1d3416b81290c5a17c40a7846b182608842d4895510120a4c0f08783057a20024aac58110111a1e33a87e30f6e11ac45b86f913be18ac31685f10b96192416585a91012052c50b8a650f06088434348b78f3a245c37c46758e4a19d43e348a98576258a33ac6750fc51ed626988b68ceb19d43da82d30242275c609822f1776063436448018b9619240b2859701262c023dac7b50f6d0a0e344868b110a2df43f88399074a1b244008c0506820f5c59982828f6b215c3a6876f82320b440b680f10d9225543b746758cea1c92220c4410c0519d63f186750f8d1e263168b4e8ceb19d43c487a995fe28023c4c6750df21fe43c482d3044a29044ef862b01861d344d388bd0152200451986c88f13)) (q (ReplayFast.packedGroup 6 0xade07a841c856728244e485ee84cb01cc13282b7056616b215bc2bd056e1efa132c265075e0e7c05382bd02421c2c39982c505d628421d7c3af073d058e0b1870a84cb09941cf82bd05670acc3bd4453829a2ce431685cb123a04f40788c3d037109961cf8453057a1284296835d0ef21c2c0a782648a5b0bac27f426584ca1cca250c1630e021c4c0a886d0891315240254453857a0ebc385818509fe2a7c1ae441d98022e7a1d7c2bd0e160af40b1c6df029e11a421089df133e2aac31687810a92172c0258162873f01cc2d6428f879610a4147437f8ac22a221a5c55515350c760a688b4861710a418e8ab2858b03c4082813d02220d72132c2cd15ed098607889f701ed04062b78121050d038e4f381da80e701cc071408b873e11dc2c0814f06fd01ce2d5871d092200042d586030bda01cc2d5842f01161d142fa818b07fe11e42b08ba31506129c2548bb3129a14b2045c5ab043a1d12039c5a70b56099408085ab0e3a16ac1618073011601643f386eb0f7e11dc08a8261134610743ee87e30c4a18dc3ea80f10846170a132c6130e3901ce2d5808b0bda01cc3b2414388f2259208fc43115b9022e2e985a70b5612440008603092200042d585ed023e062c24e84a10116050c1f8874504c21f9c5c5865884c3053432785cf02c603c407a860682871f9c3a28b8b09120ebc3df85690fc5047e2d584910002180c2d385ab0fce17b42d5808b023e10bc50f8491000217342178a1f0696124400085f508f218dc2b08ba3020e2a0c2578452823f169c3a287e7029a169c2178a1f07e22e2c3ee85150b2e191c32780c30b9e269c0b280a90126036a045c5ed0b56022c0c786ea8117022c2488001020316ac301408b8bda169c2d582c50dd610bc50f834b092200042d381410802052447d814304c20994080811f0afa0c2c04546598b2e14543ee408b8282040432c852314aa007406d808b040e2d8450d4659895e12dc60484f882df05340b7816b05922bea320c9dd0fa9107620e80f50b87170c532461389220002307c3d710a9038e2d580e28c0f18dc3f14603856e1df22e6c1290b9a17d63ee87bf07fe11dc0a787df0fc60f1c34645ed8b561b0a2e9c5ab0e3917362b7842f09160f2c23c82b90ac226f419889ee887f0bdc3028649087d16764fe87ae875f03d423b814d02c617342e8861b0ca219041d74569972a2ee22b3c11508422a4a2a6c0eb0469151e52d85470a3511b63f4846c85eb0bcc17a8a708a8b001c11a421383a6084a027c0c9009d084e26985450d5905de2ce8212809f013c0bb8b7e8a8b139c06680550a89152e0188ace8a8b014c4bb450b87962932153c48f1889085e10b889b041a226210bc211042d08f6153854504790e2631f8286843f12341c4882703e5084e10f82130422227a195c32b138111d62b6827a88e71c54165871088db1fac3f783a90fed111646287c887f31a9c05586be87ef142c2c643f188ea11dc3ed430b831e01d41df830a875f0f1c1ec8a5708890e0608484c516e50d5e084863f18a50d060c48a0084eb0ec41a08bb5147d09560748ac882332ff40bf4001800202c63be85ab0f09000608c80010b561e82000c1190b5616a440580010162053462686030b92030c10d89a6825f2d0c13a8b408233046405880010fca038c3c9814d0c061724061812f030e1f8c2e8865108f23134164842f117a1f7c3618255087615244e28b4304eb049460942558a2214543ee80a3075d046605880010fca1e4c3d58c5101c7169c3f340b181621e1405880e302321bf421b86cb17d61dc208cc11901c602c400082550b52202a12ac7b90f4227f43e4411981c602c408c86fd04aa1b2a08cc0b10f42038c0588119000105ce3218bc082331bf408c835d0f7205342e985ae82331ee408c86950d220ad40a686cb031a0bb41648771189601cc32c811b023e02645e080e1015e0e6440181730a561ff45818a950fe509560c6805a826f274c00e89af165104d647f82e912e9038e3f280b18b4e16ac3be87e70cfa1bac33f84770eca1b0c5b5818f1586312c03987dd01e2046c08f851514aa2f0407080a907320edc1df80b10fbe1f5423687e281632dac3ee818f126e2e8c4de87df0faa0e6419f83810c261814324847306ad000600085a90162000609a85ab00021e82052c9af1369012e07880f517b60d72000c1350b56202c02581350b5600043a7408181261a2a02dc2b50fe1000e00181ad12a9008e2938824800304bc3c286cb0312162c3e485810c0e0d7421480010f7204a416b856f14162cc44df8284800316040a786930d1e11dc07981170516088c16580a5146a09d43b885490a9615342fa85f70be2159c1fc83f107ee15a44d985ed0b8a038c2e7860f0c8e1fcc12a813702ce02042cb802300b600022c5c2b505aa310a11cc5150d8d04d602585ad0e8a1e4c3f381350fc6061e20e8852826b1f9c09a842f0d860ffc0c58a1f188e1f7c3ee87bf17160e7c2958932826b1f9c09a87aa82f72fd45a1413581e6045c145847908ee10bc361818b143e300c3ee87d50a2a108c09a858b1491012e02585a9009602c62d387e48097012c3c2860d009702c402586fd0fca1d3c053c2d7183e123c3d2404b847205ec2d58745030e0b0c0908431091615bc40f85d9009629ec4f98283177600bc46683d101d2) (ReplayFast.packedGroup 6 0x3f4359865510ae195c4fa8677005e10dc0c2811d091e0464173825d00ca279c00e821915d61182056c009003227d40788857030a047451c835d01431064366841d0d75002600c806b030a04742358009014228e4065835c8013006411f8677030a0474625800902f2054c33682b2801300640c2811d1896272450480090cda18e2050c677030a0474050817902a619cc15940a1823a06144e48a09001219cc31c40098cee031c06780b5139204740c28823189627d40178857091e1244004810f015a2ffc0c3817f090602841ba83090c8a12a40f982e70d9d028621b8bdf09b226ec093856d014215f20c3c437096615ac296417f818e00bc5fb817f07ee1434231417f805e05fc1738be082ff0b1c4c486ce824f11441638800819710640c2811d147203ec13289f50cee00bc42b84911896208c15985a9034e12bc25b81a1034a12f425f83090aca181c29789a50c5a2be41cc880102f2113c22f839308da0dcc294837080d7029c00cc127019605fc210806b0032277c31785c508361ad2093c49100d600640cd8a01024e05fa065c0cb0f2600662d4801900d61b3200cc2d905aa05fc4ef862d0c92172c03580cb08d61acc07983e5030e294c2cb854906ba006411c42d982fe01ac06586b3122e1aea0abc3cb14b90066214847d02ae00645a0415788520f2c0ab847d0a3218d45a08123080a147a147c28f051105fe035869c822303e42358111143905f61d283ad0dd901b61d583a50de501ae036842100d6032c4ef862f0b8a05f43c9841b0f5505f6065806b00da2a1409489df0c5618440be8a4505b2280405480d1016a1184633817f074a2cb41c188750fba0cf4428417f98ce11843c880f302fe237c08684290ab211fc5a18c1282ff0eac3e787d717d2043429f8bc911c905f6036806b024f032c3c989170f7d01b6375806b8b520624065817f0842277c315862f0b8a01ac0ab82d506821ddc0be80a9024e106c05480bf0c2219cc3cd80ad0a560e941ce83850f2e0c340368794824f277c31685cb0c5618443c587bb08821eca035c17f019601ac065812713be18bc2e28421083618b4324878f0f460adc20e89a315160d740788c330f2d049e4ef862d0b96032c235878b14861e9a035c06b024d05fe36f858b01961b7c035817f05921b8c0c4846b0dfe1b9c3708581146a1b742fb85f10c66191c24989a30de22f0c37a417f81961b7c03581890622032c598823508d6145c05a817d02fe117c2098a290e4a1bc4249862d0c921bfc37389a30de9145e23086e70dc21bdc165822312ad144e32f89688623032c36f86e300d7062424782d7025215bc49a8a0d0f3a2cc4609845b0d0a0af431e8259035a01ac4ee82b98d92077a03bc4f700ee30d41888b82824f062416b8a01058e0bb2065c2b90c4a15c44358659024e032c289886b0f55144e08b89df0c5e171421087e30a2e03d42a481330eca01640d58b0b12c209ba181c26516e90ae631281270ae20ae432c83030f7d0e6e4e089b88607156c132839b13ee2da4214810705e219f43b281ab0e9a0c0c3038543112612ac4d983068737156c132814f13be18bc2e2862d134a172c21087e30f5603d461b83d9022e04cc04982f70eca01645518a2d0fba2a3c3ea42b98ae2049c247812905720e6c3df42b98ade0f2c4fb8b6906fe0ae408384d10aad0e6e3128659024e277c31689a50b96053c2ad82650fc603d461b83d901260bdc55187dd151e19043b243038ab6160c2c286070b2606cc40442b98ab627742b7865d08fe2da41cd837f05720c0c2788a5b0a2505de0bb82168cb3049c3754625824e1df22b8c12715090a4e114857081032a2c040854901e208841364081829e2c4c2c0859701020a4a303c26516a9100e13284028c07099400045f584ca2e0215ec189057917b61328a188a670994299426d84ca09b2137c26504dd09ae132826a84d3099413442c784ca0b1a161c265058511c62c1847087fb09941fe4405891a1012287c4a90a1d144e13285128acb099443c4555824229d2141c5d9050514b61e8876e879f15b42b2439d88ce0e7215cc42905710af616b88c284bb08fc12e418184ca06d413780350405049e2d481270f0e1b34235826503121e7462182d50dfe10844ef862d0c5e172c2e287bb0f961dcc08b814f0356174c0b081330126016462c41278bda10844ef82bf0c5e171415e86b10d5e06040d58a050ba61adc093811709490af62f689df0c5e171415f842104ca06243ce82c105aa0af408b852d0aaa1d6c1d781ab0ba609ac1378b55026620b425983cf0ad60164214888103b115564ef862d0c9211ac2c08a230aa917b634e846b04ca062416082d50dbe1b9c36e8581035617b437a899f0116107c37b8a770de117b60518bc304161bc42888bcd0925174e13280f101ea09bc2e6c56106b9170e03b876a824f0b540d58b0b13a2049a2aac9df0c5a192415f84211752058c20e89a30d0e024c025851112761da215ec9df0c5a192421087a7083a268c02587ae8303277c316864908421aec20e89a30579049e09381808a5b058c3bd42c184ca0bb215fc5490ac2145c1ae426584ca0afc160877c82ab047407d81548233047408c8a2e89430b9c05643af80d62a4215ec04b0d8d0ade20c82b684cb01cc13287e500e6099415e878484cb0e7c13282bd0f0d)))) (q (q (q (ReplayFast.packedGroup 6 0x104235804b01021ffc07a87bb155e030c3158c0e81eb012c366808100962f1c37f818d13e603c4167816c81030864025c0410096058c033808101ea05440c684ff152e16743cb4151952e1b1a040c0410096058c21089df02a2061c315862d0be2172c324808082c7058c0c380f5152e1b1c2f9818d0fda1e244f941878842245c4cf879682c7019c2b08b5d01ea10844ef841d0c5603c40c340f5952e1bd2025c04102c60a0c02580190e921cf44d18223163a17e2025c1630506245c025801901ea107c4cf874881eb006407a86aa82c7019c00c856102c606ec02584ff031a1aaa0ddc0190842277c20e862b01e217c413682210ece052a0b1c0670ac216040a7842908d62d741bf804b0842277c5d4841d0c5618b404980f10ba617c432483e904da134c2cb89c1007e14444ee88690375012e00c8a970da90106033847d003211ac28c81630096259402082bf0cf21aec54a87c104ba107c1d68b070f4d0afe235801900ce058c025804108fa259428c82bf0d9a1a5c54a87f504ba124c57a87ba857f019c23e89650a3222cc15f825d058a1b1215fc8b3058e03c45ed854911060afc55542c782da107416682bf883e1eb212ec18d00ce0adc51d82c90b65010623e87410ea21aac33380a3031a2a543a3841f09260eb4343862d0c5e144432486090082285c3a58549061a2acc18582f7063e1002025c16300ce0afc0a6825d0f961aec37380a3084204544ef82ab152618bc3c780a90b8a1584559804b0266016406e875b06ce0c0a12ec25d178e1bfa12ec0671166097437882c5883e107461c8aaa857f00643a0875104ba1b5a15bc18d085215bc0908beb140628ec07489e113220e82097c429025d0976210841d09122aaa0b1c77b00ce0acc16384290d621e1c15b81630eea06344fe825d17d61de215bc34d08d62fbc2b08c3d08a60f8c07886ff0c621bc2159c0190e650aae49489de839711ac24b81cb0c550a0e00c8736843300643a840678b520d7410c814d00ce0a0c31486cc8507019c04d86b28433006403386aa8397030c0a6821881df027c04c80ef14a9019e033835d1066072c1ae8067133218ac061814d013608664cb878a839716a41ae8067133218b42e5809b03e6276a033c5a901360d7420c801908d6072c0c686670e6e1d4407c854f0c3e0f6c2218621134a186c2e8862d0c9a059c24a8b4b09260aac21d809307321d243a3806714d5072e00c84eb0e6e188c3a841a7932e1b8a0b7c031005e09ba04dc46b06ba106404d81a7039626640b7862b018605344cb86b68397006435541a78506026c0d3818d086e11ac1ae8419133209940b7814d0396121c17682c915ee1d620e5c35d133218ac061814d132e11ac1ae8419133205bc3bc41a786ba0a0c4cc809b083211ac0b7835d133218ac061814d132e266431685cb063a1b8a0b7c62d134a069c31580c304ca08941698af1150e15bc154816f0aca275c05487b50256190c40c81cb096208644fc4283850610dc00c8733031a121c39842ab892612543a383a507ae1d2a0d3c1a703421592141c35d083211ac04d8283092e18b44d280190dae0afc39883af0e66194c0d5882d04dd0a0e1ae8419003211ac11282d3140e125c31689a50aca1b5c1698225080e14cc2b78a8715e2084c41d421983ca1e0a0f6cb850a960502088c24f114503d62f9874681370d7404d80f5022205343c786290b521f2a088c0f500321d0207ac09b06ba07b407a89990c56044406186b3155e1e2c2d481f281eb026c07a41f3886e063402f8beb0bb22eec2b789f30026001c00d80e907120f3c0e541ed81360d7407a89990c5604445ca86e081eb0d7400c81110e6d026e1ae80f501361aec00c8741029a266431580c303da265c3d341ed80321d040c682c513e5026e2d480f506ba006404d86cd0d562fcc4cc82c50a9218ac0c3c26d0be208840f6409b886e09941ae8419031a1ea402f80fb01362664315862d018617c42e58649155e02045f589f301e229943b940818f7602043bc409b829e0d7420c801908d6199c3a88669133e1d2404d81870e962b341d880de830f16041d28af90e6618ac31685f10c920bb42cb82c90a22244207ac5a906ba00640c381f3133218bc2e2862d134a172c31580c3050610641e3846b090a1d04373814d022a269c07a83d9186e04cc0548a53012601642df80dd069e0ec43e141f3803207cc4cc862b01861d4457786fe83e710644cc81630c5618b42f885cb0c9202020c3c35d030e07cc10c8019133218b42e58419078e1d04373814d01ea294c44a418786ba10641e38019029e061c10c8999112a18b42c085cb0ea20c7437f42838d761b3415b869c84330d7414187c30832266410c862b0c5a17c42e5864901021ffa141c35d050600644cc862b01861d0445e86e68507106400c846b133218ac31685f10b96192410c80810ea2114c37f408184ca11ac040841c84331a640b186fe83e71f140c3c805056e1bda0bfc437023a1edc15580fb0171006600c80090d8631743b2415381f22a3a093c4b5097614bc5604119820a15844158bef138209ba067c3cb0ab22da4196857c8197069c0d0826a818f15d419440ad823a060c504848f0aaa207c14140a180620c02035cb85139600ec46340098b5200644fa8677005e02b45fb806b10ae002407880a106ba) (ReplayFast.packedGroup 6 0x71407885f504d215241108958802301e402d8011079a28140ca401180f21abc02d86a50022069c0ca401185a60ad4053801100c601be033800080c704842b9856f138e280c11781b3086e2edc03181df0afa01bc2ae813680c7280c1178bb709ea15dc4d781690206018a04ec581038e2eb453240798d5e1a9409a80410396035c03c81ab0d7211140e285d30d3501e60c281ab017a19dc03c8437023a03ec27f84ad00ca02e44a5827b03b6129c25884b50ada27544a38527003a05fc224809d07860d1205cc0fb023a10dc05e82650aee15d40658a670172055459d8b2081af1abc0e581ab0d4a04d402080d70f9206ec07881c483971a9407781358d960ad435286af00ce00641e58135017a06ac03b8561032a205413782ed05360a7414f811904060d9437c8b61161609ec27b8a98826b1a940e582b500ce1acc09a8019039e1aac35b8a6302da175407882510c9223d411c843a839f006435b86ab07da1b120e5c6a500321adc16886aa838f16040a781ab04ca24ec102809303c2273458985490b9209ac2f88b76838b186440e82210a9209aa0ddc1ab0bea09a42a48221037503564e780d483771aa435c82cf12b106de13780e904d506ce5db81af035a04da03cc0790ced069e004800081af035c3e4417d8dfa005436b416382c61774398416380321b4c00a86da818f031c61441518e9e019c380411996f209aa07ac545166d03be020800081af0b2c167873a81a31c0438789fd0e25015e1c88393062a2792028c36706d1012e39085150e55005e36b873d16221cda006c017001a00140098062806b0e9435040118022190a00ac041056a00642488015032a016c17680570592313434e4015802a053401a805705561b8c1688050806b00540338041014a0ad4169805b176e061c214804b12f600d42bb83df0dd20d5a025c56f138e2edc07780d10a92154c2ae80d50a22035c21d864f0c662df444283a50de2012c37b40d7829a158c10d856681ab2edc104820b03ca079c0d684c10c7e15ca068c56f08520fa451389dd16be27040264015829a0054068805705561a72068c491003200540ca805b008100560a6801500ae0aac36e4057814a072c21086e0802b019c02080a5002a03c401a8549027a16542e8862d0ca22df429f843a806b15bc21482d3056a04bc2be844d08fa2cfc1c081e7007600d460e820a802b010415a82d300ce029402d8187002a157402b80d501a2030c31589df16fa0eb437840d588520ad41698bb701460c145f081e503ce18fc1188c1281a315742a980d10166111c41084dd09b60132068c14d02262ba410d816a80af0ad416985770aba154c2148bb700b6034460980b3045e111c26e805681a3049402b89cb0a960cda059c56f051d00562b7842905a60ad4280812f07d2289c2be8a37167e272c268822f002a079c026809f038902960338033014a04142158561023202cc5cc8415136502ce137815104d902960338041006601de08282650ac213fc4b2826f04da0ba40b18b3e80db0b443bc403380661a742488019006606540a682c10592158a031cbb7182d018641480d505ea295202bc8f5009a027c06b80990626034c19c404d8406082c0f38526806703d40268033059201460a6846b0ac6069c061862b09262df4378839900ed00ce02680f5075e019c2b080cb008210a4132814d079611ac160818700660aa451b8963102a09b413580ff03662f74156845502b607bc59e850900c215f40ee841109360e5c028805704cd01460a6846b00a101862b084291442032c0a683cb08d613dc550827500af015c0be8499141e069a02bc34d08d6114a019c561019610a4132822d045600cc02b81d903b6018459e84f50b26274c5ee81eb055d015e2b0842904b606cc5ed83e9060e2a845c1403387fa1584214803300a611d42be40538aea139c0e7805300aa142a019c56108520534235825b0366074c0e88bdb07d215f4019841100a3308c1cc84990c56030c0d3846b093218ac06189a7029a086c2b1404d809a0b240a685630db9013603385610196010421480f504ca0f2c00c846b05da01b40c38051146e09b41358a21020e17fc26f80bd03ca079c0fb8a47145615442be84c109c6044c026804701ba0e6424c862b0186085457440518ea610a41e583fd038e01b4152822b047a08b40c385610196099400c81e503ce058c13780f1020e291c0528519157a06dc510844b00ae02a402880b3008a034419987e9042a1a0a02bcabd029a00640dd857d082a104410a8057072e158c03187e90db21a0a0ddc4f3099a082c04980d704c60e4c3f441b78a3210a41e583dd09a20bfc1cd84630afa035c0648395011d061e32180d1024d029621483cb003a029451583190afa142c27084ef009a061c5598a210a4e112c105839701261fa41314187860e028c1b6820a82c7079c152822d0ac2032c214826504b606d40db81f717b60fa41cd82f112320292036c5610852099459f82a914422894078825b0ea6080c102809301ae028c06484d709fa0d841318adf07261084036415184b63122043c371010e0dca07ac04100ce01c61698225050214cc1e5856106fe084c135404b876a0c3c038860e8083012c3e5804b00ce10a4020806700321d043e183ab0a2a2df431685cb0c9204f421d8549010303c421f83e88097)) (q (ReplayFast.packedGroup 6 0x18452384c103d2080a028c0a31642024406f8b5300a21584559404785da00cc02d804d01e20b242d58047026a01043fd809d8dfa189c3a7404780220bb401982e500be02f402d804d059216ac0518439008e06dc0e240478ade0f2c21481070ac218d423e851906fe2acc1f184f911e612c425984e501c2036c2c6812b06be28c2019c05f017a016c026801105da0b4c023815500660ebc0d5809b085203fc062409b92c2042c4168b1f07a20272019c0330b561dc2019c011008e055404d82ed05a6017c05e805b009a0b24033842901fe158401981ab017d011e00882ed05a6017c05e805b009a16ac05180a90ee20ebc0d58203053609ac2bc85770ac2206c0ed827b0216011c1e889d481530044051809b05da017c02d82c900ce15845b8816281371c24008809b02aa02a417682d300be02f402d804d075e06ac0858429018b158405fc81502320a6c5b0820304f602642ba8053025a1e6204dc5ab0e52004405180a905da0b4c02f805b009a026c2b08b710e11026e008810b075e026a054c2ed05a6017c02685ab001e0f44072822b01fe027404d8728813b02f40d588150af215dc071405f80b60bb416485ab00be03bc09a401b800e006c074838881232964105405f80b6013408683cb1356004417682d300be042404f803b005e080c58580e101b6079c14d876d043e0f7c32d875480bf017c000805f05da0b4c02d82c90b56028400bc01502fa1cdc39e828b002d01ae00a873080bf16ac39481590036013402d89ab00220bb41698b1f021a10a41e58bc512f60b2439581dd014611f428c8405018a072c06f80db0aee075c0288a2080b7013404e80fd020a0f2c1e9805b086e004402f85ab05da0b942b785d902422b742f9842d00c2292c06f8091069a11f41d8806b08c2014455989e112da080443985e3109102461e0848d12da30640de8b90810f0044043872a80b7013404e8105028a000408180fd00220bb4169843700be03c4164809102aa016c05f81270c860ed405440918146176c21c8091015311ac0b680a90cd21d1c56683ad092605043a54145809a027400882ed05a610dc02f85ab02960514394414b80220554332805b820603f4082801d14aa07941018be1041206bc5b08b45132a016a0a2c04d013a040c07e8011086e017c05185db0872024405486650e561c7c566846909260eb439181418c5618444fd409d802210dc2d5809d00ce050424387708123028c04880da828301bc04ec437002202742438708813b16ac394872b06ba004402680f1010f1064232870f157e26943168b4b09261c842ed871e809b0bb416485ab010e013404e8041000230f42b0826d0442202c3e4814b0be227b43fe4135826a1ca204ec09d009a05ba09ac1b30e55027604e804d810e16ac026872900021584137807783561dc2026c087009a0bb416982c90b56071c03b856104de06ac019c033014304d437f403380661cc203bc077002a05f439e8c610e6d01de3dd86ff0f461d4421e8c4e80d300540be83e50e6d0136008842900ee2b0c0348141028a017c050807502360554030839b07d215740f6804c838f0bb416980870592071c39581cf03bb1cac09bc4690da21c0402581371671073e5ed8c3d0aee072e23487130da21c3c3808b390516203c5f3853d120d071e0088ac30e1102e617682c90b5602e40dd816f8b560bb41648729017301040d980b8810f05bc17682c90b56021c0e2c72903770d7437e861502a1021e0b7808705da06de02080b9059206ca0b7c0870139035e38b86d116461c3a04ec2ed13e60b92043c5ab010e0554241816f01ae004417681ab0d120274137822b053a0a7c04c857715ca2cf440d416f8b56021c241815505da0b4c0b781b706ba019c39587130da2270c387416f80220bb421b8ac300d205040a2805f023601845f081e505460a8457285ee810f004417680a3010e02742d580d781361dc204ec1ab16de1a2204dc09b0e11024605186430bde274c0f28090810f004405182ed06ba0b242d580a102a2027404380da813b0d742d580a105da0b2404e808782de035c043416f81520d7423781b700ce1b440b78b38813b06ec00880a301be0ec417684610b560b4c0db80670676074404e870e837701bc38441b780021ca2050c011014610e41768437158601a40a0814500be2f8408d81e505460a8405085ef15ca082c1b5812683671c5c3688c250e01069e27881dc832b1c3c00c87a0802316a400841858856272c5a38acf053106063dc80090e2505fe37e80090da105be5078bd882ab12bc0d081a5097a149c102407996c201e209bc80f17cd04d62ee875081f71cac004880a8023004436640d781ae1c9c30e86fa81af019c395409d879215e404e40a7814e02e6020872a814f0004393409d8aee076c1e7827a810f1c34033879e80f706ac13781b716a607c45d88181157224ea008c5ab002101e613d84f5009901964b180870551018e03287b080b7274c4d881e513b100463528011008201e42b786af00b6018c09482d70cba15cc077826503560a4c04e807b0a9215e42af87c9139a116426081c70126140c101407b903627740b7807a813b06ac02084770aee09bc078809d0d71018e02d86a500220104357894501de06ac3e481c50ba61bf202dc6a50022010403c86af014e251407781ab0f92) (ReplayFast.packedGroup 6 0x5400b8023005f0534016c77505561b7a00bc0150046163c02082d308d200b42a4816901e22ebc00b402d88d2002c00b862d0b2a03c440b8a3a8047002c39940178016124c35885f30efd0056005870a802310a42b783cb0ac20dfc0658011091e0b5c0948c6918260a2420b822700aa02cc10981fd04de041c05b40118b1e01c40208b5d00b5002e2d4800a801b056c0f28ad88017005c0118015001a0ad41328011091e062416b82bd0252283449a8c1f166227a4342800b1826116c12c863d167a15bc4d981ad0571008e00682b50046010402d4023802a003415a8265002206342f989f303e60b9c5018979056d005600a800d0c06005400680730e5100560088023000600544e4800d0012062433184a0804700540048708802b005400bc00d00e6180c3944015801a0ad4020872b001a0ad40208265008d00362d5800d01f600bc00680110312310c00a82d50046005c164802d0e521ff43e4805f029e16040458647100617c405a829101be036c0f083b5040601f410b402d802200346218009002a0b540118017005900be00680fb006600440068c4305aa0b5c16480150046005c017809302fe1ca43fe87c900be1fec0a785810116191c32788030be2173c05a829102ce07842e981ab02ed00ce2348011001a310c00482d50312005401180171392027c04c8a8d005e024c0bf804b0e421c5c21083ab1696160431686050c920d641ad859105ee0cfc2a48723016a1c240bc807b089e30fa017c0ef0066029c016c04d02fd005e00889c90cee005c615802d1175008e25781a1097a008a00ac011001a062462182d705aa028c00b8015014e00bc0d587070032202a017c0a300a230f40174015801a00440c48c430146005c16a80150066014c61e807700a1014e008800d18860b5416b80a3002e00540198077005d00ce0778728802f004421c8c4313920b544fa8c2b149e317452588ba802b00440518439001a062462189c905aa002400a803300a630f400b805080a700440068c431392028c21c8015006611f4214800905ae0b540bd817f030206542048716806727d407e8c2a802b00440068c430012028c21c82d705aa0d7400a80d7005e005e0d58708802b00440068009139206244fa8a4f01e2021a006c015002200cc0c8880b00a6005400680110066064400b818d0e9e251437e8b2b0baa192402fc7fd13461f22029c015002200cc0c8874f002e05340298033002206340c880150dfa00343fd87fd062e200c03087b900be298c0d585d50ba6172c0b0809300f224ea030c01105a608942f68a871482258c5f28ad680a7005c0008015802e00540198011031a1bfc4ef862b01861d444d3821b01410056034801700ce15840208071017a01844ef862f0b8a18b421080110066063400a8429001a1cf43a481170756145404081330e6201640d581d900a6206a034c01700c20044019818d001a277c31685cb084200543a487370756145407981e280c3005c0088033031a06440be4017802e004401981910e510136210804b0e421c5c1d58686808f034438b40178e560044019800d031a1b442108b9f0c56030c0258701026e04545f3821b172500360088033032201344058033001a011c0268017002206444a28477031a018461e80f1013901864a281ba805f02440098b530805005e026801100660644405804708ee0044019800d030e013405184390322063400b82d3161e089403889d70bda0d74095812503ca00740da826b04d215dc017803d066e019437783b10aca185c06186fd02a222f44014017802200cc0068187009a028c21c818d00be06ac49d83af040614740f2801704d609a42b0809a80bf00440c88770809b011c0068011014600cc0c6804100ce0f2c21485610c6a11f428c807115660184026805e80c302f421c81ab127620545ee820306c2260a026c011031a01aa023c0110066064439480110066063402d872b08d20044019800d014610e40c681870da210845cf862d134a1c240d5893b040614740f2801704d615942e64017835608b41158b3d14bd00360088033032200340778729002200cc00680ef031a016a006c00d000200340268011014610e40198191031a019c31a847d008e10844ef862f0b8a005c3d180f300be0b4c097855301aa11442b981c3022612940d34017806600440c6800d00ce11f400b82d3025e15240304017802e0042023c17d0dfd0036008803303221ca40088033009a063402386d10e56108423e863508520044051843908d22e7c316864900d20b4c09785490aee154c37480d50a2211442c885730afe003431f40698e0210845cf862f0b8a18ac06187130e1e05c416881390e462f6402c83b117a1011e0088033031a0d740238998809b0044019818d03220134077870500b7016c234872a80b71b443808421092e18ac0618aef0e2d0136384804d08fa0044019818d00b60b4c097854900021dcc030c01103220634034405b8e12000438480110066063402d86ff13be18ac061821516561cba02fc7bb0ea20b44050405b8e12004401980178322063400b404d802200cc0c8818d00de0d7402389990e09011e1ae872b0c5a269436881a90e1d00ce02f80bd00b6013400882ed00660b942b7804703560fd405c83cb085203fc2b0837f0b12032c13584f1045209dc13c81d905e6))) (q (q (ReplayFast.packedGroup 6 0x16d42dd85b1004a010c43b88d70042130c04a88d1069a0d4c19588d28087049c03480470186230427d80d5009e01fc13281d70086091426188c91396074c33040438e72008404a834d06a60d54409832b11b9009609380c311820354027807f00d2011c13281d705de00940308251048621ec4b58131139601740e980431291018609380d5009e009403480470186230403f806112fe02541a683530656204a030c265024e092c4ad89cb03a6083445f404f81961cd2024c13d02c100ae005802b09a2133c26684d300e613b42bd84f509e601240788703009e1d843ae880d0e590166056869e80931c0c2f2812700e6013c00a812113e6051c0cc805901b2034c099837500921f3409680f906421f4a027c265002d0046008813711e2090409e8036802b049c0398197002900ae0058127099e134c13284ab027e265426884cd094e01cc2bd857509ea13cc0b380bb02ca243c01587030eba013c3af82f900c100ae0ce85e106de0f4c5b4802b0a2a1d8a0b0c16110b502ee093816700be03c442281cd0a82049c05d80730ec21c0c3ab804f04e621f4396416780be04dc09e8037039a0904138891e82cb25fc124895a82c70b7c2fe88a8827f12ac26984cf04ca049c1238151046d009e1aa8026826f093c12280ba8197032c44782431121032e128824b111900ce0d081a50065028653483b911ea0bf41f1813f0aee0cd203cc0010e35013e03c876080931fe41d487d0806310dc2b78121156e1764112804f020207440188049014102ee4938841006d00d601a86a2816f119c607402d983e00b204ec0410139006e009801a8153060c054400d81a20032053c0b7014d02ce000871c810708fc000407b81660dd203cc0190e05016e03c82b0809f0894134404d824215bc21b88b6809715bc028403780b6013401b865b0196012c106891b0422083c44b88e9009e24aa02dc65b00d2024c05c865b006e01a449785390a7a24c42e3892c806f196c127824100d202ec01b805b12a214e429e89730b8e04da02dc65b00d2078405c4045922e180a01bc65b0482093c12380cb009600dc0228211113a032447e40458106084444e40378cb601a405d80cb009600dc12384c700160904127805b00820d340b182c30b1e1204265863b0bbe08440ce8993113a25ac43d804506c601ec2cd846282c7054432d413d827a093c120885e827b21341228840809b013409e416190ca09244224155829a11ac4f8812682a301cc005814b81a216b20a2c42b053229b451241418252153209ec889048a222a09cc00b058504de120824f12dd025e29887be80cf01cc0334029921a017a008c90b002223e2013c027001600a41ea85fb0b7a025c0dc87e0826b123441840ed84ca0a5c0768234826704cc45c894304a224e2099c13311c2093c4694133849a094c4c0412f87560e943eb412d80e61f62093c2650233002c3c9411783062ac2088c00b0222169c089411584ca042a089c71d00321f92088c21d0b59042e00b871c82131ed42af826a80df15ac2b6807700de1692083c43700a227bc5564009982a0022006c00d0011000e00180088047008c00440a7814e0022082c1730011040e29a80088143028400440fb972e0022079c523001103be5de800881c70eec0044087810e0022037c06f0011037e0d6800881af06d400440d583fe0022068c2bb0011032e0fd8008818b07e400440c383ea002205fc1ab001102f610580088173081c00440b78a42002205ac203001102ce292800881632a9c004409d813a15f2040c22504d5012e0258921124a0914491402d8ade02041444023805a008a054c02d15b5029e0168546814b00b41c440a3805a0a9a050c02d06a1027e0168536813b00b4515409b805a2cf204cc02d1599024601681c0810f00b452a4081805a18fa03ec02d0b2501ee0168b6680f300b44e94077805a296a038c02d136101be016851a80db00b4260401d805a0072035c109021a00f463240698b42015200ac01500d2093456a40699216094c4754015802a22c2030c07300c21d82033c6bd0d8101860dc88330e59017e02d884310c6092442c405b80b620fc425405b8482093c42e405580e6014e00585ac80a310dc2be404d809a2244124888c809b0904127888e8097012c4a9824112a1012e1278249129d011e023804b12be092c4c2404b808e09441218970808f239c465824511a90106005867c80670814004402f8a0a143a016c67f0017002c004c60d0f0a00b401981bf0e161df4033802f0b521e1c235800900820b243ba8047029a05b43bc80f114fe0a542ea80c30a92172c324862b087605945a78b7d06a6107c3c082fd0efd011e159870a80831c2c00c8733005a00cc0df870b0efa00243ba806d02da2404126893d05d623ba019c70b0efa16a43c38019006500be385877d0b520102016c60d0e161df401680670f0900b6306878516d21e1c385877d003200cc3858019005e2da43c38733029a00b4358804701e22b0c3a940478e160064399866f0f0e11dc09e85cb0c5a2df424983ab0efe2a543c0402f96d21e1c385877d0d6206240c680b1008e00bc39940478e162da43be80b10d6206243c38033814a1cca011c1a51629005e00c8000802b04444534011849223aa004c5a900161e1c005800900ce1c2a004c01100120052008c0110016) (ReplayFast.packedGroup 6 0x68401a805080ef13bc03b407f80aa089402c40298922014a013c02909aa00a45b680268017002c04b407d80161f9a03dc00b016501e6005853080e7002c3a240718016319a037c00b07e101b600583f880d7002c0cb40698016064a033c00b0f55019600587dc80c7002c3ef406180161f8a02fc00b0dd50176005878c80b7002c38e405980160b8202ac00b05c5013e00587e48097002c3df40498016044a023c14d08d60fbc0b583f307f62c3424a404588f6128a021c4770c4d00ee00587d4800f002c3b24005800a001a018c005006100de002805a806b00140374033800a2362017c00500c900b60028962805700140584029800a02f2013c005016900960028070803f00142d2401b800a262a00bc005130d00560028866802700141564011800a0ac2007c34b00d9001e25784bd0a4e00ca002c00b00e616b4003800f002203442d4859f000a012c1328001002e17f40b68744801f003c008c5a90e39003e06885a900e6003c3de86e50032055439f400f824e01142d486ea800f16a409382610b3e001c0688005024e099407881070a7a238c125825112b9001e07885a10b3e049c02385a9024e0984068859f000a099408340058af615dc002800b001e001c02a80d101d6099400d854d024201aa003c00b00e616b400780070aea15ec2bb8005001600ac13285a10b46166c0688115002203a4264806b00260574042808d0171004e01384f709e201040098b7b005a021c231850d0171004e1328073033200bc0318bbb082e0c6c0ab8144802301cc5198014801f001c2ba857b0aee0014005800f073e168c2cd8265073e049c0688011002e007c239801305ba22a2009c127009204dc01b824105ba004a00fc265008211c403e81270092017c12384f7050e075402c834700d6039c2314013850a11cc4a040118092204416f8012801f15dc0938005048e15ec005826500e6004400785a30b5900462bb8127000a091c0058073002204ec0cb40118022049a003c57b0aee0014005812704ca054409c85a3003e001c20780e5001e28f409082db046a004e0b185fd026e00dc1208940800f00142bb8151004e007c07881390b36168c00585750af600ac093826500e600a40098049000e0094063841709f226a41878323019e066443780e308c6023c03480730172024c3b08703025e057a009c029000a15dc0a88027003e04e42cd85a3001601a40158265005a004a017c12700e6066441e882f049e20d2016c12705c2025c4238861049e21c2009c1c9096613e425c85750af6031c067832d066223344378255002500a6002857702a2007c015857b0aea04e4132848f002e001c01284f910461a92013c12704ca00a2012c12704ca12cc27281c900bd001e035810d000e0f445b480cf0e31007e015800b000a15dc2bd857502a204e4093826500e6091c486801b003e123c00b84e509f229cc1968331026600d4071812f0e51007e00580050aee054400d8265024e091c486813913ee15ec0158073002a28440a38199065e034c06380d90ce201ec246846d0265006e093824704ca15340a081210029003e091811d14790016005826500e6075c00d800f17f200ec002857b028e048401240058042002c039801f032e0994007801b001601cc0028025829603d2002c48f0aea15ec00d8265001e2fe40038257000a272c06a806903ae002c0158073025216b42d180d1121a08ec20b84e5097213e419280dd02ea004a00fc57704ca003c4e58bf90076179400f80d50186002c034812700e6009445388f7110e2424481890b00fe009a012c02501ee22c2012c25110fe229445788ab00fe13ec1aa80950b7216f430085b10985008600586c280270dd4199840b061e2c9a007c01b01aa01a4061826503ae002c093807303a6037c27b800f0aee15ec2ba85ad0b46166c06880210026065c5a1810d0c8a009403383c5115a24141288912804b01cc2d685a309ee038406d82e1005a02bc57183c080270344009402184ca24340e981d7091e04a400b8417051200940108aba804b09940eb804100e62d0c322802f0716009411983c502220f041a48090805f01cc01780e10d4900be0cd88cf01b90086132804101d20bec08780a90d49004e0908bd2801f099400d85c101da037c06a81d700160104039857b0aea13c42d685a30b360344610854d046a2adc007801300420c6c20b80a30cd60b7c0cb8836804312342318417071a0e1c06e86c28037002c1cf8265004200ec5fc81d3005601a406181d7001601042cf85a30b3615ec2ba8ad109ee01f400d8043091e005c01781170d4900be5fb84c5005e043200dc0410202006c17d404384ca010401d8bf915a201f427b80d100d2030c0eb812705be17f44b385390a7e010c012898c8087030c034803b01a20b7c2fe8043024e259c29f826517ee03540398507009e191443783790a0a12341e0886c809f09945fb806901fa05141bb804f027604d4230404f80820524031840f003a263c04481050d85010e1328bf700e6131408681970a1e20e42824025808201cc27b807d068619d41e040218016099408580250272167c0108265001601cc4fb80790e3a049c0a780430e8626644d085ae8087049c41987e2804b0a342bb802181aa01a4061826503ae049c0278047118201fc27d819f0bce17a42f5837b0c02)) (q (ReplayFast.packedGroup 5 0x2944b080cd081a00dc062853a8023014c003c5a70022001c002807900fa003c02f86150ad20182008c003000e0a34002805900f2122c00a804d13c60082003c5a7000a01cc01086130002012c0018225076e001c0168a87148217b45f2838e800f00440018225000a00641db82c9093e001c2b78287082604ac2cc804100be127404f8016800f000c1db827d003609fc0d18225091604240098025000e116c0ac815b171e25b400e809b0362077c2bb808080370c544be84e908ad004e1db822504fe042413e8be500260c5422b897c80270a8c1a580228023000c11283b70916011425180410892112c226844f171e10bc2b7834b00260044084801b04fa2754011401b8896015c057856f02120a1c0528413024a0e3c28485c7013a021c06b802680330edc24581210862063c4f1811f174211244768a5100fe0402007c00500e500060008062800b00040028062800f11741a3800e800b01241ff80208003000400c803500e5000602780030042000400389e30922169c03e807b0116000c02f804b062e28140394001804212440028001003602fc003401b8b86001a002c06500420ef41be807108c200ec1d1801a800700840158005007e063c0038ac31896046c07980028057011c0398067008e01bc002805f002f18540304005808e00fc03380050076005c039805f00de108c03b85c5083604642d3863700fa03c40214017807e12440a18000800b00fc00280a1000a0bf401f8a69008e01a4071800511ea0f8c12f803f05fa0ee423c8047092201f4459868100aa020c017805c800b00fc2488001007e11e40338047010a1244041805500de01b404489ff084a0f2c24580390c6e03fc00b80c91636001401589150132096c03884610a25005e01f804708f2019c248808300aa01bc0368089002e118453b8006802f00fc023805500ce01bc4ce8071002d02260348143023101b61d9806c810b169c01f406d936e01c423080c100da228203bc5d714c601ca037c2d100e5011e010803f008e062c1df821d07fe01c423080630cf60192023c03f043a0ffc248803b00e2169c217807d00de018c18683a300f6019428a860b0b6e018417b84790c9500fe024803e8007000c087403f80e6019c01f834d05a20534027804115ee24fc2ee8807004200ec54a805e807f013c0328a63141e02da01ac3a50a5602ac023401f956a1564042803f003e2a844e5401f956a00fc26f8b5707d602144e081a104b601dc00f803509de029a03bc9c1010a137c0d08076810b068426f8ab5007e2d5c4e084270ab200d42be4051956a27dc55a83e7007e137c5ab818515420f8401f84df16ae) (q (ReplayFast.packedGroup 2 0x1640288032801b0194001800902420004030800d007619c403a8435007a10ca006c0050006054c54783a7023203c42a4803100b205a2004c007009e0034004805f13be18b408c85cb064d0036002800b0bba017a004c0030ade001c002806b044a0044004855b0b0e0034040804101f609b400f80d716d2) (ReplayFast.packedGroup 1 0xb6003c003804f005200840048001000a000c077800d07ce040c5b481190016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17766 : (runProg 6 (evenMask 217) (s17766,get4 s17766 0) p17766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h63 h64 h78 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u56 (R u24 (R u23 Z1205 23) 24) 56)
  have u20 := (R u56 (R u24 (R u23 Z1208 23) 24) 56)
  have u32 := (R u56 (R u24 (R u23 Z1210 23) 24) 56)
  have u8 := (R u56 (R u24 (R u23 Z1211 23) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s17766 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5842 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1139,(R u107 Z2229 107),Z3635⟩,⟨⟨(R u1 Z201 1),Z6906,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1407 u92 92),(R u109 Z2363 109),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z499,(R (R Z7354 u16 16) u92 92),Z499,Z499⟩,Z1772,(R u113 Z2713 113),(R (R (R Z5072 u63 63) u78 78) u127 127)⟩,⟨⟨Z776,(R Z7757 u92 92),Z776,Z776⟩,Z2018,(R u45 Z3115 45),(R (R (R Z5487 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6092,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1254,(R u43 Z2249 43),Z3715⟩,⟨⟨Z286,Z7149,Z286,Z286⟩,Z1506,(R u128 Z2481 128),(R (R Z4761 u8 8) u78 78)⟩,⟨⟨(R u107 Z548 107),Z7412,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1863,Z2778,(R (R (R Z5171 u63 63) u78 78) u127 127)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2054,(R u128 Z3199 128),(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z6308,Z87,Z87⟩,Z1309,(R u45 Z2310 45),Z3854⟩,⟨⟨(R Z350 u87 87),Z7216,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1563,(R u113 Z2521 113),(R (R Z4863 u8 8) u32 32)⟩,⟨⟨(R Z612 u92 92),Z7466,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u109 Z1918 109),(R u113 Z2928 113),(R (R Z5267 u63 63) u127 127)⟩,⟨Z970,(R Z2096 u120 120),Z3432,(R (R Z5724 u63 63) u127 127)⟩⟩,⟨⟨⟨Z173,(R Z6540 u92 92),Z173,Z173⟩,Z1350,(R u109 Z2327 109),(R Z4184 u78 78)⟩,⟨⟨(R Z405 u88 88),Z7281,(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R Z1622 u87 87) u127 127),(R u113 Z2602 113),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z693 u16 16),(R Z7695 u92 92),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1975,(R u124 Z2988 124),(R (R Z5377 u20 20) u32 32)⟩,⟨Z1042,Z2201,Z3495,(R Z5774 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5862 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1145 u88 88),(R u107 Z2234 107),Z3654⟩,⟨⟨(R u65 Z231 65),Z6935,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1411 u92 92),(R u45 (R u43 Z2395 43) 45),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R Z506 u78 78),(R (R Z7358 u16 16) u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1781,(R u113 Z2720 113),(R (R (R (R Z5087 u20 20) u63 63) u78 78) u127 127)⟩,⟨⟨Z811,(R Z7774 u30 30),Z811,Z811⟩,Z2026,(R u109 Z3150 109),Z5592⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6140,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1284,(R u124 (R u107 Z2271 107) 124),Z3756⟩,⟨⟨Z300,(R (R Z7179 u16 16) u30 30),Z300,Z300⟩,Z1513,(R u113 Z2507 113),(R Z4779 u8 8)⟩,⟨⟨(R u107 Z557 107),(R Z7435 u30 30),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1873,(R Z2782 u120 120),(R (R (R Z5186 u63 63) u78 78) u127 127)⟩,⟨(R (R Z906 u20 20) u22 22),(R u56 Z2061 56),(R u128 (R u124 Z3303 124) 128),(R Z5666 u32 32)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6340,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1316,(R u109 Z2314 109),Z3874⟩,⟨⟨Z381,Z7241,Z381,Z381⟩,Z1572,(R u49 Z2530 49),(R (R (R Z4893 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z616 u92 92),Z7520,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u109 Z1931 109),Z2946,(R (R Z5291 u63 63) u127 127)⟩,⟨(R Z984 u87 87),(R u45 (R u43 Z2115 43) 45),Z3451,(R (R Z5746 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,(R Z6572 u30 30),Z178,Z178⟩,(R Z1354 u92 92),(R u45 Z2332 45),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u65 Z440 65),(R Z7296 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u128 Z1661 128),(R u113 Z2614 113),(R Z5015 u32 32)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z7709,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1982,(R u43 Z3019 43),(R (R (R Z5396 u20 20) u63 63) u127 127)⟩,⟨Z1078,Z2205,Z3524,Z5789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6048,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u24 (R u23 Z1151 23) 24),(R u107 Z2238 107),Z3680⟩,⟨⟨Z244,(R Z6999 u92 92),Z244,Z244⟩,(R Z1490 u30 30),Z2435,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R Z511 u78 78),(R Z7385 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u107 Z1818 107),Z2734,(R (R Z5128 u32 32) u78 78)⟩,⟨Z823,Z2044,(R Z3179 u64 64),(R Z5610 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6240 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1293,(R u107 Z2275 107),Z3761⟩,⟨⟨Z331,(R Z7186 u16 16),Z331,Z331⟩,Z1517,(R u113 Z2511 113),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127)⟩,⟨⟨Z579,Z7441,Z579,Z579⟩,Z1880,(R (R Z2836 u87 87) u120 120),(R (R (R Z5207 u20 20) u63 63) u127 127)⟩,⟨Z923,Z2079,Z3328,Z5687⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6372,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1323,(R u109 Z2319 109),Z3879⟩,⟨⟨Z388,(R Z7250 u92 92),Z388,Z388⟩,(R u23 Z1589 23),(R u113 Z2551 113),(R (R (R Z4920 u63 63) u78 78) u127 127)⟩,⟨⟨(R u45 Z634 45),Z7586,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1955,(R u124 Z2973 124),(R (R Z5312 u63 63) u127 127)⟩,⟨Z1018,(R u109 (R u107 Z2141 107) 109),Z3458,(R Z5755 u32 32)⟩⟩,⟨⟨⟨Z183,Z6624,Z183,Z183⟩,Z1362,(R u45 Z2336 45),(R (R (R Z4368 u22 22) u63 63) u127 127)⟩,⟨⟨Z459,(R Z7305 u16 16),Z459,Z459⟩,(R u113 (R u65 Z1714 65) 113),(R u124 Z2663 124),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R Z749 u16 16),Z7728,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1990,(R u107 Z3041 107),(R (R (R Z5411 u20 20) u63 63) u127 127)⟩,⟨(R Z1091 u87 87),(R u43 Z2213 43),Z3589,(R (R Z5806 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 (R u23 Z1155 23) 24),(R u43 Z2243 43),Z3708⟩,⟨⟨Z276,(R Z7086 u30 30),Z276,Z276⟩,Z1499,(R (R Z2459 u16 16) u64 64),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u43 Z531 43),(R Z7392 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u107 Z1830 107),Z2768,(R (R Z5151 u32 32) u78 78)⟩,⟨(R Z827 u78 78),Z2049,(R (R Z3184 u30 30) u64 64),Z5632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6264 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1304,(R u45 Z2299 45),Z3773⟩,⟨⟨Z344,Z7196,Z344,Z344⟩,Z1552,(R u113 Z2515 113),(R Z4854 u8 8)⟩,⟨⟨(R Z590 u16 16),(R Z7447 u92 92),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1888,(R u56 (R u24 Z2844 24) 56),Z5252⟩,⟨Z930,Z2086,Z3375,(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6494 u92 92),Z141,Z141⟩,Z1340,(R u109 Z2323 109),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z397,(R Z7257 u30 30),Z397,Z397⟩,Z1610,(R u113 Z2555 113),(R Z4945 u20 20)⟩,⟨⟨(R u109 Z663 109),(R Z7689 u92 92),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1966,(R u124 Z2984 124),(R (R (R Z5362 u20 20) u63 63) u127 127)⟩,⟨(R (R Z1036 u88 88) u92 92),Z2177,Z3464,(R Z5763 u32 32)⟩⟩,⟨⟨⟨Z187,Z6762,Z187,Z187⟩,Z1398,(R u109 Z2356 109),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z478,(R (R Z7343 u16 16) u92 92),Z478,Z478⟩,Z1742,(R Z2677 u120 120),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z772,(R Z7744 u92 92),Z772,Z772⟩,Z1994,(R u128 (R u124 Z3090 124) 128),(R (R (R Z5453 u22 22) u63 63) u127 127)⟩,⟨Z1128,(R u43 Z2220 43),Z3596,(R (R Z5827 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5846 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1142 u88 88),(R u107 Z2230 107),Z3639⟩,⟨⟨(R u65 Z221 65),(R Z6907 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1408 u92 92),(R Z2381 u78 78),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z500,(R (R Z7355 u16 16) u92 92),Z500,Z500⟩,Z1774,(R u113 Z2714 113),(R (R (R Z5078 u20 20) u32 32) u78 78)⟩,⟨⟨Z808,(R Z7761 u92 92),Z808,Z808⟩,Z2020,(R u109 Z3137 109),(R (R (R Z5498 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6108 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1255,(R u43 Z2251 43),Z3733⟩,⟨⟨Z289,(R Z7173 u16 16),Z289,Z289⟩,Z1507,Z2483,(R (R Z4763 u8 8) u78 78)⟩,⟨⟨(R u107 Z551 107),(R Z7413 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1866,Z2779,(R (R (R Z5177 u63 63) u78 78) u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u56 Z2055 56),(R u128 Z3200 128),(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6310 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1310,(R u45 Z2311 45),Z3861⟩,⟨⟨(R Z351 u87 87),(R Z7217 u92 92),(R Z351 u87 87),(R Z351 u87 87)⟩,(R Z1568 u78 78),(R u49 Z2527 49),(R (R (R (R Z4867 u8 8) u32 32) u63 63) u127 127)⟩,⟨⟨Z613,Z7477,Z613,Z613⟩,(R u109 Z1924 109),(R u113 Z2934 113),(R Z5271 u32 32)⟩,⟨Z971,(R Z2100 u120 120),Z3433,(R (R Z5731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,(R Z6562 u92 92),Z174,Z174⟩,Z1351,(R u109 Z2328 109),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨Z429,Z7285,Z429,Z429⟩,(R (R Z1623 u87 87) u127 127),(R u113 Z2603 113),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7697 u30 30),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1976,Z2991,(R (R Z5380 u20 20) u32 32)⟩,⟨(R Z1067 u22 22),Z2202,Z3496,(R (R (R Z5778 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5868 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1147 u88 88),(R u107 Z2235 107),Z3671⟩,⟨⟨(R u65 Z232 65),Z6944,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1416,(R u109 (R u107 Z2409 107) 109),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R Z507 u78 78),(R (R Z7360 u16 16) u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1782,(R u113 Z2725 113),(R (R (R (R Z5101 u22 22) u63 63) u78 78) u127 127)⟩,⟨⟨Z812,(R Z7784 u30 30),Z812,Z812⟩,Z2028,(R u109 Z3151 109),(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1286,(R u107 Z2272 107),Z3758⟩,⟨⟨(R u23 Z320 23),(R Z7181 u16 16),(R u23 Z320 23),(R u23 Z320 23)⟩,Z1514,(R u113 Z2508 113),(R (R (R Z4783 u8 8) u63 63) u127 127)⟩,⟨⟨(R u107 Z558 107),Z7436,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1875,(R u56 (R u23 Z2797 23) 56),(R (R (R Z5192 u63 63) u78 78) u127 127)⟩,⟨Z920,(R u56 Z2063 56),(R u128 (R u124 Z3309 124) 128),(R (R (R Z5671 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6342,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1317,(R u109 Z2315 109),Z3875⟩,⟨⟨Z383,Z7244,Z383,Z383⟩,(R u23 Z1583 23),(R u49 Z2532 49),(R (R (R Z4897 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z617 u92 92),(R Z7529 u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1939,Z2953,(R (R Z5297 u63 63) u127 127)⟩,⟨(R Z985 u87 87),(R u109 (R u107 Z2129 107) 109),Z3452,(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨Z179,(R Z6592 u30 30),Z179,Z179⟩,(R Z1355 u92 92),(R u45 Z2333 45),(R Z4284 u20 20)⟩,⟨⟨(R u65 Z446 65),(R (R Z7297 u16 16) u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u128 Z1667 128),(R u113 Z2617 113),(R (R (R Z5020 u32 32) u63 63) u127 127)⟩,⟨⟨(R Z746 u16 16),Z7716,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1983,(R u124 (R u107 Z3028 107) 124),(R Z5398 u20 20)⟩,⟨Z1088,Z2206,Z3525,Z5791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6052,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 (R u23 Z1152 23) 24),(R u107 Z2239 107),Z3682⟩,⟨⟨Z247,(R Z7054 u16 16),Z247,Z247⟩,(R Z1491 u30 30),(R Z2456 u64 64),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z512,(R Z7386 u16 16),Z512,Z512⟩,(R u107 Z1819 107),(R u56 Z2736 56),(R (R (R Z5137 u63 63) u78 78) u127 127)⟩,⟨(R Z824 u78 78),Z2046,(R (R Z3180 u30 30) u64 64),(R (R (R Z5616 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6244 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1296,(R u124 (R u107 Z2276 107) 124),Z3762⟩,⟨⟨Z333,Z7191,Z333,Z333⟩,Z1546,(R u113 Z2512 113),(R (R (R Z4837 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z587 u16 16),Z7442,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1885,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z5221 u22 22) u63 63) u127 127)⟩,⟨Z924,Z2080,Z3339,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6416 u30 30),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1327,(R u109 Z2320 109),Z3881⟩,⟨⟨Z390,(R Z7251 u92 92),Z390,Z390⟩,Z1599,(R u113 Z2552 113),(R Z4921 u20 20)⟩,⟨⟨(R u109 Z657 109),(R Z7595 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1959,(R u124 Z2975 124),(R (R (R (R Z5326 u20 20) u22 22) u63 63) u127 127)⟩,⟨Z1019,Z2155,Z3460,(R Z5756 u32 32)⟩⟩,⟨⟨⟨Z184,Z6644,Z184,Z184⟩,Z1371,(R u45 Z2337 45),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z471,(R (R Z7311 u16 16) u30 30),Z471,Z471⟩,(R u113 (R u65 Z1720 65) 113),(R u124 Z2668 124),Z5029⟩,⟨⟨Z750,Z7730,Z750,Z750⟩,Z1991,(R u107 Z3045 107),(R (R (R Z5417 u20 20) u63 63) u127 127)⟩,⟨(R Z1094 u87 87),(R u43 Z2214 43),Z3591,(R (R Z5810 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6076,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u24 (R u23 Z1156 23) 24),(R u43 Z2244 43),Z3710⟩,⟨⟨Z277,(R Z7098 u30 30),Z277,Z277⟩,Z1503,(R (R Z2460 u16 16) u64 64),(R Z4746 u8 8)⟩,⟨⟨(R u107 Z542 107),Z7400,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1833,Z2769,(R (R Z5152 u32 32) u78 78)⟩,⟨(R Z829 u78 78),Z2050,(R u128 Z3188 128),(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6284 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1305,(R u45 Z2300 45),Z3813⟩,⟨⟨(R Z347 u87 87),Z7200,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1554,(R u113 Z2516 113),(R (R (R Z4858 u8 8) u63 63) u127 127)⟩,⟨⟨Z592,(R Z7451 u92 92),Z592,Z592⟩,Z1889,(R u56 (R u24 Z2847 24) 56),Z5253⟩,⟨Z932,Z2088,Z3378,(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z150,(R Z6496 u92 92),Z150,Z150⟩,Z1341,(R u109 Z2324 109),(R Z4166 u78 78)⟩,⟨⟨(R Z400 u88 88),(R Z7263 u30 30),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1619 u87 87),(R u113 Z2556 113),(R Z4950 u20 20)⟩,⟨⟨(R u109 Z664 109),(R Z7690 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1967,(R u124 Z2985 124),(R (R (R Z5372 u20 20) u63 63) u127 127)⟩,⟨(R (R Z1037 u88 88) u92 92),Z2178,Z3465,(R Z5766 u32 32)⟩⟩,⟨⟨⟨Z189,Z6837,Z189,Z189⟩,Z1399,(R u109 Z2357 109),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z488,(R (R Z7344 u16 16) u30 30),Z488,Z488⟩,Z1756,(R u49 Z2688 49),Z5049⟩,⟨⟨Z773,(R Z7745 u92 92),Z773,Z773⟩,Z1995,(R u128 (R u124 Z3095 124) 128),(R (R (R Z5463 u22 22) u63 63) u127 127)⟩,⟨Z1129,(R u43 Z2223 43),Z3613,Z5830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5852 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1143 u88 88),(R u107 Z2232 107),Z3641⟩,⟨⟨(R u65 Z225 65),Z6915,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1409 u92 92),(R u45 (R u43 Z2383 43) 45),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z501,(R (R Z7356 u16 16) u92 92),Z501,Z501⟩,Z1775,(R u113 Z2718 113),(R (R Z5083 u20 20) u78 78)⟩,⟨⟨Z809,(R Z7764 u92 92),Z809,Z809⟩,Z2021,(R u109 Z3139 109),(R (R (R Z5502 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6120,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1281,(R u107 Z2269 107),Z3739⟩,⟨⟨Z292,(R Z7175 u16 16),Z292,Z292⟩,Z1509,(R u49 Z2505 49),(R (R (R (R Z4767 u8 8) u63 63) u78 78) u127 127)⟩,⟨⟨(R u107 Z554 107),Z7421,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1869,Z2780,(R (R (R Z5182 u63 63) u78 78) u127 127)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u56 Z2057 56),Z3209,Z5657⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6312 u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1311,(R u45 Z2312 45),Z3866⟩,⟨⟨(R Z352 u87 87),Z7225,(R Z352 u87 87),(R Z352 u87 87)⟩,(R Z1569 u78 78),(R u49 Z2528 49),(R (R (R Z4875 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z614 u92 92),(R Z7492 u30 30),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u109 Z1925 109),(R u113 Z2937 113),(R (R (R Z5276 u32 32) u63 63) u127 127)⟩,⟨Z982,(R Z2101 u120 120),Z3434,(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,(R Z6564 u92 92),Z175,Z175⟩,Z1352,(R u45 Z2330 45),(R (R (R Z4188 u63 63) u78 78) u127 127)⟩,⟨⟨(R u65 Z434 65),Z7287,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1624 u87 87) u127 127),(R u113 Z2604 113),(R Z5002 u32 32)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7703 u30 30),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1979,Z2997,(R (R (R (R Z5381 u20 20) u32 32) u63 63) u127 127)⟩,⟨Z1076,Z2203,Z3517,(R (R (R Z5782 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6032,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 (R u23 Z1149 23) 24),(R u107 Z2236 107),Z3672⟩,⟨⟨(R u65 Z237 65),(R Z6982 u92 92),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1466,(R u109 (R u107 Z2419 107) 109),Z4704⟩,⟨⟨(R Z508 u78 78),(R (R Z7367 u16 16) u30 30),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u43 Z1789 43),(R u113 Z2726 113),(R Z5125 u78 78)⟩,⟨⟨Z820,Z7805,Z820,Z820⟩,Z2035,(R Z3153 u127 127),(R Z5598 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6160,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1287,(R u107 Z2273 107),Z3759⟩,⟨⟨Z328,(R Z7182 u16 16),Z328,Z328⟩,Z1515,(R u113 Z2509 113),(R (R Z4794 u8 8) u20 20)⟩,⟨⟨Z559,Z7439,Z559,Z559⟩,Z1877,(R (R Z2834 u120 120) u127 127),(R (R Z5198 u20 20) u32 32)⟩,⟨Z921,(R u56 Z2066 56),(R u128 (R (R Z3314 u120 120) u127 127) 128),(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6344,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1321,(R u109 Z2316 109),Z3876⟩,⟨⟨Z384,Z7246,Z384,Z384⟩,Z1584,(R u113 Z2549 113),(R (R (R Z4903 u8 8) u63 63) u127 127)⟩,⟨⟨(R u45 Z622 45),Z7543,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1943,Z2964,(R (R Z5302 u63 63) u127 127)⟩,⟨Z986,(R u109 (R u107 Z2139 107) 109),Z3454,(R Z5753 u32 32)⟩⟩,⟨⟨⟨Z180,Z6608,Z180,Z180⟩,(R Z1356 u92 92),(R u45 Z2334 45),(R (R (R Z4310 u20 20) u63 63) u127 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z7298 u16 16) u30 30),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1672 u88 88) u92 92),Z2628,Z5022⟩,⟨⟨(R Z747 u16 16),Z7721,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1986,(R u124 (R u107 Z3033 107) 124),(R (R (R Z5402 u20 20) u63 63) u127 127)⟩,⟨(R Z1089 u87 87),(R u43 Z2210 43),Z3566,(R (R Z5795 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6068 u30 30),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u24 (R u23 Z1153 23) 24),(R u107 Z2240 107),Z3684⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z7065 u16 16),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,Z1493,(R Z2457 u16 16),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R u43 Z519 43),(R Z7388 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u107 Z1827 107),(R u56 Z2748 56),(R (R Z5138 u32 32) u78 78)⟩,⟨(R Z825 u78 78),Z2047,(R (R Z3181 u30 30) u64 64),(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6256 u16 16) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1301,(R u107 Z2277 107),Z3763⟩,⟨⟨Z335,(R Z7192 u92 92),Z335,Z335⟩,Z1547,(R u113 Z2513 113),(R (R Z4839 u8 8) u32 32)⟩,⟨⟨(R Z588 u16 16),(R (R Z7444 u30 30) u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1886,(R (R (R Z2838 u87 87) u120 120) u127 127),Z5235⟩,⟨Z926,Z2082,Z3353,Z5696⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6420,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1328 u30 30),(R u109 Z2321 109),(R (R (R Z4046 u8 8) u63 63) u127 127)⟩,⟨⟨Z392,(R Z7253 u92 92),Z392,Z392⟩,Z1601,(R u113 Z2553 113),Z4929⟩,⟨⟨(R u109 Z659 109),(R Z7602 u30 30),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1962,(R u124 Z2976 124),(R (R (R Z5351 u20 20) u63 63) u127 127)⟩,⟨Z1025,Z2175,Z3462,(R (R (R Z5760 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,Z6662,Z185,Z185⟩,Z1383,(R u45 Z2338 45),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z472,(R Z7317 u16 16),Z472,Z472⟩,(R u113 (R u65 Z1723 65) 113),(R u124 Z2669 124),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z752,(R (R Z7733 u30 30) u92 92),Z752,Z752⟩,Z1992,(R u128 (R u124 Z3083 124) 128),(R (R (R Z5442 u22 22) u63 63) u127 127)⟩,⟨Z1126,(R u43 Z2216 43),Z3593,(R (R Z5816 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6080,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u24 (R u23 Z1157 23) 24),(R u43 Z2246 43),Z3712⟩,⟨⟨Z283,Z7126,Z283,Z283⟩,Z1504,(R u128 Z2477 128),(R (R (R Z4750 u8 8) u63 63) u127 127)⟩,⟨⟨(R u107 Z545 107),(R Z7401 u92 92),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1858,Z2770,(R (R (R (R Z5156 u32 32) u63 63) u78 78) u127 127)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2051,(R u128 Z3195 128),(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6288 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1306,(R u45 Z2301 45),Z3817⟩,⟨⟨Z348,Z7204,Z348,Z348⟩,Z1556,(R u113 Z2517 113),(R (R Z4859 u8 8) u32 32)⟩,⟨⟨Z593,(R Z7453 u30 30),Z593,Z593⟩,Z1890,(R u56 (R u24 Z2853 24) 56),(R (R Z5257 u63 63) u127 127)⟩,⟨Z933,Z2090,Z3380,(R Z5712 u32 32)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6526,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,Z1342,(R u109 Z2325 109),(R Z4168 u78 78)⟩,⟨⟨(R Z402 u88 88),Z7276,(R Z402 u88 88),(R Z402 u88 88)⟩,(R (R Z1620 u87 87) u127 127),(R u113 Z2557 113),(R (R (R Z4951 u20 20) u63 63) u127 127)⟩,⟨⟨(R Z665 u78 78),(R Z7692 u92 92),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1969,(R u124 Z2986 124),(R (R Z5373 u20 20) u32 32)⟩,⟨(R (R Z1040 u88 88) u92 92),Z2199,Z3467,(R (R (R Z5767 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨Z191,(R Z6846 u92 92),Z191,Z191⟩,Z1403,(R u109 Z2360 109),(R (R (R Z4586 u32 32) u63 63) u127 127)⟩,⟨⟨Z489,(R Z7351 u16 16),Z489,Z489⟩,Z1768,(R u113 Z2708 113),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z774,(R Z7746 u92 92),Z774,Z774⟩,Z1996,(R u124 (R Z3102 u92 92) 124),(R (R (R (R Z5472 u22 22) u32 32) u63 63) u127 127)⟩,⟨Z1131,(R u107 Z2227 107),Z3620,(R (R Z5831 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5856 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1144 u88 88),(R u107 Z2233 107),Z3653⟩,⟨⟨(R u65 Z226 65),(R (R Z6922 u16 16) u92 92),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1410 u92 92),(R u45 (R u43 Z2393 43) 45),Z4676⟩,⟨⟨Z505,(R (R Z7357 u16 16) u92 92),Z505,Z505⟩,Z1780,(R u113 Z2719 113),(R (R Z5086 u20 20) u78 78)⟩,⟨⟨Z810,(R Z7773 u30 30),Z810,Z810⟩,Z2023,(R u109 Z3141 109),(R (R (R Z5508 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6136 u30 30),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1283,(R u107 Z2270 107),Z3741⟩,⟨⟨(R Z295 u78 78),(R (R Z7178 u16 16) u92 92),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1510,(R u113 Z2506 113),(R (R Z4774 u8 8) u32 32)⟩,⟨⟨(R u107 Z556 107),(R Z7434 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1870,(R Z2781 u120 120),(R Z5185 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2060,(R u128 (R u124 Z3302 124) 128),(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6320,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1315,(R u109 Z2313 109),Z3873⟩,⟨⟨Z380,(R Z7238 u92 92),Z380,Z380⟩,(R Z1570 u78 78),(R u49 Z2529 49),(R (R (R Z4882 u8 8) u63 63) u127 127)⟩,⟨⟨(R Z615 u92 92),(R Z7512 u92 92),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u109 Z1930 109),Z2942,(R (R Z5284 u63 63) u127 127)⟩,⟨(R Z983 u87 87),(R u45 (R u43 Z2103 43) 45),Z3439,(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R Z6570 u30 30),Z176,Z176⟩,Z1353,(R u45 Z2331 45),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u65 Z437 65),Z7288,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u128 Z1655 128),(R u113 Z2605 113),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R Z696 u30 30),Z7708,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1981,Z2999,(R Z5392 u20 20)⟩,⟨Z1077,Z2204,Z3521,(R (R (R Z5788 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6040 u16 16),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u24 (R u23 Z1150 23) 24),(R u107 Z2237 107),Z3675⟩,⟨⟨(R u65 Z239 65),Z6990,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1489 u30 30),(R u109 (R u107 Z2421 107) 109),(R (R Z4705 u63 63) u127 127)⟩,⟨⟨(R Z510 u78 78),(R (R Z7368 u16 16) u30 30),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u107 Z1815 107),Z2731,(R (R (R Z5126 u63 63) u78 78) u127 127)⟩,⟨⟨Z821,Z7813,Z821,Z821⟩,Z2043,Z3158,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6236 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1292,(R u124 (R u107 Z2274 107) 124),Z3760⟩,⟨⟨Z330,(R Z7184 u16 16),Z330,Z330⟩,Z1516,(R u113 Z2510 113),(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127)⟩,⟨⟨Z565,Z7440,Z565,Z565⟩,Z1879,(R (R (R Z2835 u87 87) u120 120) u127 127),(R Z5206 u20 20)⟩,⟨Z922,Z2077,Z3325,(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6352,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1322,(R u109 Z2317 109),Z3878⟩,⟨⟨Z386,(R (R Z7248 u30 30) u92 92),Z386,Z386⟩,(R u23 Z1586 23),(R u113 Z2550 113),(R (R Z4911 u32 32) u78 78)⟩,⟨⟨(R u45 Z628 45),(R Z7578 u92 92),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1950,Z2965,(R (R Z5306 u63 63) u127 127)⟩,⟨(R Z988 u87 87),(R u109 (R u107 Z2140 107) 109),Z3456,(R Z5754 u32 32)⟩⟩,⟨⟨⟨Z181,Z6620,Z181,Z181⟩,(R Z1359 u92 92),(R u45 Z2335 45),(R (R (R Z4366 u22 22) u63 63) u127 127)⟩,⟨⟨Z455,(R Z7299 u16 16),Z455,Z455⟩,(R u49 (R u1 Z1688 1) 49),(R u124 Z2662 124),Z5024⟩,⟨⟨(R Z748 u16 16),Z7725,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1989,(R u124 (R u107 Z3035 107) 124),(R (R (R Z5407 u20 20) u63 63) u127 127)⟩,⟨(R Z1090 u87 87),(R u43 Z2212 43),Z3574,Z5797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6070,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u24 (R u23 Z1154 23) 24),(R u107 Z2241 107),Z3707⟩,⟨⟨(R Z272 u22 22),Z7071,(R Z272 u22 22),(R Z272 u22 22)⟩,Z1498,(R (R Z2458 u16 16) u64 64),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u43 Z522 43),(R Z7389 u16 16),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u107 Z1828 107),(R Z2759 u22 22),(R (R (R Z5147 u63 63) u78 78) u127 127)⟩,⟨(R Z826 u78 78),Z2048,(R (R Z3182 u30 30) u64 64),(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6262 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1302,(R u124 (R u107 Z2278 107) 124),Z3764⟩,⟨⟨Z341,(R Z7193 u30 30),Z341,Z341⟩,Z1550,(R u113 Z2514 113),(R (R (R Z4848 u8 8) u63 63) u127 127)⟩,⟨⟨Z589,(R Z7445 u92 92),Z589,Z589⟩,Z1887,(R (R Z2839 u87 87) u127 127),(R (R Z5246 u63 63) u127 127)⟩,⟨Z927,Z2084,Z3372,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,Z6440,Z139,Z139⟩,Z1338,(R u109 Z2322 109),(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨Z394,(R Z7255 u92 92),Z394,Z394⟩,Z1604,(R u113 Z2554 113),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z7688 u30 30) u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1964,Z2978,(R (R Z5353 u20 20) u32 32)⟩,⟨Z1031,Z2176,Z3463,(R Z5761 u32 32)⟩⟩,⟨⟨⟨Z186,(R Z6754 u92 92),Z186,Z186⟩,Z1397,(R u45 Z2339 45),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z475,(R (R Z7322 u16 16) u92 92),Z475,Z475⟩,Z1731,(R u124 Z2674 124),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z758,(R (R Z7739 u30 30) u92 92),Z758,Z758⟩,Z1993,(R u128 (R u124 Z3089 124) 128),(R Z5448 u22 22)⟩,⟨Z1127,(R u43 Z2217 43),Z3595,Z5818⟩⟩⟩,⟨⟨⟨⟨Z35,Z6088,Z35,Z35⟩,(R u24 (R u23 Z1158 23) 24),(R u43 Z2247 43),Z3713⟩,⟨⟨Z285,(R Z7142 u30 30),Z285,Z285⟩,Z1505,(R u128 Z2480 128),(R (R (R Z4758 u8 8) u32 32) u78 78)⟩,⟨⟨(R u107 Z547 107),Z7409,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1859,Z2777,(R (R (R Z5164 u63 63) u78 78) u127 127)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u56 Z2052 56),(R u128 Z3197 128),Z5645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6306,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1307,(R u45 Z2309 45),Z3830⟩,⟨⟨(R Z349 u87 87),(R Z7205 u92 92),(R Z349 u87 87),(R Z349 u87 87)⟩,Z1558,(R u113 Z2519 113),(R (R Z4861 u8 8) u32 32)⟩,⟨⟨Z602,(R Z7459 u30 30),Z602,Z602⟩,(R u45 Z1892 45),(R u56 (R u24 Z2856 24) 56),(R Z5258 u32 32)⟩,⟨Z934,Z2093,Z3405,(R (R (R Z5716 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨Z172,Z6528,Z172,Z172⟩,Z1343,(R u109 Z2326 109),(R Z4172 u78 78)⟩,⟨⟨(R Z403 u88 88),Z7280,(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1621 u127 127),(R u113 Z2558 113),(R (R (R Z4965 u22 22) u63 63) u127 127)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7693 u92 92),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1970,(R u124 Z2987 124),(R (R Z5376 u20 20) u32 32)⟩,⟨(R (R Z1041 u88 88) u92 92),Z2200,Z3491,(R (R (R Z5773 u32 32) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6901 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1404,(R u109 Z2361 109),(R (R (R Z4588 u32 32) u63 63) u127 127)⟩,⟨⟨Z495,(R (R (R Z7353 u16 16) u30 30) u92 92),Z495,Z495⟩,Z1771,(R u113 Z2712 113),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z775,(R Z7752 u92 92),Z775,Z775⟩,Z2017,Z3105,(R (R (R Z5480 u22 22) u63 63) u127 127)⟩,⟨Z1138,(R u107 Z2228 107),Z3632,(R (R Z5837 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17766 ok17766)
