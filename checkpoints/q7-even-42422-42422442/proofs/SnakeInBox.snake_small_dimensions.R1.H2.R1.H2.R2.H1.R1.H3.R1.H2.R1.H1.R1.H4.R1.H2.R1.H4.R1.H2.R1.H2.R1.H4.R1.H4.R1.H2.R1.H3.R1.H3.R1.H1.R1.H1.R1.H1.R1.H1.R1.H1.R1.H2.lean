import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 954846690329395224) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 950363984912433172) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 127554489745446) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384971407) (lf 16107618358) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412365) (lf 140751649931332) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 107764085456946) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 900827137522073616) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319459988) (lf 864791188308672552) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728663) (lf 1153024867827154952) (lf 1728663) (lf 1728663)) (lf 2023543)) (node (node (lf 12282175639) (lf 83572547584016) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833775) (lf 131953073061934) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925349) (lf 91269397528596) (lf 1925349) (lf 1925349)) (lf 9445872513900345131228))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 96218878664843) (lf 16912449576) (lf 96218878664843) (lf 96218878664843)) (node (lf 15772262603) (lf 140751649685542) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 97867943788586) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 1369121227842846736) (lf 113262583201856) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912724066449) (lf 639585917098639368) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919587536) (lf 134153036005436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288473609) (lf 1597480) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220062870) (lf 95669055127598) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 9002776796880513089548) (lf 16711885013) (lf 16711885013)) (lf 2039929)) (node (node (lf 118757524668552) (lf 138548129792016) (lf 118757524668552) (lf 118757524668552)) (node (lf 17181450428) (lf 1080976074177347656) (lf 17181450428) (lf 17181450428)) (node (lf 7315693605) (lf 9002857866071852417044) (lf 7315693605) (lf 7315693605)) (lf 141304358887615))) (node (node (node (lf 13221601413) (lf 3178813) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 98967723868206) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1044951123972915250) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 12616958000) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 133053122248883) (lf 116561923440716) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327672045637) (lf 91268592222216) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159669) (lf 134155988795496) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3422773267) (lf 786499) (lf 3422773267) (lf 3422773267)) (node (lf 68723570860085) (lf 136355549380728) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810587) (lf 1153024868095590412) (lf 1810587) (lf 1810587)) (lf 1153058410315186392)) (node (node (lf 6510092305) (lf 1080976070419251216) (lf 6510092305) (lf 6510092305)) (node (lf 117111478853765) (lf 9127485448) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 9002812838871671652388) (lf 7449944167) (lf 7449944167)) (lf 141304224686273))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 109963242962996) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 1044951124644003900) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 1071961172301299760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 113809185431691) (lf 3375485) (lf 113809185431691) (lf 113809185431691)) (node (lf 11363716799950764785684) (lf 139652204838996) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 729159) (lf 8560090965708674318344) (lf 729159) (lf 729159)) (node (lf 134706483601589) (lf 1153035866433257532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 107214061436974) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244527) (lf 9150449847353957941294) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980353237) (lf 97866064740366) (lf 16980353237) (lf 16980353237)) (lf 68727329366077)) (node (node (lf 125356406513796) (lf 16107372568) (lf 125356406513796) (lf 125356406513796)) (node (lf 15503777927) (lf 1098994316951322636) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757368004648) (lf 6936741474914936373286) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 11677319208) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 950373881590972452) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266859) (lf 17181229094) (lf 8255266859) (lf 8255266859))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458745999) (lf 12885426234) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412305) (lf 1062977069569114216) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 130853829984306) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973577) (lf 878297595049787416) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503578662) (lf 136347495383080) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108004269683425430) (lf 1153055654153191432) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8523800679)) (node (node (lf 1499287) (lf 95667175669776) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 9372062977818008420398) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 140747420860436) (lf 1990887) (lf 1990887)) (lf 9335178535360133824700))) (node (node (node (lf 1409392645) (lf 3375413) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801323) (lf 12215222326) (lf 128654538801323) (lf 128654538801323)) (node (lf 8634004080183119200394) (lf 103359663538224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639370194860933196) (lf 130853293113386) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13624500363) (lf 3228009) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 136352327729216) (lf 32439284441139) (lf 32439284441139)) (node (lf 941365585509941392) (lf 81372987424776) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679219) (lf 130854635290686) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 13087719478) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064487979) (lf 900819992575541302) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711884953) (lf 1062926485121531916) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466164312)) (node (node (lf 1269907) (lf 79171279978512) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1080977173957427276) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 91270471270436) (lf 15906709733) (lf 15906709733)) (lf 1153061709118619838))) (node (node (node (lf 7231862348606289805445) (lf 3309885) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 109962840309806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 14161576004) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590573) (lf 15570108464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774698310208405636) (lf 3228021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 93467615510536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 17181802604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 1423205656265465908) (lf 819750793585803310) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 2056395) (lf 9003056020057410568204) (lf 2056395) (lf 2056395)) (lf 8389615675)) (node (node (lf 417827) (lf 10200875032) (lf 417827) (lf 417827)) (node (lf 8412670172896167502018) (lf 950367282642059272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 127554355527716) (lf 16577798375) (lf 16577798375)) (lf 1157564759124410560))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743823) (lf 12080382004) (lf 34637770743823) (lf 34637770743823)) (node (lf 100949364644900102929465358) (lf 140751649865788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 1098986069003108400) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11745239183) (lf 3506557) (lf 11745239183) (lf 11745239183)) (node (lf 99517816152213) (lf 17046683744) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 107761266884616) (lf 974931) (lf 974931)) (node (lf 136905641205973) (lf 1153055657642852412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 107214598307894) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823350956079) (lf 900815589428756526) (lf 69823350956079) (lf 69823350956079)) (node (lf 778319) (lf 130851414065166) (lf 778319) (lf 778319)) (lf 14020088509751603462204)) (node (node (lf 30239321546759) (lf 94568201011224) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120437257) (lf 14161133582) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 936839987327270950) (lf 136905372803303) (lf 136905372803303)) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 12885426216) (lf 57727649128457) (lf 57727649128457)) (node (lf 7969930299079227113608) (lf 950357389050527782) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 9002857875967457067046) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803498022609028) (lf 3473761) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1071961176664260750) (lf 14227767354) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750363153) (lf 140753327775852) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074449) (lf 1153024870645727282) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957263) (lf 900827138058944536) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841239) (lf 1135019264605519912) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 7674485122781442850828) (lf 5973385241) (lf 5973385241)) (lf 16712130791)) (node (node (lf 10330573011789929414664) (lf 105562780467216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575921) (lf 1116998268757737530) (lf 4362575921) (lf 4362575921)) (node (lf 1990851) (lf 103364025614356) (lf 1990851) (lf 1990851)) (lf 14093884496544902398014))) (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 13691617356) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 116012436029488) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 7674692304856976687146) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797105876965343236) (lf 3195245) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031319406406334308386) (lf 113263120072776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 129755526299716) (lf 16846332147) (lf 16846332147))) (node (node (lf 79724123619464) (lf 13087801408) (lf 79724123619464) (lf 79724123619464)) (node (lf 94902964506261946789871642) (lf 927851485944463432) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761883) (lf 103363488743436) (lf 761883) (lf 761883)) (lf 141303956300009)) (node (node (lf 10335993998) (lf 918828891647868944) (lf 10335993998) (lf 10335993998)) (node (lf 55531042054213) (lf 1080980472626577486) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 93469494558756) (lf 16443613413) (lf 16443613413)) (lf 141304359002361))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994347) (lf 11677728814) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886822541) (lf 15973638254) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 2097200) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 3408249) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 29140480991253) (lf 16107814990) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 855758700152225800) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 8560145037491505184828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46730922074131) (lf 139651063988264) (lf 46730922074131) (lf 46730922074131)) (node (lf 139100905971885) (lf 9150404811357684154414) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810525) (lf 6936723447322287325198) (lf 1810525) (lf 1810525)) (lf 17114833147)) (node (node (lf 10773348927599102173218) (lf 100065759117336) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8412670172895966150788) (lf 950340894631034892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 7674692301558441803812) (lf 16040911047) (lf 16040911047)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61027123585039) (lf 139650057355316) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405532717199) (lf 1062965523287736382) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058031) (lf 1071971067906097200) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460773) (lf 138555109113976) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 130851011411976) (lf 974871) (lf 974871)) (node (lf 139104664461493) (lf 1153052359242137662) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 918844288233209928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216672815) (lf 7600977388355065577518) (lf 69823216672815) (lf 69823216672815)) (node (lf 876645) (lf 8781496933888400261134) (lf 876645) (lf 876645)) (lf 139105067245805)) (node (node (lf 127005875364007) (lf 864774695634288664) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135164195684672269221896) (lf 936826793389326350) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 6936777503711955402790) (lf 132506789388489) (lf 132506789388489)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 14227767336) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8560262142083443753096) (lf 936839987528859686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8560226090190170095654) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622097) (lf 16912449594) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595529) (lf 630578717843881992) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 114361826410556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 44531361882121) (lf 131954482806808) (lf 44531361882121) (lf 44531361882121)) (node (lf 855784546461073558) (lf 139654083887144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 90169349013516) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 972861642219094152) (lf 116557896908816) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922748) (lf 138554572243002) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 129752305074196) (lf 7047258181) (lf 7047258181)) (lf 141304358985967))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884139) (lf 1966252) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344237589254090412032012) (lf 17181597744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1153049059365027882) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1207006482650996740) (lf 3342701) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 133602945179827) (lf 136352864600136) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728707) (lf 1153011673687425032) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 129756331606096) (lf 16846315699) (lf 16846315699))) (node (node (lf 114358941237384) (lf 13825065027) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178115550791936065562) (lf 954875282731991116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608356753915930) (lf 134149814779916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445854497302812360920)) (node (node (lf 104463940632718) (lf 7600842263873569800208) (lf 104463940632718) (lf 104463940632718)) (node (lf 117111747322053) (lf 1728607) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 936838887815643172) (lf 16443547813) (lf 16443547813)) (lf 141304358969537))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 139649654702126) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 950363987596787772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 1044938474622779440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 43433863536647) (lf 3506553) (lf 43433863536647) (lf 43433863536647)) (node (lf 64325524299813) (lf 14227865684) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 1062924286098276360) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 8781532987974186729532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182836929063844724740) (lf 16107724972) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150149804) (lf 131953072750638) (lf 138551150149804) (lf 138551150149804)) (node (lf 6241820749) (lf 846754799298150414) (lf 6241820749) (lf 6241820749)) (lf 17114816747)) (node (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 846753701330124812) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 7674701308757696561188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293443))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218744414351) (lf 112162400469046) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416623758) (lf 950373883738456132) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203773485263) (lf 140753058463792) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113811198697607) (lf 3539327) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675319574692) (lf 864786790262095912) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023641) (lf 7231970428395444469768) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618382004) (lf 1153052362060709992) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3691192343) (lf 131955624009812) (lf 3691192343) (lf 3691192343)) (node (lf 12953575599) (lf 1080977171944161326) (lf 12953575599) (lf 12953575599)) (node (lf 942187) (lf 6567779561946705330196) (lf 942187) (lf 942187)) (lf 141304224653501)) (node (node (lf 126455515504774) (lf 7822284261949826400280) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595147973) (lf 950350790772703252) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 103365233573926) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 9150539907251877609496) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1062965520469164052) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 129753513033766) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 136351656640566) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523155985) (lf 1044951125986181200) (lf 44535523155985) (lf 44535523155985)) (node (lf 9372026984762366017710) (lf 114361155321906) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140973581) (lf 107212048171024) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 105557411708968) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 1153025967338799112) (lf 2023623) (lf 2023623)) (lf 8523817079)) (node (node (lf 1237139) (lf 774702708455309328) (lf 1237139) (lf 1237139)) (node (lf 17114325175) (lf 1116988373153349678) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 6936723450620822208532) (lf 1990885) (lf 1990885)) (lf 9445872513900345131196))) (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 17046683688) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980235) (lf 14161362986) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 107763548586026) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381430800) (lf 116561118134336) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 132505178579089) (lf 78074452492296) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153054011731837136) (lf 17181409340) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5435957257) (lf 1597612) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399027) (lf 131953073684526) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564368537) (lf 9395634188) (lf 14564368537) (lf 14564368537)) (lf 13872496543863466164312)) (node (node (lf 1269787) (lf 139647641436176) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 954873078608461896) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1153024868632461332) (lf 7852564549) (lf 7852564549)) (lf 140204578824383))) (node (node (node (lf 11074183301) (lf 3195197) (lf 11074183301) (lf 11074183301)) (node (lf 846771849111306380) (lf 100067235512366) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301381) (lf 1062965522482430002) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091565) (lf 12751192112) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089971177462849682) (lf 13690994764) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 6936723444023752441864) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 17181769832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10134659219) (lf 1597536) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 139654084264062) (lf 68723839311925) (lf 68723839311925)) (node (lf 1728715) (lf 9002893890470824935436) (lf 1728715) (lf 1728715)) (lf 1153058410180968664)) (node (node (lf 303139) (lf 1080977169930895376) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 14161084424) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 103365099356196) (lf 7047274535) (lf 7047274535)) (lf 141303956250817))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770743847) (lf 112162266251316) (lf 34637770743847) (lf 34637770743847)) (node (lf 61028197556295) (lf 1062965523153518652) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538449985582) (lf 140750239547440) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9731956871) (lf 3391869) (lf 9731956871) (lf 9731956871)) (node (lf 103915996995749) (lf 1966176) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 1153019370268934152) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 8781695117560772362300) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516071190661) (lf 131954482987054) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956091) (lf 7527172397661583638574) (lf 69823350956091) (lf 69823350956091)) (node (lf 16980353229) (lf 103363622961166) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675347548)) (node (node (lf 1026919682631049348) (lf 136349643374616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486430125394151096454) (lf 140751649472524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 11140464678) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 12080021544) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 1044951123033391140) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 7674692302657953431590) (lf 7181262891) (lf 7181262891))) (node (node (lf 900799099506311300) (lf 3375457) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 13422362682) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 1099005866588143720) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 134152364916786) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 26939175854089) (lf 878300893584719896) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 138546787074088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 639588116121894924) (lf 6510288981) (lf 6510288981)) (lf 8523800631)) (node (node (lf 12282159239) (lf 98965710602256) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260913) (lf 819754092120686644) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892547) (lf 97866467393556) (lf 1892547) (lf 1892547)) (lf 9445872510601273245884))) (node (node (node (lf 2483134469) (lf 3391797) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 1409082) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 116011093688368) (lf 1679437) (lf 1679437)) (node (lf 1639378441399517260) (lf 134151828045866) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 138551351017536) (lf 32439284424723) (lf 32439284424723)) (node (lf 1080978823360118928) (lf 6936642379230459625480) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 7986896947) (lf 134153170223166) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697059469) (lf 1597498) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487963) (lf 1116992774689718326) (lf 33539064487963) (lf 33539064487963)) (node (lf 1117012018828214424) (lf 1098955282677366796) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 1693419988264484952)) (node (node (lf 1269899) (lf 1143993478645350416) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 9298113888429124780108) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6936723459416915230756) (lf 16443580645) (lf 16443580645)) (lf 1153061709118554302))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 112161863598126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 14161674320) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 15838576688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918813498284261508) (lf 3277173) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834789) (lf 139651667968076) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 7010528434717234380808) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528306045013) (lf 134156391448686) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013756563) (lf 17047249022) (lf 12013756563) (lf 12013756563)) (node (lf 106115557138605) (lf 7379517380278345973806) (lf 106115557138605) (lf 106115557138605)) (node (lf 1663131) (lf 6936714440123032567822) (lf 1663131) (lf 1663131)) (lf 8523833459)) (node (node (lf 1351717) (lf 11543969816) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1062965519663857672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863)) (lf 1157564759124345024))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049810447) (lf 16107601972) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929432590) (lf 950367286265937982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 140750642249776) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13892722831) (lf 3539325) (lf 13892722831) (lf 13892722831)) (node (lf 134702322573477) (lf 16644964472) (lf 134702322573477) (lf 134702322573477)) (node (lf 778311) (lf 114358336749576) (lf 778311) (lf 778311)) (node (lf 136905641205941) (lf 1153029269497610302) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 810731505810817156) (lf 1135014320695902262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576148527) (lf 1080973873409228846) (lf 34638576148527) (lf 34638576148527)) (node (lf 1040479) (lf 17181032462) (lf 1040479) (lf 1040479)) (lf 141304224768245)) (node (node (lf 56628540153895) (lf 900814493675225112) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 950362884998135822) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1071947978161651750) (lf 132506789404873) (lf 132506789404873)) (lf 3277077)))) (node (node (node (node (lf 1138823) (lf 3326251) (lf 1138823) (lf 1138823)) (node (lf 10920688686960707141640) (lf 13422362664) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8560226109437932765320) (lf 14161330214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 1153024869840420902) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 786490) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858317001) (lf 140753461993582) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419363537) (lf 7674701316454277955634) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 44533509398543) (lf 918841536568459288) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802505322675) (lf 131955623100456) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288969) (lf 1152999579327774732) (lf 6510288969) (lf 6510288969)) (lf 16712130743)) (node (node (lf 84122774184073) (lf 109960827043856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047702576) (lf 1135012667535654970) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1089999768121016514) (lf 104463537258516) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 14093884496544365527102))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 13825835086) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 127557509644336) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 8781496949281563050026) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797105876965343236) (lf 3244397) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 116561655005256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 696403) (lf 738665108900970504) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 936828446616682632) (lf 13423370312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665770) (lf 109962706288712) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 107761535320076) (lf 1007691) (lf 1007691)) (lf 141303956283625)) (node (node (lf 12751945878) (lf 6641611572038928285712) (lf 12751945878) (lf 12751945878)) (node (lf 97926681079912863791333380) (lf 131955220545614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 11006246948) (lf 15906676933) (lf 15906676933)) (lf 141304359002353))) (node (node (node (lf 9597689991) (lf 3440961) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349391) (lf 16107552814) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132676) (lf 16376291444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 855787287454646320) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 136353267253326) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 882780298319101960) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389300) (lf 1153025970828460092) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46730922074117) (lf 107214062059566) (lf 46730922074117) (lf 46730922074117)) (node (lf 105565801316524) (lf 9371765740242601426990) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510321749) (lf 1153012773601722382) (lf 6510321749) (lf 6510321749)) (lf 16980599027)) (node (node (lf 10773348921001831055364) (lf 10201022488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 76971384373260) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 8781496945983028166692) (lf 16040911015) (lf 16040911015)) (lf 3227907))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169870) (lf 12214288438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656582) (lf 1071972722542493758) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140203907735759) (lf 1098992666072973360) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198697611) (lf 3441023) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460757) (lf 139654620758136) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 134149546344456) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 9002947964452679057476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 927851487487967304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691372719) (lf 918829987938271278) (lf 106115691372719) (lf 106115691372719)) (node (lf 942181) (lf 1153024868229808142) (lf 942181) (lf 942181)) (lf 139105067245757)) (node (node (lf 127005338427527) (lf 7379562404179991855128) (lf 127005338427527) (lf 127005338427527)) (node (lf 99135754527527676485877768) (lf 1071972719321268238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 8560090982201348735014) (lf 136904835899593) (lf 136904835899593)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 786472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1663051) (lf 1044951123167608870) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 846770192460939306) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 35737416572945) (lf 17046683706) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 76974940848136) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419314385) (lf 127555966140476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288473613) (lf 1135014318682636312) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 95669054816302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 1153011673955860492) (lf 5973286937) (lf 5973286937)) (lf 17114783927)) (node (node (lf 118757524684948) (lf 9664462864) (lf 118757524684948) (lf 118757524684948)) (node (lf 140750441922748) (lf 9298077853035035983936) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 130851816718356) (lf 7047258149) (lf 7047258149)) (lf 141304358985919))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 16644407416) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 14161428530) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 11945787440) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 133602810945683) (lf 138551887888456) (lf 133602810945683) (lf 133602810945683)) (node (lf 1990867) (lf 6272640657369000624136) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 134154378182736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114358941221000) (lf 13826023502) (lf 114358941221000) (lf 114358941221000)) (node (lf 1548349) (lf 112161729544268) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 17181016076) (lf 1810643) (lf 1810643)) (lf 1153058410315284712)) (node (node (lf 4362280977) (lf 9371729694952907980816) (lf 4362280977) (lf 4362280977)) (node (lf 125907840344261) (lf 950337595827666952) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 140748494602276) (lf 15369543845) (lf 15369543845)) (lf 141304358904001))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 100067638165556) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 950367286131720252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438094895) (lf 1071960072789655600) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325524299797) (lf 16107864148) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 1098953083654111240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 1153029269363392572) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645284720644) (lf 107214061125678) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1135012671898681516) (lf 1116988373153038382) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389369941) (lf 855761998687109134) (lf 8389369941) (lf 8389369941)) (lf 1144052860663513322)) (node (node (lf 125905692565637) (lf 113259898847256) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512007) (lf 950362884863918092) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 8560226089090658467876) (lf 1908841) (lf 1908841)) (lf 3350935))) (node (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971431) (lf 113261912113206) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071970524325265550) (lf 1062965523690389572) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140203773485231) (lf 140753863868464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13892968591) (lf 107212584542232) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675319574676) (lf 927837185984806952) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777815) (lf 7674692286165279014920) (lf 1777815) (lf 1777815)) (lf 9150688575524852891828)) (node (node (lf 10268893331) (lf 16107724896) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117039) (lf 9150512897748741242926) (lf 140200686117039) (lf 140200686117039)) (node (lf 876611) (lf 90169885884436) (lf 876611) (lf 876611)) (lf 141304224522429)) (node (node (lf 126456052375686) (lf 9150449835259330035736) (lf 126456052375686) (lf 126456052375686)) (node (lf 110514274869385) (lf 116008409235476) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 104464745218086) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326245))))) (node (node (node (node (node (lf 90119) (lf 3424553) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 1116976278525444120) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 950350791846445092) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 130853024677926) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 138550679928886) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750412361) (lf 1062965524495695952) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 127555295051826) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175854093) (lf 13087473688) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307680295) (lf 116553870164008) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 9003056017858387312648) (lf 1630359) (lf 1630359)) (lf 8121147447)) (node (node (lf 12282159251) (lf 9664004112) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 1135002771931267118) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163)) (lf 9445872513900345000124))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498123) (lf 11678351406) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772278987) (lf 116010422517808) (lf 15772278987) (lf 15772278987)) (node (lf 13429788191944845590604) (lf 127554758180906) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381381648) (lf 12885688384) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 132505178546321) (lf 6936615357632695353352) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731804368) (lf 127556100358206) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44533509398537) (lf 13087653934) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638710399019) (lf 1116988376643207214) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 846753699786522636) (lf 16711885001) (lf 16711885001)) (lf 1693419988264583272)) (node (node (lf 3959644179) (lf 783705503087001616) (lf 3959644179) (lf 3959644179)) (node (lf 565315) (lf 1080980472223924296) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1153029266679037972) (lf 7852564517) (lf 7852564517)) (lf 140204310388927))) (node (node (node (lf 13221666949) (lf 3244349) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674276) (lf 11677417518) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 14161510460) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 13153894448) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 133052988022930) (lf 16107798604) (lf 133052988022930) (lf 133052988022930)) (node (lf 102762974726248130400632900) (lf 7010510420318724866056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867109) (lf 130857722298476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 1966275) (lf 10403094675) (lf 10403094675)) (node (lf 1423172670715281460) (lf 7379508373079091216430) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 2056403) (lf 1153029266142167052) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 319523) (lf 131951059795984) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 846751502306869256) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 104464611000356) (lf 7449927719) (lf 7449927719)) (lf 1157564759124410608))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 113261777895476) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929465414) (lf 1071972722408276028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584176538181550126) (lf 936856480001851440) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915996995733) (lf 16643981408) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 103363220307976) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 1153049060572987452) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108257235077) (lf 107214464090164) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211759) (lf 7600959373956556062766) (lf 35738356211759) (lf 35738356211759)) (node (lf 138553297895628) (lf 114358739402766) (lf 138553297895628) (lf 138553297895628)) (lf 14020088513050675216444)) (node (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 950340894765252622) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 846767993437683750) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3326221)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 57727649128485) (lf 12214255656) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 1062965521542905892) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8560136018197622521894) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 3408225) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664260774) (lf 13690830906) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 140753059340392) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192107217) (lf 17181327410) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361898505) (lf 878301993096364056) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 131954280759336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385289) (lf 78074720927756) (lf 5973385289) (lf 5973385289)) (lf 16712130803)) (node (node (lf 1253401) (lf 100065222246416) (lf 1253401) (lf 1253401)) (node (lf 4362592317) (lf 1080977172481032246) (lf 4362592317) (lf 4362592317)) (node (lf 1990891) (lf 6936777493816350752788) (lf 1990891) (lf 1990891)) (lf 2089087))) (node (node (node (lf 4630618117) (lf 3424565) (lf 4630618117) (lf 4630618117)) (node (lf 128654404575370) (lf 12886310976) (lf 128654404575370) (lf 128654404575370)) (node (lf 59928820162629) (lf 116011630624816) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788191944845590604) (lf 17181261866) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 139650862661696) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080978823360086160) (lf 8559955857719852957704) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 111830139851395719213236274) (lf 17181425726) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114908697059465) (lf 12885426211) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624059232307) (lf 139649520484410) (lf 67624059232307) (lf 67624059232307)) (node (lf 761931) (lf 140746883989516) (lf 761931) (lf 761931)) (lf 1693419988130267224)) (node (node (lf 12819062927) (lf 819749699845537808) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 131955086327884) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7674593222366639472676) (lf 15638241477) (lf 15638241477)) (lf 1153061708850118846))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 113261375242286) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 15570985064) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 15972810800) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 3252619) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 33538661834773) (lf 116562057658446) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307415701) (lf 9127198728) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528305913909) (lf 17181868148) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7748434236364146507923) (lf 13087014952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472885) (lf 7600878309163263246382) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056347) (lf 747675606690611214) (lf 2056347) (lf 2056347)) (lf 8523833451)) (node (node (lf 29139809902597) (lf 95667712540696) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 1071972718918615048) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 17181212708) (lf 15638257831) (lf 15638257831)) (lf 1157564758855909568))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 136351522422836) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 950373883335802942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 1044949469739221040) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198713999) (lf 3359103) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702322573461) (lf 16913399932) (lf 134702322573461) (lf 134702322573461)) (node (lf 974919) (lf 127552476479496) (lf 974919) (lf 974919)) (node (lf 136905641074869) (lf 9002947961154144174142) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954846693886673028) (lf 1144021519950659638) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 9150485876150976970798) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 7674692289463813898254) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224768237)) (node (node (lf 88859811084653856798556166) (lf 7084333434206809341976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 950363984509779982) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 140748628820006) (lf 136904835915977) (lf 136904835915977)) (lf 3408153)))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 1204359) (lf 1204359)) (node (lf 10920940892388331929608) (lf 13690830888) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8560262138234951729288) (lf 950362886608748582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 1153025969352065062) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622121) (lf 1966138) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595533) (lf 140753864646772) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347177) (lf 104466221613116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140957193) (lf 954870333587488792) (lf 1140957193) (lf 1140957193)) (node (lf 135801968418983) (lf 16106913832) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 666609713886167052) (lf 8120967257) (lf 8120967257)) (lf 17114783987)) (node (node (lf 119307280490633) (lf 112159850332176) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744829) (lf 131954817695802) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (lf 14093884494345342271550))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 14228488276) (lf 130303739125925) (lf 130303739125925)) (node (lf 59929625468941) (lf 129756532932656) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127639757) (lf 1153024870108856362) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006482650996746) (lf 3260781) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 92487031319405306755432466) (lf 13422559304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942163) (lf 90169080578056) (lf 942163) (lf 942163)) (node (lf 16846348531) (lf 17181474884) (lf 16846348531) (lf 16846348531))) (node (node (lf 936828446616682632) (lf 13691805772) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665754) (lf 131954818515016) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 114358605185036) (lf 614427) (lf 614427)) (lf 141303956283609)) (node (node (lf 12751945870) (lf 6715398548333900709904) (lf 12751945870) (lf 12751945870)) (node (lf 97926681115941660810297348) (lf 1117009263874277460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 846766893926055972) (lf 15906676901) (lf 15906676901)) (lf 141304359002305))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060971) (lf 136351119769646) (lf 61026184060971) (lf 61026184060971)) (node (lf 8117504253868195217548) (lf 2097363) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 882808885621522480) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412501) (lf 138552290541646) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406084) (lf 936823494652854280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434528969722038816768052) (lf 7674728343549600366652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 107214598930486) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551351550132) (lf 900815587818029102) (lf 138551351550132) (lf 138551351550132)) (node (lf 6510321741) (lf 6936741461720796839950) (lf 6510321741) (lf 6510321741)) (lf 16980599019)) (node (node (lf 10773348927598900822020) (lf 105563317338136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302198343) (lf 116007872364556) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 9002857874867945439268) (lf 16577781927) (lf 16577781927)) (lf 3252619))) (node (node (node (lf 79791760605869320014209030) (lf 3375445) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 91277957943850287122137102) (lf 105565330604086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 1098994320306765886) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140203907735727) (lf 140751447654448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 17180983304) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618513108) (lf 1153035866970128452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087250813060) (lf 1135017070347386952) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575607) (lf 7822347324439237607470) (lf 12953575607) (lf 12953575607)) (node (lf 827459) (lf 1153035863346249742) (lf 827459) (lf 827459)) (lf 141304224719085)) (node (node (lf 100067236438150) (lf 7527136356769936703512) (lf 100067236438150) (lf 100067236438150)) (node (lf 99135754527527676485861384) (lf 140751649488910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 8781451911086266007590) (lf 136905372803273) (lf 136905372803273)) (lf 3227941)))) (node (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 1966120) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5302231115) (lf 1062965521677123622) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 855777391849898026) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 11215908654132681310224) (lf 109964048269376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132505178595473) (lf 6936606350433440595976) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 129754989428796) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5435957261) (lf 1144021517937393688) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 900815594529030190) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 91268860657676) (lf 8120901657) (lf 8120901657)) (lf 16577781943)) (node (node (lf 972861642219094152) (lf 16107307024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922748) (lf 1080980471687053376) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852630117) (lf 134150351650836) (lf 7852630117) (lf 7852630117)) (lf 141304358953199))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 16912842876) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 950362887414054962) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 1044932977064558640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787531) (lf 3211631) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945163411) (lf 139651399532616) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 747672308155727880) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 17181573200) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 14228676692) (lf 3422724115) (lf 3422724115)) (node (lf 35738222026805) (lf 131955086950476) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810635) (lf 7010609501709550452748) (lf 1810635) (lf 1810635)) (lf 1153058410315284696)) (node (node (lf 6509764625) (lf 918813493921529872) (lf 6509764625) (lf 6509764625)) (node (lf 112713432342661) (lf 950340894362599432) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 97867541135396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304224751857))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 12080070708) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 936852082156765244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538450182222) (lf 140750105313328) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 136353669906516) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 140746615554056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 8560226102284798001212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190675) (lf 900827139535339566) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 7600923345159537033262) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 936826793187737614) (lf 8389369933) (lf 8389369933)) (lf 2072701)) (node (node (lf 98967590576260) (lf 116558433779736) (lf 98967590576260) (lf 98967590576260)) (node (lf 15503843527) (lf 950367282910494732) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 765703199339659302) (lf 66527500509225) (lf 66527500509225)) (lf 3293449))) (node (node (node (lf 110511187370119) (lf 3490133) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015105904783) (lf 116560447045686) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1071972722945146948) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 103366038880306) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842263877932630150) (lf 9664225296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098977826827436180) (lf 95663954444328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 8560136001704948105224) (lf 1728711) (lf 1728711)) (lf 9298262528114529304756)) (node (node (lf 1253527) (lf 139654084452478) (lf 1253527) (lf 1253527)) (node (lf 17114341567) (lf 9371873826633658515502) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 6936714443421567451156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 139104664527037)) (node (node (lf 1035927981531652230) (lf 9298023787849274884120) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 14161182740) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465800) (lf 107763280150566) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162407))))) (node (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 1409064) (lf 57727649128487) (lf 57727649128487)) (node (lf 119310502109321) (lf 14161313828) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 134151559610406) (lf 7449960491) (lf 7449960491))) (node (node (lf 684626317392527492) (lf 3440987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 139650191573046) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 140751650029648) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 129754318340146) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 44531361898509) (lf 107213927677976) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579116744491030) (lf 16106602536) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023575) (lf 1153051256106614792) (lf 2023575) (lf 2023575)) (lf 8523800691)) (node (node (lf 1237127) (lf 11543904272) (lf 1237127) (lf 1237127)) (node (lf 1144019871287656622) (lf 1144009971320225838) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 9932505108) (lf 1925351) (lf 1925351)) (lf 9445872513899808129212))) (node (node (node (lf 4630585349) (lf 3326259) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 12081004596) (lf 95669055742090) (lf 95669055742090)) (node (lf 13893197963) (lf 1728560) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441399517284) (lf 129753781469226) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 16107700288) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 1152999579059339272) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1153054011597586640) (lf 129755123646526) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5436219409) (lf 13087703092) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399003) (lf 131953476337716) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564270233) (lf 936825693676109836) (lf 14564270233) (lf 14564270233)) (lf 1693419988264583256)) (node (node (lf 3959644171) (lf 864770297587630096) (lf 3959644171) (lf 3959644171)) (node (lf 1614019) (lf 131954817892424) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 747687701318516772) (lf 6778560549) (lf 6778560549)) (lf 1153061709118619886))) (node (node (node (lf 13221798021) (lf 3277117) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 105564793733166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 14161526846) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 13959299120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053122240658) (lf 136353133035596) (lf 133053122240658) (lf 133053122240658)) (node (lf 102762089264516544363790356) (lf 765686706665242632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727597867093) (lf 134156257230956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064114740) (lf 7600869301964008489006) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1728667) (lf 9002947933666353479692) (lf 1728667) (lf 1728667)) (lf 8523849851)) (node (node (lf 352291) (lf 1135039057157390352) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 950363984107126792) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040927463) (lf 114360215797796) (lf 16040927463) (lf 16040927463)) (lf 9482770506747171700928))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 116560312827956) (lf 61026049810471) (lf 61026049810471)) (node (lf 100948774286038799349235726) (lf 1098994320172548156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 1044942872669356080) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460787) (lf 16912449632) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 104462731952136) (lf 680007) (lf 680007)) (node (lf 139104933028021) (lf 1153052359107919932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136316053) (lf 131954483036212) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956087) (lf 7822320302841473335342) (lf 69823350956087) (lf 69823350956087)) (node (lf 794719) (lf 127552879132686) (lf 794719) (lf 794719)) (lf 14020088513050138345532)) (node (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 950349690858405902) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757233557544) (lf 855775192826642470) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3293455)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 475176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 1098994318561935396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 8781496947082539794470) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803498022609030) (lf 3440993) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1071952929991475342) (lf 13825065018) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 1099008065611399276) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363561) (lf 9002857882564526833714) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3288473615) (lf 878307490654584856) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841255) (lf 1144019866924613672) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 6936615359831718608908) (lf 8120901717) (lf 8120901717)) (lf 17114800375)) (node (node (lf 1677893641) (lf 9664151568) (lf 1677893641) (lf 1677893641)) (node (lf 4362592305) (lf 954868679756480570) (lf 4362592305) (lf 4362592305)) (node (lf 1925315) (lf 9002812830075578630164) (lf 1925315) (lf 1925315)) (lf 14093884496544902529118))) (node (node (node (lf 2483200005) (lf 3506485) (lf 2483200005) (lf 2483200005)) (node (lf 128654538793098) (lf 13423181896) (lf 128654538793098) (lf 128654538793098)) (node (lf 44535388872717) (lf 114354779979824) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441399468108) (lf 7010609518202224869418) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1206973497100812292) (lf 3178861) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 92484965266054652776169490) (lf 112163608428616) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1080978823225868432) (lf 1153002877594271752) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16577896691) (lf 114362363281476) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 12885450816) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638576115755) (lf 918844286689706056) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 97865930522636) (lf 1007709) (lf 1007709)) (lf 141303956300021)) (node (node (lf 12819030159) (lf 900814493138354192) (lf 12819030159) (lf 12819030159)) (node (lf 46734412161093) (lf 954876377143345230) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1153012775078117412) (lf 15638241445) (lf 15638241445)) (lf 1148555360443678910))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349415) (lf 116559910174766) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 15839420524) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 16375513136) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 3375481) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325524299827) (lf 13825212494) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704738771093) (lf 846751500763267080) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329300533) (lf 7231979464182001549372) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 16107724840) (lf 1220629) (lf 1220629)) (node (lf 139101174472877) (lf 819750796135940142) (lf 139101174472877) (lf 139101174472877)) (node (lf 1126020867216195738) (lf 91268994875406) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 8523833403)) (node (node (lf 10773132748219717271556) (lf 98966247473176) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8412670170696942895236) (lf 1098994316682887176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 7010609514903689986084) (lf 16577847527) (lf 16577847527)) (lf 1157563659344281792))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026049777679) (lf 138550545711156) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 1044951124778221630) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 1062963868517138480) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 103915996881045) (lf 17047617662) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 129751499767816) (lf 581655) (lf 581655)) (node (lf 139104664461525) (lf 1153051259730493502) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954862087250813074) (lf 16107724858) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216705583) (lf 9371846805035894243374) (lf 69823216705583) (lf 69823216705583)) (node (lf 843877) (lf 8560136005003482988558) (lf 843877) (lf 843877)) (lf 141304224768189)) (node (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877828) (lf 950367283044712462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 97867675353126) (lf 136905372803301) (lf 136905372803301)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 13825065000) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 950367284655325222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 1153029267886997542) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 26941189333009) (lf 16643981370) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858316945) (lf 5239505895649074839560) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057856721) (lf 107764756545596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175837705) (lf 107212585041944) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015642742935) (lf 138554572242984) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 81373255860236) (lf 6510288921) (lf 6510288921)) (lf 16577880247)) (node (node (lf 84122707067016) (lf 113259361976336) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953567420) (lf 131955220398138) (lf 12953567420) (lf 12953567420)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (lf 115457101795695841518534718))) (node (node (node (lf 10000343173) (lf 3506487) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059277) (lf 1409120) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 134154579509296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 9002893906963499352106) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1207006482449645572) (lf 3309933) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 100617462112403) (lf 16107765832) (lf 100617462112403) (lf 100617462112403)) (node (lf 1745107) (lf 6936714436824497684488) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 127557308317776) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358941237388) (lf 13825064995) (lf 114358941237388) (lf 114358941237388)) (node (lf 94905178124558541550600218) (lf 927853684967718988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 129751768203276) (lf 1007643) (lf 1007643)) (lf 141303956185305)) (node (node (lf 12751913102) (lf 7084333429808762830864) (lf 12751913102) (lf 12751913102)) (node (lf 97926681115943859833552900) (lf 9372081032898448162936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 855774093315014692) (lf 16443547845) (lf 16443547845)) (lf 141304358969585))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994343) (lf 138550143057966) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 855787288863948860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291535) (lf 936852081955274800) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43433863536651) (lf 3473785) (lf 43433863536651) (lf 43433863536651)) (node (lf 33538661720085) (lf 139651802185806) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 1044909887320358920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 8560172059089269456956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801122309) (lf 13087637600) (lf 46732801122309) (lf 46732801122309)) (node (lf 138551351550124) (lf 95663954542638) (lf 138551351550124) (lf 138551351550124)) (node (lf 8389402717) (lf 9529851918) (lf 8389402717) (lf 8389402717)) (lf 17114816755)) (node (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 14161117196) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1153024869706203172) (lf 15503777959) (lf 15503777959)) (lf 3285391))) (node (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 105015105904807) (lf 109963377180726) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416656526) (lf 140751649882174) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507191861423) (lf 1099005860212703280) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 846776247694688404) (lf 95661404307496) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777863) (lf 7010609499510527197192) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513076) (lf 9003083072441500418116) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 927853686511222860) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 927837187193028654) (lf 140200686117047) (lf 140200686117047)) (node (lf 876647) (lf 1153049057485979662) (lf 876647) (lf 876647)) (lf 141304224719037)) (node (node (lf 126456052433063) (lf 7600923333064909127704) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455614661) (lf 950349691261059092) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465828) (lf 1153019372282200102) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260709)))) (node (node (node (node (lf 873778601320824964) (lf 3195187) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10994736881380117200906) (lf 16643981352) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893214411) (lf 1098994318696153126) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 140748897255466) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430824) (lf 112163071557696) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132505178579145) (lf 1152998479547695112) (lf 132505178579145) (lf 132505178579145)) (node (lf 1153054011731837160) (lf 130854501072956) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44533509398541) (lf 548904) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107986125593821334) (lf 927837192293302318) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 6936723446222775697420) (lf 14564368585) (lf 14564368585)) (lf 9372063017957968363702)) (node (node (lf 118757524684936) (lf 136349106503696) (lf 118757524684936) (lf 118757524684936)) (node (lf 17181450430) (lf 131954281021504) (lf 17181450430) (lf 17181450430)) (node (lf 7315693637) (lf 17181081620) (lf 7315693637) (lf 7315693637)) (lf 141304358953151))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 17047060606) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 950367285460631602) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823917) (lf 140749434142768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 100067639189650) (lf 113263388508236) (lf 100067639189650) (lf 100067639189650)) (node (lf 1744981) (lf 6567788562548890320904) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 130857453863016) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422740499) (lf 786467) (lf 3422740499) (lf 3422740499)) (node (lf 68723839311931) (lf 113261241172046) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 7674692288364302270476) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 6510092313) (lf 1080973871395962896) (lf 6510092313) (lf 6510092313)) (node (lf 125908377215173) (lf 116007603929096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 6936777502612443775012) (lf 1892455) (lf 1892455)) (lf 141304224751809))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 61027123601455) (lf 105565196386356) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695823) (lf 950373883201585212) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182190) (lf 936853181466918960) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363464594523139899412) (lf 138552693194836) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 729171) (lf 97865662087176) (lf 729171) (lf 729171)) (node (lf 139104664576181) (lf 8781587031169715273788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235091) (lf 927848737299611694) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 864786792409727022) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 140747018207246) (lf 14832804045) (lf 14832804045)) (lf 68727732019261)) (node (node (lf 125355869642884) (lf 10201333784) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893165191) (lf 1062965519932293132) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004680) (lf 93469628776486) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178765))) (node (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458746027) (lf 12214599734) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523156041) (lf 1098994320709419076) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773255855) (lf 104465550524466) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1187857) (lf 13087408144) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 1144009971319816232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023635) (lf 8781496930589865377800) (lf 2023635) (lf 2023635)) (lf 9298276040562678857908)) (node (node (lf 10268893319) (lf 1144052856904466556) (lf 10268893319) (lf 10268893319)) (node (lf 12819292335) (lf 954858784957300782) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (lf 139104664395965)) (node (node (lf 26940786663461) (lf 9371810764144247308312) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 950362885400789012) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 114360350015526) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p36787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x58400f509b8ac21e2284cc41f0a9d425e2a5845aa12b19d43e750938dba164a18dc8e511a10c6618c8507063542463a486c9211f0d043b2508d8302422e291819aa11312cc36384c8a10f148c81f50858a82409a841c0851e4542062f388d0a0ff01fc03c801ea0fb1f041d0507b8d9a1c9a83cc703201141de1858335106641d6472883ca0e712cc1d784c4906323bc418467b8cf62162838c099003d41be80c88ce90b31c5438c859289b3148c26c485790b2215a836c8f510e72314439506b8de615843c250698d921c9a833c7051e0941961a683a0a0c7059c26c5061813e007a82fc7530f09417624e8478a0b71c4c39e50598bde164c31887550f01415e1ba905700a606da82bc37520523fa40d4801ea0ab158426c505382ba007a828c37f0639413e2a68784906b235441a47ef91aa1fba826c7110e1a164a7facff511d9232646688c8a0970df43d490498a9a06ca823c7590eae164a822c4bb0eae1aea7acc4b71eb1410e1358e5aa08303ac23a503f896e157c26c503d896e136281dc3b909a940e625b84d4912722544495037828e0afa81ac3850cea1eb2048c18707b61422047c08f001602427ffc5ef1ffd40ce33d867d0b2540be36d86eb0b251b5e3db870f0dae1b8c3a8902ea0631d2419f876487371ee41be839aa05f1e9c816c6670cda164a815c529033540a61ba9027831206ca812c5291ff9408e0d580dd036120e642c8838a0430d0c7f8501f8a4a17d43a04877a00a21da80ec6130455406e445901991de23b280bc5630c821e1a80ac56b0e160d9c3c850138e160d9c804501187ae105a807c8e511c521e643c876511aa239a806c2a905c1218e4728862a0170aa419a50038a52400a804c56b0e8e3fc43c8900791c6401647288f08fdb21dc47287eca00705f40cd50018b8e1e9a7ffc70f0bd2164c3ac86670f4d3ff60c0819a9ff712dc37486170b253fe636b86e30b253fde449889511b13fd6477884e9fe7060438d831c9fe31d1c3b24fef8e1e3fb63768feb8a421cf27f4c1ab0365074e01981d29fcf157c1dc84d69fcb175c2ea85089fc718643414fe18e361ea27cdc5d71f353f7e2c6814b05893f762c38fdb80ae07e27ecc03d019d3f5e11185929fab16a42fb4fd38b5617da7e8c5ad1e5e17ea7e7c81905413f362e981f69f9701740fa4fc98c26027411d822c9eeb3dd43f940d1814e153a066c0cd001a03427e3c52903393f16283819c9f87172435b83130f3e1cc438f4fc18b6e1bda7dfc60704d6025c10e48479182211a7dec14705da3d1a7ddc09704ca08727dcc3a508660eda7dbc3d9082d3ed60a38fb3807a05aa7d8c44f0a9d3ebe2e485929f5b0f6c00f4fab874a130c1da4fa98b0e16340fe8015058d3e9e009801903fa16241634fa58c06189a7d1c093020a02ba7d0c51f0a113e7e2d585f89f3b011426981729f3701840fd4f27808a3c9a7ccc6b305813e5e14281fc8e871e843e4473b8e7613e43a148a9919a22a2785c5d300ba3c2a192c1c7064a0e2c7b14f438b3e3d0a7cac58d05893e4e40687d51e753e4608d829c9f1f18641144f8d8c36153a7c5c8cd11650f461d3845107a13e2628f84d8903b237440e4f878a9211623c5c6030b82189c2be88af11ba22623c1c7830a7e1e2a404c0291f091f4640487d10fbe3e1608d80ae9f070e9c1e84f8180c214227bfc5c70bf13df62e385f6919723044654f7b8c263de60ef800d045908f601f823d03b93d0e30281c7012a10cc7a14f7780ba07e27bac8df10313dce0518f129ee307d40fb80130b0e08ba7a1cf43043922e600a81728fb71f6c45c47fd91ba1ff27b7c0470b7607827b6c59d074a00b421983b70da218b2400c5c70e6617da3eac7d51001228e2be87db11453dae302821a9ed30e4414f4f678c1e18442a748178ffa237440b4f658d661bda411c7770e661bda3ffc7ff1017237c40547d78fae208a7b1c095068a08647ab88409ec33d5c3ef4f5f874e011c2dd83cc9ebb1e843e64f5b874e011c2dd83ce9eb3148426d4f5791ba202240fc7ff11be207a22ec1810a46067a22bc45d0a7a115a7aac42308b102de31680b71ea722dc3f1c8890fc53d463f08f4f919a21727a6c0470b76077a7a5c8b30feb23343fa4f498b4200bc0ea4f478d660b127a2c7df016d22763ea889d0af93d0e3148f41901223744574f3f857e0b04007858303c53cf62e085e09e77071c028826503d9332e2d98780998f1acc17586fa998b013c2e181ec9977331465d8cc704ae332a662cf3b198a094465e4f3b84c6093c6684f398152153a79bc0a31e6b184c1174f3391a623544294f3191ae219e46288668bff1a6c2fec5ff0afe17f2797c40507f21422796c6190d091a0630b86809e5714242a786b50b261d6438f4f299e1a06e420cc1ab003d104e20c84f708253c9e1d384d30b6e0f4230bc6170c2a153a792c52703393c8e293819e9e4322342f3c8e510ed17962f3856f0bc93c7e20e84389e3b109c23d4f1b82ce067278cc3d7083e124c23a4f1787ae11e278ac41f08a53c4e30c822e9e2314a40cf41a18e3a164a0cbc1a109f6065a787c6050c4d3c360c181a903713c2e14381fc8c6b18d432385929e1318dc32485929e0f0d7c782c2a906153c0e154833d05c13c0628e8726813f026c04f854e9dff051c1614efd8386074a77dc03d0195) (ReplayFast.packedGroup 6 0x4636299878ea317164c8c4c4250cd211ca8c3c87308d1461600c816aa2c306148b051838e9e4606381879088e3185c2388428a2ff0f5c23a517da17243dc3c2517b884611528bcc3d508cd45de01d83ca9ec7062c7b14f219e4213128bac1b50a0e15343d751739062419a8a9c5530d9a454a8b8c46b20da1e4a8b7c385215d45b626385e7111a15b28b5c183003d45a638191678e8e1e428b2c54b08f5458e1c381b6a2c30adc0a6515f8b6e0f328aed0810989456e20f84728dff0f5423546f98dfe160c37c4f759dfa3dd41525159883a119a8abc59b1df945562a986c722a715b479084c8a2a3060c0a6514f8c2e1a128a6c7f51df90cb61968880910b1f64442514b8b5a0f328a4c51f2079448604e80ce87df0fbc391511b8c3208b21f7c4ed07dd446633991178ea21e9a883d1210f4d440e20e8464a14f03ac82cc41f08e9002600487e0a0af1c4c39f4fff87ae103a7fdc08d006e00ec26d4fbb806e00ec26b4fb983163e9602c85089ed70f0c81c4f63830a007a434c43708ca21bc4344f498eba446a662c5e920b123be36c8ffa91cb148c88b46db8a521b6a46fc557220523760c4905691ab071c7b148d38a4e441a1fac50d07e9233638590a6918f1edc7ff432584a20c92462c2db2231074e2d381d29187165c7d248c1838a3eea45dc59f1f7122c61048cc4915b071c7b548a183863d2244ac5231e350ace0e482b28563072415842b583920ad2157c1c9055d07b60e281ec843b071c10e4219838e086210fc1c7043d086e0e3821a87670e941d943b5874a0ed21dbc3a5076d07460e181d083ab070c0ea44678ad2119a264c4b30991131625984c48adb159c2b647918ad61e423c9c56b0f251e3e2b5878e8f2f15ac3cb446d8ad211b2235c56908d511962b4846488d315a423441cf8386073a3e9c8950fa5002646680088fd323343f4488391be220a421c8df10851fce46f87f2913f237c458486d918a21b2403c8c5100d13ce46a84f2900b2354402489b91aa234a416c8d5105921fe472887e90d72394435482b91ca20aa356c8ef0d5922064778880907723bc41d484d909a230a444c84d1159217e426885e8fcf22243f347dd91121f723f5c8c10fd5221e46e88869133237445d46ad918e1ab22bec89f0af9221e44c857c910b22842be4883913615f229cc8870a712206441853890ff221429c44f390fe13ca3e9c88109e500263e98008904716ac411503b8a3e157c81d514782fa06ca3cac56b0f2945163828f0089ab158426a50e78a52439a878c52721e1436624c90d8a1871d448614fbf838e3efa663c5b9198d0f261d383c8879f0e9c1e746bb89761aea0a6c4bd0299137625b84dc89af12dc26b44db896e136a214c3ab08510f2e1d383ca879b0e9c1e643e387520f8a8a1c1811e2142be3a890aea08b1c5482243f5891a0fd28a0c73d0e7642e43869058a27f14942fa873ea27b1d643ab866d1ffe40bc39d513b83120dfc0dc51399d8e130c758513787b2142289ac4c3032144ce1d783f0a263107421b512f8bea1ce2896d023003d44ae8378726a25300d404351278b1217da892c5570e8e1c0c881512382f20c3226ac4b70dde1352800c7192001448637786dd205918c63188858a23f17242fd511d8a0e066a88dc78d0e8e1f2c3b285f50d7a1cfa88cc2dd1b85445e0cd819f02be41fa7c5c4c3186d21767c5885ca22b0214889c17d1e45444643e88e890c70f5478f83f110c621aa887c5af0bf144360c0819ca217079c70946db8e1e1cf43a086db1ffd442606e80e3003d441e25280850332141420b51038a2a440a882c7050e4d440e4718764a2032344391508d82ce423287fc48521a943f67998392a1f7215c1c950f99fea0e4a87bc7550ea6164a87ac5410a9a1e22432c8d510c943ce31d90f2a0ab1b9c82a50f38c62164a878c17d010a066286cc67721b12cee23f8b3aa1df1d441c290c2a1db079c6f150eb8e56233c476c8ef0ad623b43c84821919a2082874c6410f0540163a7856b06da1c2c3c8483da00a20f2873c7130e8143960be80e921c704e40d8807900fe43860d48418a0830f5c24d9040a1bf1c1439543f58bba01ac1d783f4a0c7148c8314fe187063f8286ec67301d61e9c281905c90c321bc43050db8186007a86cc0fb1e2d131e25984c6966b177459a50d780da43561ea83f29b6f14846db50d38e82172c28450d18f62433e387873ca0ab1ef482a50cd906a0c323ecc00911121f62831c6f320c5432e2d4859289b312dc2b084d893d70214252813890fb225443e486f91de21ba033c06700d627aa4c1c9af00da260a853c371214d432639c90451ffd431e1868831109d36de25b8db6a07712dc81d4fe7896e3f9a862c5dd0a3201ac1ea848707e5430e3d990c18cea1eaa85fc8e510560b7a85ec4fb0a0e1cf285dc5630c821e0285cc7110bd21ce26a6cddd1a9a09ac6f550b78ac61e0285ac201199913561df84d4a15f1ec438787a89f1312dc2b086f31f1141563c190af0e7936de372905499a333446f382011b6d42ce3de86a2a163079c6f35063896e158483150a982fa06c40cf819b01ba42a2857c63b0c624132856c7bd202d42ae2b18786a153057483f50a783ce0c32852c4991e2d20564628814a14719042b18788a14312dc83148e38e4e0c6e18d88e2a13f4204393509d82d2)) (q (ReplayFast.packedGroup 6 0x174c7bb44f18056073a184c5290e810c1e18484f1060d4cbe106820f19994cb6292852901194cae0518279045502c601683b31ea202c2994c0251df94c9e030805d08e94c962d0932323ff3d2c314446f8c1a174c346846f23fd4c8e0158efca643100c7af531f8c0e0954150931da466087298dc0510b86205e12c82a1102e07b22b7c56f0aee18a298cc095049e08726c5d3191b160b5c6de5319859a0b2c6bd527386f249ca98bc65b0f254c561ea848508cd4c4e35982c2a58b00d409492c4a6231834327530f8a4215843729038a61b19bc1ee8472a6170f0c22951978ac6465a984c4090b5a00ec1e753078b5216c439c53058a2612142b640a1828a028400f530384c209bc6f453018a264bfe2ab856c8f17165c3c552fd83120dd40db52fb8e0a177439452f991ea23dc439889308ca13842b652f78a4601fc0b28198845308a4117809d04954ac601d85ad08120f326f9c233007e033a6d3c703256133860f38e00997b372467682011c0132ce2b085631f0532c62d985b70f052d065a0820d040e08446584b419682083c1018cbc9683369c6594b35940e2cd45a04cbf99c2083c1018cbe99c337cc1008ce0a5eb00dc04652f386024bc60a382c6a5df080c1038db4a5db00e4975c5b503bd4ba616a8d809c47130c71152e784f63e3a665c5610dde332c81c52e594fe26340de89d0a47b48f439552e383ce38226d3c2091b4d4b865418a97055229b296fc01902e54b7604f929b01914b6e3da839ea5b340e40b952d79d16362c16e8dbca5ab49bc0758684a5a700f40b952d18ac218ec3778780a59f1eac3d68719208d4b362aa856ca5970df488452c98aaa122c2b652c781ee03c400f52c58132032a961c09d01954b06353846f0d3d4afe02184dca57b010c02384d6a20f1e1c8838784a57706dc2a5850508f54ace81c92b320794ae67848786a56f0b0435c86b70f514ad681e9039028e4ace022816aa5631c9c837878ea55f43dc8f452ad8cea1eb43d584f90e3214fc26b903d0b6e411a955c00b01954aa67f281fca54f3c3495281b91e52152c1ef8474a54b14140c384752547109c00f52a188f211dc282854b03713f9e28f8fe6a53f1844214529d8a3e105a94dc03d0082135a884d2872211441e3a88631220d44268848419a50e06dc0da818708313bc632d8ef0a53321643d640df81be039400f52978e921d9294ac09901f919ee3d4867b0f554a4e2f1929191121fea947c74f11d94a362a48452a5170f7c0738474a513163437d5067a00a20e483352878352060c0d952858e160c2a941c85f07654a06252813aa2a306a48a847698e4e0c6c3b4527f8ac649f6326878691571f74455527b8352153a93cc035019549de20e8468a4eb190c3c3516b830e45aa939c0e9036949c63828703150d49be1bc80e9036d49b627c84fb209547be8f7872aa4d7150429f837d234649a61be87a8a4cf0de40db526581f606d2931c4290a9d49862ab9234905f1c1491c42e1899220bc170525f8502089a92ec7f50fc1496e417900ca46b1b2491a52598d92495e1a09124a4ab190c12552538b121bea500c515140149463218244a49f1e54837872a9403143c28e8a00a49b172c2e48508976b154c2644a039406145c5da524b8b721bea912c5ab2449485e90b8190a4931c2c476c8ed0ad9491e07581b0a48b154c8d45243875e131a888d1111fe14906364912b8e8e44ac3c8523f8e4e48f67fb856ca477025c1298218a03b08ec80e4839907223e291cc50f0d8e156c8d45237a00a4064414482f90fa20ba833c36d20cd40361a0900ca46b238c84852339016206290cc5f524261cec28186eb082e486420752318de21e0a917c6411e2923b6476888a82eb158c320845282df05d4007816ea45b46dc235522b8d8e1c9a914c5250bea103a89ec70f0f5244f43d652278146007a912c5a90f05488e07d847aa4431d3c1b78790a43f19dc90ec49508ed486e2478491165d486601d8f82a42f01942095215875a1152909c7c3203d48463398472a11f1b44847520f8a0e06e2906c1ef003d482e2e385ab0b25482682387a6a40f1c0c39352058b62480e3068592a4031ee4867508f8e92423a8ffc2870d0947f67a783b2a3f7082c728485f90be1fea8fcc5b3079947de3828728a3eb06ac07881b0a3e70f8c28451f1898a420439151ef8fa623628f6c5b7079147ae211845aa3d31ac437b51e782fe022a8f2c6410c760f328f1c099019147861eb8472a3bf06040cf51dda04623928edc63521ee1e02318c63b0c61476620e88809f8b13e47e251d78c82128c35351d580820f2a8e9c54b08b147461ea9102a2db154c285848b075e45b28e7c0e7003d45063de9140a39b06e48e5c0ef01ea007a8e4c5dd21bd471e8ce87889e2b125478a51c58f6e1c3c3a051c38f621d448e0c70f0f4d46fe3859166a37b16ec7c151bb852e43b28dcc507033d46de4398890a36b05f40cf51b38902440a8d8c70d058146be1c181b2a35b190424f84530a921e228d5c3ad087146a684f84c8a34f01041e65187a30e23d28d2c46520da1e3a8d1c507036545fe24c917ea343156c0aa86d10991467e0c4871b07060c728cec54908b5466e38d83830f5d466600a816a89e723cc0bc84f2a32f43dc2a7519589e21c9a8c9c03b006a115a8c8c42108a5463e38b82b90d75) (q (ReplayFast.packedGroup 6 0x524637786490f11523e3a887b324e952362c0863f045e091aa45c03f2889522675082d71b95362e6c58dc31cfa0b446c854878a8611eaa42c5850b1617daa2fc57f28bd520e2c585910e3e504a9d5c5910b1e0eac9d5548198fe10cc64746838b160ea42c783ab0d0546a628791a8a8ff11ec3498474a8fb0604190547b86420c6438b82c4a503021494051bd808e46f2a3cccb1079151de11794758b02161c2fb547380860782a38c27d1e6d4bce97982f8a8df051c162546d83ea07dc02f8fe4a8d702a411754658e9e5192a34c2cd1d19519e27c84fb063d51968379180a8c70e841cb83770f89452e200914aa113143c84454618b6a0782a2fc5870c9d517627c84fb0639516e358875aa8b316042c686f6a8af014c04353b38e8e4ecaa2ac31906420614162431186260c4428454538e361eb29d9d3b322d151463599426a89f367c0c78cf4a89b1074240865b25f21e52a25c35d11d9512624092cca39f039c09c40e181c2473aa23c7bb073d51162dc81e0a4831c0c9205443893a11da17dc705113620d48a2830b0d7a0a9c17d544187be11eaa1fc67701da11daa1ec3d71f4150ee07c801ea42f0eb42619216a8731be46ce5423a8462382a1bc3d90bb150d61b788eca867075c12554318c66164a906c293241a0a429f6c49927d950be3a7848f11d950b63a388eca8570f5c9c2542980ae022a790c48b075e3c842b654278b721bdaa12c47708f60f5c2575423a03245a2a10c74f283f122c47652898b024a224dfc48b137d507636684c8a8373eec0cc541986361c92a0bc3430d921d92a0ac51d0e55078e116858103c5504e1d484b90a1150469fd84811561503e47f81c11285503655b85dd1439502e05d80c1003d4fee23f848b159d4576287915c81cb03940f793faa8133ad476484331a75345669584c31a29501e2c085870bf505360bd814ca80b399c1c88ed6a80713d4280819aa23b13e488e5367a6ce07eaa00c17f00c54ffe72883911d454ff69fe8e4307223a529fec38f071a39029fdc3db00c54fe62d68f82a7ef014c01a808aa7eb143c83d53f397d214229f8c8f120ea0cd29f7c4b30ab221fa396c93d003d01de494801e80eb01d400080768e4b1c94271872ca7db19dc8f053eb8e061574364834320114fa646793e7a0324f329f2c79520da49da8aed15d0e594f8e18082f70d660b1a9f0c17f00fa066284fc5190ab20ebc366909ea7bf0d8c19f93de99971d443d4867b09f2332a9efc7030ab21b1c80453dd8aba0ebc9e453db86c60d7c54353d983120dfc0db53d78a9606c2921c55924854f560dd93d3837e266a949c20d25254c6e103931aa35b158c8d651538a2a454a36dc7b70db520062d58800a7a30d2c1ce53bd830606c2501ca0114051ab628e90de896b12d435651af869a4ef265ec553197940563a390149be702746f951a1831246ba0e9c5112341070e0e181d2917700b445d53cf8d6e16342c486850d721eba26ac51f09a94f363a7836323014a8e23c847707be4a8a9e5c7190e2a411c81687aa9f4312dc7d053c98d8e427e84f84c4a78f12141ea846488e3153c052847091c71c0c4718ff090d3107443453c582fa067c811907ea787107498a53c189720ea4294870f0a114efe74e8d3108663a5a9dec7bf27771b9c3c153b98f860e829dbc69b027521e63688878a76b142c2ad86c710f321e426453b391e2403c3b153b186960e829d7c70f0f720c229d6c3a70b22161429184d72072059c37b53ab8eb6153a9d4c52924014e9e0c98508a74b1d1c2ab85150e0623b29d1c703251d1a0e341847aa74315343c3539f8aa623b29cec4a527314e6e1a783a0819f004400d80c9019e05d62518174a71b08a412249778e364e324b9c49502e925c623e922902ea25c4240848b12e525c64bb848512e105d61d383ab02e94e661d383a9010a149c2085395893a4e529cbc3a70756158c320845aa72b0eac1d49210a727190c1a88782a4530e9c1d49228a723148426b538f8a5212e41d48713271b0604284538b83120c829c4c3771fe54e1e373852921a14e16070842708e94c463db91c09fff4c44327860f0f4d32f6285856c968312647ff4537968232f2199c5db0d3d0cc6199853706614e0e2e386150b25455628a9154a4bf028c92f53818ada406c3c943d1808216cc1e8537f8ce219ac2c9501d813a40729bec61f0b25205e028881691630714458537b80ae021a975c03f25d54de62c081dea6ef17340fb53758ca21a829b9c5af0072077a037c7f90fba01ba038c07126e31f743fc534b844608849b3934b03f54dae2e6936aa6df29f4548836d15c14db60148fa2a6d71a547ea53699e823c3a92ed25d03a94d9e2c581f3003d4d962e681faa6c7015c029828ea41b088490653358f0a4cd43c453618b9a4d7e02b81faa6bb181410e48498fc621229adc15d22c14d663018628a6af00dc045534980524d22919c05703e90a8e91982a2a6ab015c9a9c5cd03f14d46490907f13094d3e39986f4a69b0f94253432d86560cb292ed25d015d4d2e00b8592a6931f8c0575339809e4ce29a3c5d303f14d161f685e2a687181c10e534180a603f2949c59b0b824a4c0e8533f8b82178a99ec0ff01954cee02b801ea67317140f653378c72164a99ac6430f994cce3a0873d0bd240ba98ec88910050a7698e829ca663) (ReplayFast.packedGroup 6 0x3f29f0c00b002a05cc9f0545f88664c927ead45f1fa9574e2a98555158157461a0955eab9f09143c48755045d48f628a923ca39f126c8e755cd9ede07842d78414ab97028c11755c98d92532aae3c05703f95716a30824903b9570e1be9446ab8356cc0d955bf83ce3852adec8e9112632f2addc17d0f721c3c82555b9a09656de27c95b2ab6b14a4ad9c19f0336014c01b80a0a9cf539c0f055b1807256be2d781e0ab5b028c11355ab897a12dc0b9446f88aa116c23786990f5e1f12a0dc52302ca506aad4d10920fe569e061813aa1c705f487152d18ea21ecc7f050938ac24b448498780a8e70bd4a3953458b2e170c9a255a5ab4a092ca388242ab4b010ca3081e104921604051827d045d483e00680fca14311c49074ea18a4642824b7c6f3069a43a21e0c51f0781258e7458ea10596372a4a7c94f12c625bcad1c1e72b430aa46f7501ba0364f32abfc86f203255fa13ac1e704e9554e388870d0b263fe4aa9559f8ce61d4498854a5a03221bc32d94a50f1d3e56294873c83c70b8c1188f95058a00640f1559d805202baacdc20d26455666028825903d9565e02b808cab2b36cc6e482071b51564e6bd82d51b9556467f291f2ab1f1c2c186558da6fe1a7aac5c351277556262b4855523b1561e2b087510f0156160a2816aab0712dc25d86fc89cf127c1de845308aa1a5401a841288c7139c231887eab031c6c3d7557f88d611a4276918caafb14140d8557b8f2a41b4236557982fa06da7cac00f001a08c47ca822c9e8b10cc7a25577857e0b0400a858903f955d66c88d9d05b235ea854d0a903524f1243cc55b0da221e42719008a4c3145493048dd83023c8c04188dca9af411ca6b55738be617b4823553b8f7a407a7b5c6e90a423daa97dc51925f543061bd90c0976b142c5da546b8a1654ea921c50d24854fde09493f6a7c3149c9f048018d1e20029dec1a927793ea630e946a9f4f0c3c13b8fa71f5208ba96ec4b725b948662929218998b1ef46624f45805a3d12952c183254949162879244a27b1edc89e486388fe218aab8c4210c3d336e3b08cdaaadf0bacab6c6b30df955ae2f7873eaad34c2401d83cf0b6e1cfaab3c69b0d2a115aab2c645093e1162ab1c3d9081d558633a9310aabf155c2858878aabb17b43a0555b8e8e1d9a688cd11022e3572aacc7470f25510620f9440a1831eec8604f49a03e14947a455578a4240fa06fc0df026955563289532aaa717bc39d541d8a2a5072a52c481294950ae24d942aaa9f17c4aa755518aae4242aa7c5eb0b25553621180aaaa97155c3b3521d8ce64872aa4c45b08ae107c2564ff18aae3fc2aa3c641093e114aaa2c4bb0df5550e33987ceaa83107c23b553f8c9a1e22a9ec6cd220950762a9941caa77154c2624b8d89122e32a9cc41f092a1162a9bc49f0d41487620f921c878b0f1426b53ed883e4fb290fc41f243d50ee7f38fbd207503ce079943aaa6b01ac1f95533883e124c8f055318d9a5302a97c41f092a4842a96c3dd20b954ae1eb95029fef1b3465e8ff729a54186280817f20c154a61ee8508aa4f17743955525a49a17daa26c5552899548e3a790eaaa4305ec0ae8198aa3f1d443d99016aa1702b4a8550dd8ea24372a8ed03d09ba147c7af53cba7961ea2a8dc5b31f0554660a3804302e507462d081d0a37313e48dc55178b760f3aa8ac84d10053f3e4418fcea1d71c0c87554e18ac6031432694e0aa27010c0ee551186a228daa87c89f1179543629381650781542e098813b01a611f4233418b83ae090a072c07b03160392a84ccb11f05541e36e94d6a99f1284a6751498ac2452284dc6f3213554163d987512175540e076867720b922464338890aa03191412554ff87aa11fc1f854fd8302420a8f7c05d03f546ae3649104a0b3147438291ee9763125c82c4b97883a46aa5cacb95090a2e5a5d2cba5090a2ec2a7dc377288d53e6479889b0e454856449887d0ada131423e9214a9ef45a443b9088a9eb0f1422a54f386760e5aa78c053003d48ae287922aa7bb14649ee54ef867e2a4a8e4c519239153b6251813aa6f3058c0cb422b807e02741199379045553aea058136a9d31b1c81854e78b0a007aa72c71b07024252370c6e10d75538e2518136a9c3107c24b8458a9bf166c0ea54dd8a0a067aa6dc5a703a90f061e08fbb25364af402454d9852a28728e8c47f23a1535e819949ea9ab053c844c55b2111534e2ee8724a9a3156c81854cf818a04eaa66c6f90a9214fc8f483c30b62114aa65c557247f145491f54c98cea527aa63c6cd0e493f0626b8fc12079531625286a6a987282414d8988a32b13948ca515989024562a60c3af297d529e20e94a6a97f143c2ac84c4a97b312c613811317d152ee6968cdd0202357a89bc71d226d32563e78c94a973060438d8fa107f63c92a5bc5b307910fbe28c83eea96b1a243c050dd8f6643723b4c7050ed152ce83f8196a963157481854af8de21b7c2c954ad875e3ad28f8c50f23e121b64368436a95719dc23b54a19ebe52841e643ef898a21ec2f3886711a20fbaa54c61d0851465644d9194a94f120c23354a589da440aa51c1d904893eb61d48faca94316cc122549f8e360e043d7549d8cee1a82a4dc71b0f4d526620e93ee962b2e0414a8b14a92f1b1c3b254958e321eba84ac7a9212a1ebaa49c6ef2079)))) (q (q (ReplayFast.packedGroup 6 0x2405756cf8d7a3a82b66c17d036606c407483868ed3143c3638768ad971c2c3ca550b88fe53fc032950aa8a70e0ca294d679c4a392412782531c023c2c6b356c98a061c348c555919f025642b63d30f074e5aa2ad0c2a9243756846de89b183fe38ea4d7d21b1362122c4d7527b897a49eab60cfdb2d8148be2b1922ead8b381c6d482d31bdd5b0e0c096c19f7a0c7a176c6b305d9585e0c0819f2c2e3f6ab5fc7110bd21d021b9d6bf22860dcc7ed56bf83ee07ec141807902715af67238dff03fe371ab5dc17911995ae66668cc103fe32d2b5bc379073d5ad61d78e44ad6720c4783568b8ac212dc98786e51b6e1cec7f583a70b5a0114388870d2b0a164c87b968a96370dc41b68b1aad6306f44c356af86ea0e7ab56c5890e3a0b1418e56ab81323beab54c5610a421b948a056a7890a391ab52c7150581496e1be839e83a71b440aa925b03a555ce38785252ae61d02b51ce01041a378ab50c30303ce0aa47088deead3f0aa4741569d89421162b4dc70f2c120c2279fcde51ab2099470d4863875e218a708cfcd28da15148e04d8385520d046f882c1206e3cfc3598d831b560b747085699850a3f32b4bc1bf13955a560df8a2c96672ccc513517da61e1b942b08cb122f95a4e1be90c1206a468e2a691a2ad2307dc7e68719222d5a3e0db81b50a0e1534934568d83ee3f2c0fa858b00161062883c5890bf5260e0aa941c8fdb1fb40c8406780ce260a59dc5610ea2441a599c15514692cbe597848516752cbe5998481165d5a2e7b38780ad13111c8a5531d88ea1a1a79dc5c30bc64c7479d568782e65a1629190389f5700c47d5485d90ba1892b41c03b23f15a062c686fcacff262c36489a0acfb0f94044567ba3963ca242fc85f038559e63e1839ea57f011c95f52758f820d3c93a53cfa79e0b12b3bd1a10a9a466ab3ac0e927b159ce8b58508ace31c4c29490e71f3e1cf2b37c71b0641542e1ea841d2a163c7ab36c37b288d11ae1ea848708d545c632d9170acd71d3c3c95601ac0232f2b34c74f249143a63e090e8a1f743ec44b50c98e1e4322b33c70f0f6e582439c56658e16463298ac515090a598c98a886f10e6222c47a856d0a5e4602b31c5150e0614cc29688ec8427079c109512b8d8e1c0c895518f8ea6463a8c6d3050cb6222c4379019231a4f1ab30d06d22053eee074910925363eec09855578dda555ab2fc013019559762b0854eacb714a4854526782fa499ab2cc6ed1d41595e29493c4acab124447655e182fa408caf0907eaca70eb435e946aaca30da4a26564f875e3992b09c5550902584a3cbc36f0cb61d3c3cb51c78ac619348e3564d9b8a37ec0ff8e42aa4b16bca9254738b7251cab25c2e9206d59260f6931d0bc1591e3818794a49f0da432d8703249d52560fb8fcd292959162af83b908a5590e7738e3504ce384ab20c38501f61ebc2a4854d08f614140dc563f8e0646a283cc55b0d8e41e2ab6c7130a52439c39e85ab2ad909d614b8274ac7b05ec0ae902aac77472c13e9286a3531b348d4563985520b0473e5637869a46563df83a09183170c30288c0a2e7015c9ab4f319e62431283bc17d036120fe3a486c906860aa4382883f0a62505c91a88e109ca45ca41fc705066a41dc8ca883eac6b04240818c98ac6705fc7d2525d8b424972b18cca1022a342a830c17b20c14fd638193f49e5f17249268f2f079e14842fe557581d64bf2a44c1ab03612316aba88c5291158be16c8dbcac5b0b3c4b152319b860b4c73e463b8c7648c2b15c66923c158a618485ab2751461e32d80d5230e1e3ab13c86f2032440c276878eac4b060418e5623a04a450c01b8172ac431c3477f561f86f20e62b0ec34b072d56e61be817d228e56e40db561b86f20e5ab0cc375072d56d6ada81b6ac2f0dcc1cf53f18e9e0db470ac2a927e2401263bcc7728da3852b0ace51072a390ab06c8f111e623e483a883510ae0cc4b068306ac27196c20e92f9262d41562949054ab17190c3de958aac233f84b07c54d234158361278392ac1709241778246ab835704abc406180c207e2b04c8c70eae4c42b03c70524c1581625d8508ac07079c4278831060d5806abf888aabff0d0c1c955fd82fe01f4791463d892a3c548c4930d0c7a164aac4c0bf018e007aa91c36f2a453e4e24092cd2b12222a460cf93118157ee38787acabf309e4afbc5cd1eed4df625c84bb0a8615149be55eb8b5a0f3a7cdc42d07d20eca747c401079122b67ab88ac9bab181410f4dc18b9a363a6d0c64508ad363e7cd81fb00be14226c6c4092bd526e60898461137135fe064809b036135f611a93729af335e47478d8d05b20b2c6c74d799af235f46ea82d51b7d35f616682db1b8135e66bc8d7d059e35fa6c6ce8f1b1a0b4c6d04e8f85ba0b5c1688e8eabeb004c00680869b4b00cc0178da4abe71aa415955f1802600340fc822103bd0016401881303da001410e55ef83125604af6c54d037157ae2d685faabd3149c7d6801f00fa1042932c37924c94b6e1be92daabcf03ac24e90e2abcb014c94a55e382fa067c9e295e1825a577e0d481b0abbb03ec9ec550d82fe038c0d8517b810a149c2af83b91fce1284a86841102be3eb405e917aa3cf066c8f38196abb7367c1688e8c82b304f40ac55d98402082c6f655d79a020fac76d42ed85da3bfaaeac0150032) (ReplayFast.packedGroup 6 0x2bdc5a48b5316a21d3c381850f273e2d3a57bc95b12b205f4841896106f20df41ae895f0aa6142c58e8aff2cd22d6c65e888f1136472457b4aff86ba0df41bc817d210625644ad895f12c2154c2858b1d171232f4447889b23922bfa58ecb6f2cd22d524adc95b06f22494b2d495b92c212fc0be837506f22c74294902b12b2067c81b807f12b62c84af18a432d3e2902590c01d02e5256e0be819f246601fc4ad8af72bc65af47238dff2b5e081c75b4b1d86f229141ba8379148625841bc837d06ba2c745c4870b0e9e2c8c2a9850b16412c8e1bc8b82963b2c741bc8a40964325644764b1d86f20df452c89611637143c802906f2a7927a635e923e92c30de4527817d20460de449288e492bf0de4528495d838a1714451495982fa420c1bc89e912b225845b48b7708fe2dcc0628b2092b305f48118379210627a44ae847d06ea438c071895912be2c6c2428a4c96370de458e4959a10625744728129032e067c0a7803d0a52007c4ac815d163612145a58b67248a2d1258dcb4d16ea49145a349e988fa05f407581b10a9606a423a84f707524f124b0c47d06f227a4075896121c527a64af847d02fa420c811837906fa0d744f4896116ae2da45bb88e50e9e11fc09d8b7f17022dcc03f850d15fa2c941d08b2317062c6c8eb86412bd6115a591c50d16452c963e087c3170a44ac5c14b238bba43aa4afc47d026e0de40be902301d6257c5284b1f8c8a1a8a4afc47d027601fc841895d12be2d94472848b16f22dc43228b1f08ad257e23e813b00fe420c4af848516d6239458fd517291a0f3a4f4cb6f16fa12145c3495f88fa12042428b631b422daa4aec95d090a257a4accb6d090a2dea116cd91031e33920eec1dd045a0a2e1bc8a24845b07741818a2501d249cc937828b0a8e06ac27d85071b1e161c2e9822d05210a2e074927305160a4c0d5911a83bb281c181824d03ce0774b468dfb06d628aa4a9c1e71bf5077650381dd06ba0df44a989e9165a05e4466883511e646fc1b9495386fa28fc50381e70e160d7480288f3106a0c340ee817913950776181817d24de07744ac85290f86067c03f923312a52c6eb2d835892a7281c7048e5103ce081c0ff89531d863734b2d95ae92b307748c7817d24de408c1138a070606420c4ac81e7163628ec2ee8a2e96372c6c7128e491ace095475f4b1ba6ee377c7048de30d1e095470249599642254c5928b1d0aae579c38285dd247a121458f41dda31e1d740be926f2046089c0ee90830bfa2cd45918a0706063384b468fcb1f9a0df43e28e391df209ac6bb41dd82fa49bc1818529033e48cc03f918f140e25640ee8b1a92b314a44ac90a8963705f4add852924de2d0c58d895902fa420c385916711e2403c81188e52bc6429cb5e80eb146e155c5d28b95211e2c9a8c7ca3d21774b6c1b950a7abc6438a662c563213131de075905c96671f04b574723a60a0f549164373a31e28f451b8a39147e190425194a506e628ec28a872313965a5493787c114561a9c51285db2a451c8e51f94a52046248c39188e514691c8e49184a321ca1c8c5138373147628fc32084bf18ee28b43e090e30d4e2ccc85d86a301d616ac2e386fb0b1a1a1a63bc6cd0e06145439388cf20324f345154723947e0dcc51d8703294a128c49187230f8228b40df89cb20c6439451a8a250aa6248c854908309ee28bc8c690a714651c8e3818515294a1904491856316661e043c386bd0de60d3451a8a2d1456154c1b193cd0e9e23b40df88f111e6272c2f3889b2106131439183e7145d2cce25186410ac615243a984530d4e1a8c2d6938286e728fca5284a31246158c3de83730dce42ec3a98cc523ad0dce3de892306e659d463b89cb2d162cccb704c778e261ef4294902522865afcb60914086e71ef45038a3f124628a4a5a852921ca28941b881e718ee0e1c29496bf06e63822a5aca271452272cb4a926f14562c6cb6e54a5831205f451489cb294a28aca55c36d2db952964918a27294a28eca5587c12d2952ae28b870b29561af439388cf20325bbaa55c6410f060d34b4a54a58a0e13ec2b187bd0dce42ec39c87531989463e51e96e7146e248c51d8a39147e28c43de96f1144e596c37389cb0a2e529451980eb093a463ca5584fb0a0a141c82e84750e7214f42a494b4a95706c40db85410a961534a558785069a0e1a8c7c6e70f7a06248c781b10e76150466256f1947e5bc44e5817d0a525bcc51496750e2640948a196bf2d821cf2b79ca3f2de2272c4918a2b2dd6579c51956f18a2e529451996f114525bcc1b68a2aade75bc45148a2b2dbb1c2cb6e9004ade355d4b4a54a5a892222c80c96ef145259d45128a2b0e9e5292b77d00514555bb61b8944cadd70aa480288f7112623cc41a836d0e165124272830aadcf5b9c51b8a29147e28c428a967503121c0c2aa8a2514561d3c1b7961311da28cc24580eb145e5ba60d8854b20815b9e51b8a39147e28ac51885550a2a1c14802874f06da23cc47688350902122c5198a2f01d64104a95854b144a281c0d881e702ee0c32b72c8f510e64742b71c41708260ef47d656e182de367a90fc0fb243d463e36f918eadbf152c22954e5870606240d9854d29c95b7641c8f0582f23c12b6dc1c114595b660b384daa48b1b343829244adaf0e14b6ac0e92af15b4e0b39556ada3)) (q (ReplayFast.packedGroup 6 0x520a4a7c36320f1162e074907683fb24cc4a1894f127624c407889470a2651244459019279a252c43791d10ca24f0c069888f1136223480780110b1e007400d858b002e243403b910512a22524877822f03fa24924a8c6bd074e004400e801b002e554436381bf124e1cb45a58904929f24c4a0783a7126a248c48dc4a3018a368248bcf332391244625c83a90a4625da0fec1fd08fe10741ea91d11222119a48ac49f0c8a5912488c26f04c209ac6ee490d870657ba485c765201e4402360c6c10f15241e1c18189036d18962858f2081e303c44a5891b07471ee492d42d185a24b5c169959284cb0e1411740f1874624c407889450f8625841cf40f18f1a03c449d858f0b16093432d86870c4a245c13280d3120e06245a38b510a4a245448884852c01241e32d824d0b2200742c58017058e24340fe894f120e25446fa82a90652242c1a58e0e92a3093c726494f8b1e006c126822f1c5109962c7801b049a08bc2c5801725fa07f46b48e2904ca094c6f546258f1a162c2c7824d0d0e24ec32d836f129e18940bc8928929f0dd4754462592521c2c3cb88f3106a233449040f18c4a23fc48d95bb0c4a24ec2c7801b0b16005c4a287c312325adc07880fd0d0e03546b4865b12950e661bd8398929b258cb17923092370e8c49849198036005c0be96b701fa06da489c4df10fd23ee3dc95fa8c4b0e8c4988625128a162c48488fa8c4b0e8c4988625073e1f0c4a24625874624c41d38011003a006c00b89190c4a244c3e1891b169e1cb248dc0110b0a078449383030b16005c0fd801d0b220b1c154891b2436254248dc01d0b220c0c163852906f62484b508924922700742c88303058e162c00b897912fa1ee41bd8fef03fa253c4b3462586ba244c49d8625128a4e7448d851312652466489850b06ba24ec3128919123a021448dc70b0e9e246c499491d8a5246d248dc48511d924661d189311232252c25f8011003a065c0b987b927520bcc1d0491992760e8c4988913010a24cc25f891b0bb6246248dc011003a4ebc4be87c306121cec1d0911d05e605ca48cc48500ca2d0c432888f1979244e1d189310b2200742c5801712f61f0c1d08909058e25a40fd89130696255a489c94d002216144b281e12b4124263e185290e264094b0b96c320b51896312894291f7004400e801b002e01da312c5570c49221e2a6878087631d3c3a4897e8747250c5a98b6716a624ec1d189050e9214a40be94130762222c80c896d200a252a1d8c557260a0ec465e847d12664e64a0743b18aae4c149c783b08ca707044cc43b18aae0cfc1d38011003a006c00b894b127a01dc49990130d7a2d2c81d89272dd624d21d1cb53074625fc48d938f12d6401447b8893076218962a98b62876324ec9828975076211f424489712732271a1d8ccbd16c50e8e5a9893b074e0e8c9878b6911f6247448a874f06c6142c2a98b6b197a4924476888b121a1c243839019168e1e4c98b85251232194c48489110f7a0dfc77583af0762244c4438641115e18947774b6b92e224625b4c93b271e004400e801b002e01dc1d3930f0022007400d80170e5a0d7c2858553281e252c3a7924908fa12149cc893296cf24145b2c17d278125c649d848508fa25c4914897492db1c04389896d06c61e425b1c3a70022007400d80170e5a4c3c4a44b5b870642ba5abc70f0f6e40d25aac2a906be39fa5a9c1bf12852d46290871328252d3e3768b4a969b148c26b4b4b8a465b625a4c2a91d150b4696b8d9d05a2372a5a3c7130312504a5a2c5450a112d0e28990fe966b030c596c08102751996309932a8cc715049d045778cc615dc3324b278ac240e2592c63f28612c8e389871b0f992c8609183ed00e92c762dc956e83431acc7cc8f4728aa00740d04aff8c0a4c6257bc5572b7a423a4ddc1671fcd25860788960936b06f44cc47ed8a1a1fb4921495f999e256e0878ca490c302649559294900705cc005920e85170f541d7841d29fe218423340f181e20de452240f192b60a2c1bc8a5102fa200c1ba837906fa0d744af89b314aa29644928989149e1454938874f0aa623b42448491091e29345248a4b1e3257f4293911301e2066c01b90529367059c845495f92be1f044d98a5892bf0d7452c895f074126ce521900511e2403c52a8a572aa229024afca430e9e0cec3858a551312290428a8e152c2a14c409388ec92b7200c1bc8a51139a06f44c4428b92be0a2c9dc495995fe0e9c987428b86f229141bc895914ae0d3c14549598f86200c1ba837906fa0d742ab874912b2400c4ad82f302ce296452189890e76293c38585f50a165954524495b86f20dd4521837506fa0de4401895920060cec3e1835d14b214a40be819f0e924014478900f1fe21af439d85f526ae014c0d88a41034638524acc9cd15ee0d744ac81bd136925664ac81bd13752566b6e81bd1365200e4af895906f22734401837914820df41bc8a5906f2256c1ae96dd14892bfe290917c90070de44018af786962892401c95906f2273457b837d06f22bfc4ad835d14b205e42ab85150e0a45a43a388f321d623b444d87ef106a0bec393830d029e1b142e1819107da082445888031112178a57bc37915ee295a57fc3a106f229543e18a5295ef41f44b0c37914a5256e1ba8379148525661ba837906fa0d744b0895912b6) (q (ReplayFast.packedGroup 6 0xa148becf8509e10a1614285d304163f6c5e14f978b4a07547c2cf850ff120962e98f968f8f12ec25c92048af702543e38c070af6449c40887e310122ff22bdd17d22ca0cbc04a81c705922ff46228c4718a200a409e82f10ba60a1462981f903ee012c18195f3104a1f5c3ec880f0af608728bec25504a631441438be8909b181c89385c11026213432f47c7980e459419787c68fa31f4489347c7812a13fc27a8bfd188a304c62382f1049e45f49ae9127189e3144839873f18aa0e5434587a10ef21f1a8bec029012a1f428b2cbfd012a00a48b2813d0052025416482b50af21f4410f5165904a3e163f18f84a2ab12ec25b85ab0eee4d3a59cc0ad0a760eb42a1845b096e2ce4627512784aa4d0a88dc4bb097a0b1288cc42b237944060c789c8a1ff140427a819ea1c712dc27e84f5082a105c22391bca14f1a64327508f8b865662845c03b2a3541f61f2808ea0e7171c8394b39898610cc59c5073897612e42d49202a0db00f4ad550598ec228f2829c035097212f404c94f09f5f157c22c4895830222527d5c43118f52e862488ba09f37143483947a58a061e942394d339a6a34cc69b496395e21b4456e494d929a48c44b14f7383020c7a699c42d1a652536b16894c80e700940e7937100e51ffe303826726721ffc10e4f6b8e2e3eba7a4caa51e674f544ef81c113013c8636394c0937300ac92e44eb84c226e2231c4eb08c5377e2ad8dde972b00cc5ca49598f7a256259ac4a116693be60c0966e9deb167c7cd4eef8e1e58a2312c07b239d169e2aa8624876f169c1db4eeb85ae228275fc4252c553aa62d18faa9d4f00e4acb4e4d84fe3c4a71cc7b322311a0e34180689c53090497540a9815252a2712c55f1ed538669ca806892e725cc0344e15a4263d226fac50b24290bee0bc82fa9bd7144490b4ddf8a1e4f226eec7c32431376e28c95269b73059ca5c4dada6ce07d26d0c0c52a013646287953c9acf158caa34ce18ab6423a1dbc033076d11ae836846a995f05f497b9108974b00d48f14b958b4e4a0c0e14b898a521f3a5c3c961070d2e1602083d108a24a748fc4287850e4cc25c1c5a11df92e06129809726b92dfe1738b7d82963d1a30bcfdf0c2d2dee57189e1037a26725bcca69139e06f44c54b77840a5ae21e2c55f07892dd65ba8b771b72081c6ed4b77840607fc7364b759c3237a41068dac96e72dcc6608de3042238025b9cb73040a081c6764b73999a08247244b7196e62dc4aca4b73ad4636a25b8c1ff040639225b7c5812d01270e24089c296db003400d80a308312dae0c78d9c96d316849944b678a4e2d8e041819896a727240de8a1a96a30a047b94b47831251ea4f4ca0b03ce296a4bfc3e507c525be2c19126843709543038329043525b633f964092a319fc0be838501f659040dc850322c924ee3a887b30f55249e0b9801f02fe23921d3c3a70d7a1b243638927169624f249ace4b071e3a9a3cac65b06d21e52499c36920f1240e240855509c613b42b691b722050ec60428f2483fb01942ed90d482eb155420e92f92c4e1e3c44584e30ad903c63e1961e80d301a449540cf8abe4e42034c0f1128e01a44a240898696518a034c943076207f41d380110756164400e801b002e24140ba85510aaa154c2ab8903126a1cb44a488ff272e551c3e080cf126602244b7834f00d20b140b589271a02338c1668cae82eb0ec448281fd127605d40de88fe92031c0c23741758022007400d801702ea1c04382870300ee252c1bb87bb2c1e1ea20bac901126605d449284a50a2a0e9c008801d0752006c00b896d2cea49bc4a8807709f6252c1b6840f12f3176c8754175874e240449984a50a2a0ea44a8894b08de548c1b784810bb624d420781750a3e2524895893c92a312941d383ab07521eec1be926b24da5a3c208840f0252176c22a923d090224d2480c9012b86252a480c48507aa1454008801d0036005c3a7890111da24941b6967500ed0ec60fe893b07624e744a1893307aa1214ae1894b1202249448cc17d24dd240e2aa8557126a05d44a449018e061d3c237865b0a5a4692237c5150e9e50d21d8c943127623fc244890103fa03c40be890312a2451c0db89190a8215343e093ad076214541d380110756007400d8017126a24f44a589490aa61c0c4768af722aa0db4493814f00ee587488e8321019211ba4a8c1fd02fa03c449d835d12c20dd406a94830a4e24cc98a894a923324640fe49038036005c3dd890292032404293893b083a07f4078856912f225442a081a3275a250c28a896d127a4fbc446944892f307f43e0897892a325444bec37d228d25b63a7874912964b6c4a44901927607f421584a912da25f4480801b002e05f44bf96b701f925fe24181b712c203546ba490386fa5a4c07e968e92030e9c481890109020ebc77a497d8f821eec1d884bf0856159428784b309724eac0d18f93128525b60fe80f1127a148c4b687c10f764eb42a0895092db24f40fe80f112da148c4bcc1fd01e205f496d948306ea24624b6c93d275a148c2a0926b12a340a44a8496992da53a20fec1fd126225a44a24975890227a24b8c33f0ab6143c3a4890b8d8e242a4b4c969273a503a4b6c31b245525aea078930905720ac7814969928606fc48241fd83fa25124b3c17920b12596379816a92af034c9ec495182fa) (ReplayFast.packedGroup 6 0x1f4600481c9015a207a3e3c009039202b43e387d1103f092c50347d18f8e0b2400481c917ee15d40ea8c23039e1fcc40c87f90fc631a47d18bf507223cdc1268f908f8f0b2400481c917ee15d40e787fb11121f6c0f181d51846281c11c834b0fa21f1a3f0c5ad1d1d1f4625b8c931922168430181df0c52320421584310b5a3a3c64347c78a8a13fc3d384b70d3e32346498c910b36170446186030c5217845868b13160e4f7c58c46ab84c20a822bac1c9180d15ce3ba83008393078c00485730aea07240ea8c23140e08d43558a1d143e1a7c3e1839114211aae25b8c6318ca318430185c10b2e1784453889f03be18a488c8c5a839300240ea8c23140e08d46278009140e07640e48721096e12ec37a8a1914421b1c62941c983c615cc0ea8c230012281c11a853b0aea151425b875d0f121af41758c51189a30ec0e48a19143a247c350878b08fa286c35585ff8aa648fa2bdcc03191e130c63d457583aa308c11882b28ae7002450e80ad0ae613c42ba88490af631e434d8c808af702b427888490866321434d8c908aeb02b429d85730a8613c422d8009142915ce0ea8c23046a16bc7bd42b3940e00260ea8c23001208142b98575046a0aca2bac00903fe301a2b9c00903fe301c0048207040a078c0ea8c23015a150c25c84bd0a762ff46288c4f17863134014825b00724dcc278845b1892167c21981df149622dc11087e3003e3e8c0298be8860b102c2ff42b3a5da2f0a142c613046a16d47bc40098012304a0efc603086618a2004c1e303aa308c16484b717fa00a400481df2bf217341428c0704162f0c9848c4f11420acc3fc8bf318fa1f8c0498105086602ca159c4b726120b242d088a10c061fe43fd87e30fb618a4219936d17dd0a1625d84b90509077e0048c07041a3132004c0090566075461181df060a2ff462282311e9a314c59c8c4885670bc4622400983aa308c0ef8bfd03c6002415985b92be215d45e142b386760c142a284bb097214ec3c485730b2657c42ba8bcd17962f3c159876104463ddc52b8261177515d625c84bd00724cea2b9c53b0a8a0cec3c480ad0a8612dc2dd81d908b628d451e8a312902130c3b08c7a827b1d846454009860a08442b98029015a0bac61d8c4d039204f4afc84f117d2002462445738ae6314a004c093009a3e8c1d280088ae714ec2a2833b0f1202b42a184b7189a13c422d8c49189e15d43b08433175513c62a184b70a7646f47ad840108b10c1625d84b90c2616d42c941df8b9a077c1088c4c83bf077c5e142b3896e3d3451a84c31791077e0ea8c23007212e425e8057003e028c5f4810503aa308c2bf803903be12e425e8057003e088411a85cd03c63144130898914a61a8425294031d4d0a1630990ca83c707546118b51050a0cec159830503c602b4278824b0fa113c683983010f8e174c602820d18350c160f18bf705922fa47d187e10fea13c460342b383c62fdc0ea8c230c320acc0ff82c9039e1fe43f18fa317d10ace0568be71f461f843ea82b318160bf6103908e85670cec2a2853b20e615ec1258789181a4164607428583c6075461182c9050a301c5f48c450126041411c89b9189d0a160ea8c23050a4b9c609428583c6075461181e5188a15cc15982fd22aa31520f1c1d51846186459e82c909762ff46268bed188e0a14622823103c60bc492f92e71876314c5f48c13027a0c14103908f103e57ca142cbed188e0754611833b07160a1430c8b3d189a12ec25c81d90b26174c609820704ae28749bf8a0897db07546118619167a31345fe84bb097212f428084f504fe2fb40ec81d70b26174c6098207141209645f480a3003e014c5e1819d22012fb613f8f8e967b12ec25c85c70b5e164a46acc0126da2fb240dc1f900263c4a3ecc10526351f460ea8c230ae60bda2bdc4bb0972482a2b9c4bb097a13fc2808f8f058e09ec13f832085672dc45034285872e28b20eac57b050a15cc10b81d5056602b460387d9097612e40ec82490c1a1a348398593143a31342e987d085670b8c60341d580560a1404a82c903aa0b9c7cb8c5283ab07540e5857b0ae6085c056824314721a343498c9083ab00ac1428095059216840ea87f11eae2bfc159935c8fb328e43498c548af70a142b98217015a150c29d857b05c61f6422c824711aa206c62a868f1679235646a8c4c97ef00ac0148bf691ab206c6278c070c0a083499247d9850a15ec1718573012a0b248398bfd005223543ec8c8291ab41cc62688d5041a301a46ac11f180e537c3f988190542093c159c2510566304a2bdc57b17f921262178faa8af702b429d82170af609242a184591462206e6278431189515ee2bd8c4a8fb330247c294de8af715cc04a8029023e02bc3f1881b015a15ec51c868b18a915ee839860d042e12ec25c824303b2164c2e98c4d0af61f461038c128af72874150868b049e3082142c285187515d662984c3189115ce5fe8029012a1f44628432f8b4a0752159c4bb097a0b1c1878c46850b0a141948bfd012a0b2450782b3052e0a54ace884906890ace04a821911aa204414d9348850b2ff42bd802b012a071c164813d050a449c40688110fea20840e781d5041a07fc2b9857505661f64181804b18264d9462642858af60a140158095059245f40ff8c12850b45941978c470af600ac04a82c918a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d1e9438189036e2d1cb568f76988f1c3c0e487a8984312843268456983719342b19548981f39241058dc8981b05f4ada914687330d2c1cc4c0b9416283c506960714413026251817d12c24a1c7f495a8980b191448d80c5094636841248f5b1f523eba601c7bb0d461a9c3368d8c98030b047cc86b71f29200eaea88028267152c2a080c3092e03ac22a803b02652fde075813697e71b1c2d346d78dae2e2a5f6c7b327252fa61b3924897cf25848a34bcfab220c7a42ec59f10ba2ce25e6ca6d067a2a5a5e5c4ff21412f1e0e089868c8f191c22d4bbb9c9e36cc1698e3a97571584a494b8b8a4a1c3c3db912e96930a541c94b3d85d6511259cc59f005a0eca58cc0a301f92c3e2cd820f1df92c3654f8ac3037e2762502c56308b1280e29083ce9403157c84c497d8a4214224bbc7870ac6032a48fca031402142c2888a0491f709e409848b7a56605ba450c5490a7e4c2a3acc7570eb240cc94c482d918a51bc4a647eb83ba28a23e3c7570eb240b494c47638016466237bc645018a11621d1c2c11d210e760069184853f05f4a86912c8393247c1d181c9053e29744e98a93152a24ac3ab839d152e231c9d7439d873a53ec539439d8a2a1b243dd85570e8a1c1488294cb11be234423e833b201e1d8c310839d0f461a8a14fc1c90a9a25f40e483a3053e277c48f960f13a2581c4f186f706fa23ea37bd60f074627440e4829f13be247cb0389e30f721f1a14fc1c90a9a0e8c4be89ce83930e8c0e4854d13aa1bdc0e48a5f123e0a7c55486c915120d041d189d50ea20d543ab853f105a51bc3f588a0905b1d440e4891f06aa0e8c4ea8a5f15120d0414f882d14be2aa4364852311431be4774482d83920e8c4ea8a5f15121d4448f882d055229d42a2897703021c6c7f9831f070201867f28060905b297c544834106aa3a4214fc1c907462754498882d11421c3c3ab8751058255b445b829e914320b40e48a5f123e2a241a083a313aa1d441aa8b0d0f463fcc4504b0d905a07241d189d514be247c544834112621d441aa829f1143228453a482d83920e8c4ea854d0def1e6c8a343a3905a247c0e483a315120d043a883550eae15348d0963914e90e8e1d186f6960306f44c7482d8dee072452f87b906fa3ab452e882d14820dacb078a5a905b072452f818d0a9a49cc5bc46f7905a29a4416891f0eae2b9454986c90dee583c1608b4914fd1bde3ab87510dee16aca13882d1526583c1608a7f0552286c6de8e85041a38ea4b1c155154520b648f81c90a9a20b45548a8914be581c8d08a74905b583c4168a6d14b61c140c6891f12c61d141be8b010d7a53cc46f482d923e20b4b07837d288e2a54b038a80905b583c48f8a970682258c2ab87570ea215343a2853f15060df458686bd036613ec7e0814f201a20b44738764961b0634580c54d0a7e06cc94384fb2565258e0c6891f0eae1d440b786f92c1e0b045808b0d25c2258c7454b0d8d922be47458b0394fa0aa45484b018eae0b043a886f9123e1d1452e8a6d14ce296c38286c711be3b34745879b06463aaa57cc1550d9a367248fc75103922aac48f875115f207241cf8aaa95f31d440e4837d155526e61548e7e923f1eec57648ef8b5a16ac81c48b78a9a14fc2908feb0e82171c47747c78f460e7a25cc00f011507263a881c914de072425c8a41123e15341c2914689731d441c483550392073cb0788b70972093448f87590a9a05f43e3879b1dce06c4ae58e3504aa397248fc1c9139e072446ac1bf14d122de1b0836517151f4602885c304b259220e4c1c906861d441c483550fa21e6c75147d18fa207243a8838906aa0d0c74a48a185523a42424d07f0331207e0aa89de8fef28ac1b08a248fd7148c7e047e19ede40e23e8c35d0f8f1d441c4835527f917967858e128aeb010cad74573a8de066a25cc7a30f323b4a1e4cde504de396a0e4c75103aa0e241aa87571532583c16081c915090ace41d884e853f15140c0852921ce55ccb4d924d2ce1097e0e089a083c7082472c41df831203a40dc41d5867a2a620e7c33f14b907261548e7c82b7057451340098566078c62881e300120b240e48bf70aea073c3f9881903aa308c08d82a1049a056c2a2825b1826466c7b8415b83aa308c2b982c9001207245fb8575039e1fcc40c87fb1112151c25b850102b61c8408d82a1049a06c4051822f0b021804627932528be10ac2188c4907920f942f284b718961f84626415b8f8e12e40ad839506a21f220adc573059200240e48bf70aea073c3fd88890fb61fdc3f581e3096e097c6388c0118e6077c2d086030c4e4c94215843118da1f8463792930b8217841f291ed22ee31d45e386c7031e056a12fc4b90566078c164800903922fdc2ba81cf0fe620640ea8c2306960e3c27f85450f5e140414f825f161e2be4581827906da0c84580425f84be314214fc29f04ba097c5f941df98e231cc63585a103bd15ce0ea8c23001212e411c8a06897307240f181d5184612ec25c84fd09fe1f44309857310920bdc7d385d9103d21263e882c9001207245fb8575039e1fcc40c87f90fc60754611884918b223547b4824d1e6d21263e881e303aa308c424824d04ba097c79b8bf290930b2400481c917ee15d40e787f310324ff47c8481f8b2616c418045738fa21f1c0e485730b520c0425d84b7269d) (ReplayFast.packedGroup 6 0xdd474789992b762b8453e870b0e9e2b6c56c848f0aaa1f0c4b0835d289a23b45668513156637746004c09952211bc5608add15b6302456f92db166642ec56c8ae126de49c44cc85550a2a50ba604cadb15ba0224548893d08de2b042ae8749245229f43828ad90a2a497c570936f11da123c2458c09133148a62378ac10aba2b740448a91127a0dd446e8ad91566122c9808a35111a403c1cb90910696299a6eec4991bb9485638b831c917300dc45c808aa4274b0c122513da71e3032889c49d287d419603f9378a097002cb2f4fff869658627b4c70f260e3ffa4dac70b2dd912aea1284aa81132a4404489b515be4b6c5708f69222658dc53349b593ba02244da906515b526d604483752cf22b6a312c7b92429022656c808915b627749098ade81132b648258a9115ba022453383410d92449456d87bb15c10226548874915ba277449e904b15b211bc560855d123e022453e870515b61eec9b78ae1037a23b451a899908fa122c2408ab3159a03ac31293bd29d5022656e89dd01121eec5708703136a11bc56095752cea2b34527836f289902263ae80891469412e56c8a9115ba44f453383410d92581c930912514fa1c048258ae0a42f2584606508f892a48bc658908e8f2f1e5c235c65b01aa11aa825c18920951f1e3e393ca88df10ac2378ad8a2272774a558a7c88df2b04548846f15b50ace1af833d05520acc1c94e8f9232293c53e893d20062474b2d8a67206e286491995a2981344545594c0395664c54566472d837e2772237c72d13ba11bc5518653210628d2396d21708df24f4601846f24be2b82237c72d06ea300c49e8e8f15be303456e88dd1566144c2ab870324522664248856d08de223c5278865243e2b348628a1892131f0c484472d98063a3c56f87490aae24f453e92d715ba1454382960714ce497c0be8ae126de23b46048999091212445668ab323ea149c88995fd033600dc0ae872c981324f488a8c092bce4a0a96bcc030f86300489ed3b11469300653e8a67180244b2601cc03031244f4570871b0f76412a89ecc031d1e2b7c4ee8557227a2b7438189b524530dd449e96752aea48a45279283959a4634559513d98060dd4b3c4c0393ba3a3c56f8a7d20ca2b74b038a67227a26d43dd8c03146944f653e8e8f15be419456e893d15c24dbc8df81bd11e6266444d883514325aec8e48a4f25062aca832c93d0f8641941be913ca0cb1f0c53e8ae126de46fc4798835073e2584b5d8a189d1f1f0490989dd1d1e419451a42b385660cd2955c38302fa4aac0db80eb00d14ace9c7965aa5570e0c88491a100fe15348a187cf1fc1498e70c9262a53b4a1c8e581b6a4ab031c0eb9254a10719140be84a3123603148415293801a08ba841d083252604ec09b930925332d4435050e9835204cc00f50658f820d3c832961f21d14a4e7ad8246a4eb128c322891b26121a9a925d2d3027546be04285f8a28351bc18f4e8fa006247401b85292d7e158c4b991af2b5605cc0d491411f5e1b8c74750e98c82158c93a834f0eaa1d4c874924b2719242629496bf12114a0e1bc9228a4fb03ac90e50a1a142091a8d7c641235d300e2518645123603141a5824918064282936c1c9262149ae25190e4a4c7128c884807f2b4d497e3dd95b8a4bb45545b8525b818e50ca924c47b00d1490e2c9864b2945062e063818a8f1f4dd43c752318c72088c124522d8e1e1eba86dc0bd21b548a659a9108a437111c125521981f60a4290bc1bf154548561be8c46a42742ec4da4f6986ea3da2907c7b7227b44f46234f778cea0e143d5485f85063dda1dbc85f076d482e0e78a5ea40b19bca965203807e56ba0eac34303a9073e0e78a6e92c7258c4ea51fb9ff21e0a8fcc48b13ad475e0758feb093a475c8f7c139006a04da6f7d2e91bdd47b62188d32a3c719cc23bc0eb093a11dc82e854b2af9475e075801f254a4f5c94551cf8e0a48f28d2c6af0e3d3f6604e8fd89d9b3b3474651078b06441a8ccd155140d42ee82d90baa31f40dc6c94ecd9b9a0b4c76650bb8eba42ea719ce3304c235527f5c3ab1fd546162e691eea2fb440414651559b9a45549b08e5103fe38228b2cdcd22ab47ec67a512f87520eac2398068a25b0aa47464f9b8ab23e6a88cd1011e252cfe35185c70d4d2cde2b087530dba1e12598ce09049e38b2597cb2f167e2cdc2458b309fd70ea47f58068a20319dc034937ea19715a4a4c50a1826a2d44351508f8a924c3487b4de184b237827e0cfc102dd416e3e0939aa0b312dcb2e500d8e2e007c15e86ba9fd7127423a4fc1a1ee424a7d7c5292d7e3fe4aa98f949f570654ad593a69f2f005400581729f23472c20c4f8faaea01a48844f85807a00fc1684f7b8ffa4ce27bccd85031e33226bfc0eb28852e9601a8ba51afd3da63df839e844f089cad68f37814e06c2785c12903613be620f930c89bb158426e4ee99b0a38ac16a8e209d4f576c6e64e8f8842465a73ed24d0bf5372600692de9917446c6454d939d9a324e6cf82dd1b99323e7558d9305ba3712646c52920b5322e5bf854e990b04940858d1099070e74ac29262990316bc2fb4c7d8f724f446234c7986ee3be263ac71b03120c84639d677050e06da638c167032d31be7f28fda98db15342a0927c98d751ccad8873a96a72d4c4c24c658ac654fa62cc5152209)) (q (ReplayFast.packedGroup 6 0x564e1038cc298cf319c62d84c317fd55f674d821119c9256e090895a9c6738cc12a82531ae155ce4ce829714a555be2e085c51c1955b622f865ca4930ea4924556b8b4247fc5b4556187ca0f32aabc125021635b2aa9c99d14a60a645534f419e824d62a9bc0532a6d4cfe205933eaa9328c42408a32aa8f28542408a16aa833d5c893553f88023d7a99fc691221d2e862168aae93871fec444933e937f26fc4e0c48f1741178e4e189c0800b093c2e185e311120012355c10b0d5554f6016843316723d4405c40b1823210bc0585537825a022a887c5c7221d26fe4df89c0aa5b02e47a993589ec33d8405754178636505aa94c3e509512e7e83c8998962b2c545cf54f1a9e22772a93c6eb1f05546e01a9456aa2f545c9ed8a9b06ce29caa8bca89155a0db453a551581aa2a821b2d51506ca29141af8a42aa2b2a24523836b14e9537ea6f9507aa0e0d841b48a9aaa0f29141b18a58aa03575c772436586c20d9453954f393be52ac534461b8c36572aa78c9e313ce44ac4f254eb875e2a2aa74cacb075e2af22f2c24f04a609542f240d18c263ea4068822ea9c73f7c2a754df948e2a241b78aaca9a72aa43638aa2a8331b1ca0c4f8d8aba556a5c8cfa91f19242e381874712152e3e5c78b910d8e2e4a6d7c2051b5d53261b891bea983051c969426384c6386aa5cc0c529c552d620f9644a9530dd45a354a7806e04c2a52d19301c6023259bc36f27310e8e59b83a29e633cc4a69518b8932462ca1e53e58cb6120c06a93e4a5770dfc0be908528364a725dbc6d10d9a2eda932c37924ca03ec95d513d86ea44f29d6c523275a56caa51c1ff1bad179677385e51ae552660e494c8a9270a547284feb8d363a62341c06901d63fac341548d82ba0adc8a8548381a64562a40c6452a6d518e303804f0b8a099c0f6c1ed2a2a197a96ec0cd0abe4b72a2fc5dd00d60852477c8ef0bed3c0e78188cea8ab079c18352a3894619043505275818a53b2897c287064142863229275018a428287ed0fd220905d6240817492d3156c4b450e5a25e4a8a0ead22321c9073e0ea81ce98eb0e0c63a46478ac6191a610c0c5184151462ad94e8a257143c895534584124d12911c3a924453f6611b8fd8961f00945874b3988662ce20efc37f03bd3bd61759450804f009c77a4eef8f723bbaa29c59b2b352a8e0448aa2878b148c1e2544380825a2275fc4991d7d50fe33686670ce601a42c951c3a386199c336959f00d23fe2a1cc36b2c193cbe2bf8f2e8c7b107c31e4df58aa637d23b4c55b0ed150d638896c8a1931edc86451a982aa46a241fc35f107d50ce38e918aa7ab3eb420b4fe79fce0bcc81d518b8a061c5c8c54ca7820a329a956c17d136519ee1c2867aa3b3092c1218633045d1eae1c28675255a4f543d547958cb65b943ca44e989d2476294ec18106fe4a72a18c641093e4fbcb225427a2a22122a12c71d2a51503e94d92bd048d4fbe2118fe70772127c0af95e8a78310749e0484982fa408c42452238b0a164491153df870a19d407487aa96771ecc59d53d582d205848e553d182fa4772665c3a9075649225d5c38519951d663a885611756541c81e467b8eb219ea9e5d39d27b113a627487908fcf0d943f3502d8f6e1c3c37486ed0db240b493647e78fce40529e4c1c92ac137167558dc505a639fa9cfc5290dda059cb698b4f032e44749cf46e98a421ba42f78738a7871484374956a8def128c37b53c188fe45e27fdc6ed0a42555c8d384da9f7312dc7dc8ffa878b05941e253ab84f61a1a9d3c86f294d4cae0be871306fe4cac19052e98cb64ba29d0d04520654e7e958873ea73b057c0b291caa70b4e148eb53998cb65b9498b53978cb6240cb285395a71e23929c5c15f02994dfe23a8068a1a3148437290d09fdb1c4c7f65379a07617e2145c50d08fe0a2a8ecc56923b14dd6aef91d6a6e33194b29922ea66b15042a69334a61b126475f930d295d4dbe3288476a66741349995223a2020eac9118068a63305f48fa8c092632007a9b6c53b0a86116a9b3c65b2c014d3e2fa85251681491e613946d1bc52f3e0be8529278a2f3c0d49246a6931c4cb12534380c20c7a8edc56323b54cee0d48ff4a66f05f4998c37f063a0c8415b932b83de59ea992c17f00f2067a98cc8292c654c3ea44801e80c30184284502781f655025e7c17d0a521c4c95990252c46445425e8147179d3fd61bf90269f3f1cf47cf87408fcf3fd45a440db8fce036a888d11109913c0e418883b1e0531ce0c0838318e64bf2852c67321494c2e3259336a60f12fc3ae86d128714bf638d838327154be61c292ed250e01a47c852ed870a25b407d8507036d1eb638d838308df1eb423787aea08735648218e1a87930f246ac52eb870a0a4a3d5c7ad0f56141caf64f379e262d4479b52e981aa09d2973c43f0892153a96fc245240609228f9c01502f647ca96bc24529160922961cb650db54a0e1278f42a41f1edc1c19453241e19cc03446858b121a12914c1e71bd940ce33f8069206542de82391c096b30d7c5ac4f03860e3a3e127833096b30d945ac48298a8e06c2170c2a91e060b8441484e509c65aca6c4cd89206e38fa342c58d0d09377632690b6976303ac5d84c09a3ea03dc00f4c01893a03ac950493d81c6018a237c7510f9d02262378ac118120224548893d181a) (q (ReplayFast.packedGroup 6 0x5b427f7c7b71fdd431e54489d5218e245c387833b0a2e2aac2ab8aa70f6e407c9718a751546284454e817900da06f44c891e31542121498283d5111a223c80788650fde4a5c89a83f0a5c71bb42908738a18f245c55387b716ae4ddc5238a7525c62842527c6ed12e3148482b4917836a2aa21d3c34b146d06d64b88a4f122e0e9c0da833b14a22b9c50d8a93052a0d841c98851201e51448468ad8949f0e9c48b897115ce29fc549870512d24ab456c4971acd206d41d3891718ea0cec52889df14fe286c1b281790e0a2d240f390c692a32d441234917acd20e9c55248dfa392177403588d7100e08522adc4a30ab50e9e0da833b074e237c54c8a5706c206fc0e089e5134231cc88a8a851576245c51048df874e59a455543a792a214540da9669037e07044b883572cf20e9c19d8c7306ca290c956965111d6215c5a48a0c874f05f43828969074e26cc4cc43a786761c144b492ad149e1c144b4874911be0e9c1af851515b6420caf38ac1159a512444b885716922862b3cd669036a14544a881bf12e22734b3c8c7513a159e61b081bf1e661d242ab851506761c1446f89690d7a27744f091e313b6425444b88571692272284ad449260a276481d89d692e30cec52289d3255a31cc5488a7306ca1b1c87e8295141d2546b348a8912a242544b855b789222a7284ac70506764ab418d8aa292a359a40da895112e331d453a495193aa06f44c88a890e92291c28a833b0e0a0dac18d88df15461af450881e7224620dc4188893119e472454e8aa72076478c5869449154106d6adb8ae70e4259a44a895b7152606d407483851e664be40be914702c62d9c2a68a1b156a26cc84a85dd15b21c044b855b792a21c84b3495b7038206d407489a0ab6f25441c287212cd20cec0e081b501d23ccc0be9147131e15344d9909513321c0418d49518e4259a41c2967902fa254403481b5228e1534adb9094acf31c84b3481b501d256520dac385036a06dc2a6850721292c7e2518b1e922f245c5a4567186c22d22b37c14f02ce4ed404456698696570c51c565f837a28dab2ec0eb176214140db565589663e4a929c57f24a5594e3668aa290d30ebc2ac886896c706040b18b62aca329cca288a7c8a1b14344315649829e36dc4b14ca7994e327ab22c7470e9e2a62671cd0919c60b4c65c486987aa21a2850d0752c813dce3898f728ab70d5c48d8f5b21410c6e363855b24560c6c94b47978e061e5ab20c74f066d58d614d8392829b05740a649f193e240144f7563187a61192a0cd419292d2cde3a78b36992f325cb1a9630992f0484087811b192d58beb17811b0242326a803d0072ab558e64f8836d13dd58be66681151a454e9e27693a6a60f29b457889e302aa4c1ab16c9f51fce27ca7c8d2871f2158ae1c280e92222030420c51238e0a448ab14c16f14d6278457c8adaac4b0b9418e561fa02a0d9c87c541791e2403c7c6511181d204c2834c3bf2315218e2ac886289e715ac38584f32029342e3a38703282e41a215bc2b72685253e4ee894f13a527fe2ad911093fb044c08f8c968233046468549f993fe27f483c89f8a92f156ca4b55fb92662922a96ca5515e6196c5694f4d957201b44f14933957a2ae455d893315652c3e218952c91c7156c363850f11c5242e287890a9387166c4e18b0e9dab0f942fd4235846a3d3267cccf91da9199611a8664819b3c2406655ef8bc627127c4c1611f11579609495e4ab3f0e1c20c557d82920afaa14cf332852275276acedd19f60fac76a5557a1ee1aec7844e2f849e095c7174d3f9a7e555cabe537f87520eac9bf4d3f9a7e343aacdd5ef04fa57eaabecd59020e395a69fcd25022634faaabc11f020a35b2a14c1bd1e9148262fa808aa22f567c61547a5ab36333c69281191cad0f7623987a507ba4822066c635019918c63189116a0873f2c7e68e329fc7174c13d8fe29c6738cc821495baafa3902317d55712b6333a315c039285115c631585710c5d257e137860303d901c65b4804f00e10426084895eabb7013c0f6495babb6395a084c95b021235627d2c75124fd12be1f284ae80df00940378b689e7f01547d24d559aaa3cfab0bc039288954de2a096dea5234a4468781091939510601c933f081612b404595372881583e8ce8786ac1b3dbc37991bca49314842928f5a9f0f14fc7c3519d8a7e46728e9c54123a53ec62208fb09037174c40d4edf8b220eac819924884cf382c71882671dbd58066fc8ce50402370a76bd6011d3533e6b068ed707da33e2b06c3e707d233f2b00d2ef1bf157c66e18e9b041e3392948c103022a32922f0c5c30b3617849489322abdf186c8e0497d896e25f2912c753244a4e0aaf6ca2114ae079c54255eb837e2792af1d2e70195576e0868d58a85706fc55a5293a88a4a4c96b4f2d8c323cb4a15822ea9b3294ca6c8aa6ab53576ca61d4c305320a544c2559bab52566aaefc12b0d4d576e5238a11052e2642aebd4d3155556f62e385cf0e8156d62d78f7cab5b40bca454de1a2d606e26aacde11aaa093c6a84de184a63782ad4c125022e34fa98ecb510c323ea498e5557aaae33ec0898ca4a75718642e993aaa6f700e49bd55a79ec60c7a0f6c5c503d902e601f804708b502d605a8003017156860e491c0ab3f00245ed559b993a566608f8ceaab2b27544c881bd1549) (ReplayFast.packedGroup 6 0x243e259850b20f22b1c7c98ad29217054488a88ff05e2019c06b80112cea4234482c6830f920d8c3a485570676156cafd8513120a1c0c83c88ed09162b02482ca55158e579c59b8ad285df05f406b801101fe4accb1e902b02c60bbc48248ff80ce05441ab852902fa0bc41b187490aae035c008833b03824e7cb1e902b236a053c0b182f305ca0bbc0ee890511fe26644c6850b200a2fa4478847d0bce403c263955b075a10b4310899508ae02fcaf4801f1326014c02b8059090a4d440d8925d132e152ca3f49058a5246d40be9023122e01e46d68b712c9a49741c383c18d360752178c06702a21d24008833b05e22aa41e08991120a2aa428a87030e92155c19d8a752a2e401447688f10922123c8078a9d153e3fc47f394d2920b14542ab908d1546525c9da88e9029e224c7fe856d0a4e56da1e0c01100ce1f240a880d7222a4ab454e855b1546534c2d38a9e85e3054403387490aae24c4b2d89910a5205f406b8011273e58f48da902b1546058c17982e50a16077453a95170e1623b42488489091e2a745508a9f18123c620eec17d25661c4c89f9173063d05460a88011160205440b4c067226905460a88f3300ce56540a8c067078205a406b815106c61d242ab833b037e24144f187030a2a253c9e6900911da23dc35e847d1126077484a89d713b626b40759041254a4f5a0a8c01100ce0f043e481690e92155c06b81510a2e2aa438182f101d259d4a5c9517161a23b4240848b1542436454e42f18e06145c3a485570676291ca6f8901244211f4478900f2ab618844bc86a682a3035c008806707821f243a48557067627ec381851502a258e44f789f111da23c4479847d201e226caad86210d4e176c86f41518782019c4fd85150e06243c06b816900221f242ab833b031259d44f6836f120248844fc847d11e223dc80788932ab618843538b3f05e205444f994490be2462c4fb43c187823ccc1e080672b290f0606b816900ce1d242ab80110676242c1e081bf13a2241480288f111ee403c449955b0c4207744eb84a50bea1a8432889ad22120e1cb47952b2972276c0ba8b0c935b030459641dd8aae077498043c1921605a403387490aae035c00889d50a2e545c53a870b200a23b447988f7106a224c1e08a9d135a03a4a9594b91542120458649ad94ea291cb5d8a109217035c0b480670e92155c00881890e2659d4184890b2a0e06fc4e689dd0a1626b44eb89af111640643c993170ca211dc4ed49af83ba32f24d6c33b0bea149470a913f11c223a435e901910fa131498b83ad1682276a0eec1bf260a122c0ee89da92171d242ab89d50a2e291ca6f8aa312162a744d6888b20321e4c98b865108ee2a824d6c3c11979242e19d85f50a4a385489f88e111d21af480c887d098a4c5c1d68b4115410f06982848b154207760ee8b0c86131c4c25b8a4f1fda148437693c30bea1a6c9a18fb905ca3fec09d42f1a60a122c4fb89f503bb03aca5c416986ae019e033834b01ae004451f834b0aae0cec0b481b503ba28ec956808902fa1d24b3794970336238447485272032224c8028cbd135a124459441dd836a05f41a5874906760dd481491b9210a152c5d28a3b255a02240be966f0d8e525c0cd88e90a4e224c6fa89af197906d61a587c3227a0c24178919882d34ab4044834b067603fc88a906503ba281c0da8b291656177448540678696004451f834b00ce023eb5889ca80cf035c1a580670fd60d2c2ab833b06ea59d47c79085011e02240b483c114762cbc4808a24965f40a42a58375210a3e3caba847d165e58b4a7a408f91c628ea033c7c32d5e4dcc3e1834b067628a480288f1201e3fc435e873b140e17d4033808f19e94dce1a587eaa17b49749af916485e30bc4177873b217a4dcc7e3430986121cec179911cad371a1c35051b9830246e4b128196ad27279c0de89a2ad1f0a243504b2d894a2cb206bc0d715c55a264d98ad8a12f150484b5681a4ce03ec0348c0c81af035c5765679acb6097ab34c9e1037e2a9ab28d1e715114a5e94b8988ac5b0dd40618f8ea0cb0dd48328f8e96c7149c5b1929caa171f14b57529781f6265a89ac0111559035e06b8a94a03f06fc4e84fef8382268a580c1bf13cd035e00880d715de431c4a28b01252e2baa5b2c1c113392c061b1833b20f225569568ada922f05f481193508db72c044e941b592aa596c4d6415180220cec4fd962d13f1035e51c834b154d00460a88011036a245c4a186db13be0e244a0893f0f6e1c3c5ab920f14a23fbc53f8ad902f2144450d901f156a06ec036899b23c6156c56780d71585245e0088ae2836b00440da8ae48023245c0a8913500222d9494bc1c12cb6267289ac1511e6605448f381512bd6054489a81bf139a0d842ab89170e1e0cec4f087b723c6276c80f89c913ae0a5487d9304a3cf06fc4e9513582a2245c5ab90c7837e278248bc151036a245c7ddc1c1133d245e0da8af11476245c2ab9115255a2ae456e85131f76222c446888f10de21ac4328aeb2106478c5638ad3075e542a7ddc5130ada122c5759083158d245e0a881b510c706fc4f14151acd22a9c0a88917002314a438787b71f2a407c179801123ce386436d401180221b6a0a8d66918ea05423f6c4b70a4201820a8d0c7154903662a084fb1f75035e14587ed10c6036406b815302a2)))) (q (q (ReplayFast.packedGroup 6 0x3e7e125824903b23f5a25cc015097127c61bd89f09f1f00449214f8d852e079ca2f4edf964a00440ec81d72202164c3d5822322fa09240f790708b0b161476f4f4982c6065c01c803706013c66a399617032d3c06008816303ae3f1c1808035205e088c1214e158dd60c024f9c9f307be43826fac7b10ea224545cf4dad890248fa4ddc0112a66158c917841f0c8219bc1dd930d21ee1e221d5c9bb0755360e24593009aff103c281913e922b14a436ad1c3219d0eae29386d5093e157c1dc903b07561154a66891525b9332e389953a99173fa49a081b6922f245c0cb4c838022496a30bc6171091311e1aa87cf1d452fde0be90232cea523434194b2979f504c184967b0372151c0484bb1a426092a5d2c01f1f5a24f25cfc70f0a5244543a090011f3d2dde07596e88d7f05f481186bf165f4e3c5e74b2d98d649720fad1150bfa07d45948b7096570de47c84b298072539a0fac17d204644540cb85fd16e607d4500c00b002a1f9a48bc19b0a4e022c0078039122d27ee7e5882928d927e6a398f6f00864b6230bc17d035245440d882c101d6162435b861693ef05f41ba81b7205241947ef92d493eb0dd448c9065168d27ce25b8a0093e31ee462349ef893a27bc2828183270927be075902326e927b62b18bb109fa42624d7c37506b20e5a4bcc91b077230124b9c541209d253e786891692970ae490a4933802216040ec863f271924c67e693770d3d03661bc926f01b249ca495cf7120851e4e00893b88bc3411cac086190c1a0912101c2030bc118c63d9863081630fa405843ab87561e4a36ac9730da9188e3119016924f0044979491780224f8a487c01120a9242e9bf92a490d34dfc953447f88fe21a2482c0ff285123fe3db959a831700440c548e18252546a465c011213518ee008863a910b004483548238022208a17fc01105fd0c06008830085f3004417c42f780220bda1acc01106b10d6e008835a86a700441a9435580220d5242ec01120d908f6008823c909b56ac64147e7924e05aa170c33d05c11f461648d828f57332c90642fb80220bea3c9c3c527dd1b561e294308d8b488c3d546bf83024e52311c973211d185e25e91f28b8700dc7d545918f7a3eba173c2e7191515f638890d28ab70d0c3f34511a236185a279c37125d110962c8900c874f004492a4357a44649aa1a8c43310b90d3612a884c8697081c3e8430b83ca2dda184c0fb00d2472a179d37f23de4422177c37905c50b9628a90ea85c700441cb4067ac32004600880672a210ab620f8497251642640d590e883d30dbcb2041b586ba430c1b241518a16145c4ee40d78cee11da033c067038200441a889870022019c06b81c1036a0544968835120c6445486e81e9145228d45178a330e0a154c242825fa47a177450341e98022035c03381c102a24e1c1a88a3a836b00441a88a3882a300441a8898700220d443ae837281af00441a8969700cf00441a68351145900460338ae70022035c0338af481af05440338a99036a035c52b81e915e24f34479889b04be019cb3a9115150a2aec8e48a2083d3054403389492cf206d206bc15100ce2a641b1838906ae25240da80d700220cec0f489a105de445495690832bce2bc44998ac915aa1c0c3ca41e9838205420dac15100ce57aa0a8c067147a0d2c55580678022019c57480671526019c1d3815106762b94552836320f22b640da92ad1e9106d6033833b02a22b941d38aa506c641e456c93cd11f2215c4798835113623c48078703128224fc1ab80d701fe4ab44ef8f01282a0e4c35f86c5036a09340749675297229fc58691231f1a170c10386231f9d06d6552833b14a22d2450d41538cee49920a8c067152606d40a981510a52019c06b833b06ae250c85481e914fe0db44cd8aa5202a23e442b9635143507ae0be963d261d07a60be85290e260dfc18e962506424cc417382e3057244340f8803520ae2c9412385ef1fad06d60a981510a52019c06b8011128606d41c381dd82fa57020dad02522860bcc17281dc82a705440da80d682a305441d3855a82a3019c54980d7061205441d3872100ce004416487470676277c552893f1282545c53f835714361c2c80a81792c3e23c447980e9201e1fbc41a94b906160c3456182ab055a07a40f5820529623e342ce86230afa232c36a84b30a2213cc0c883d302a6540c4428acf034e432a184c067074e054419d8aa514fe29443f38a1a82a30e9c0338943154a1c4c3a380d703122a4c1b181510d7a1bb41738ad9063a53441bf88e114a240643c993170ca22b3c6bf80eb240a10948174151acea035c389913f154a0d5c5288ab50312277c50d829500da33340a88309158645dcb5a8ad8874f019c1d3455b80ce3d220b4c49d17ed054632292752972128ca52406782d2054403382f18382263a0b4c169222a05441c492ad00ce035c548835712562a2c841965b151a2fcc54b416982a2019c8f3415180ce2a241a58a2b00cf0544956816905e200447f7801100ce23fc178815101ae44543e48af315c22af42ad8bf3159523fe0a8852905e200440b4894b21523fba0b4c16905e3054448288ff02fa0bc41b1833b038226cc5cf899e920b23fc0a882f100ce035c008911512164ab43e483630e92155c19d89050ab6162c0d1854b2226243c56e8a7d15822acc28a848b17d1) (q (ReplayFast.packedGroup 6 0x42c08b8d12971b47248958ba296f341bc6c84b538f862bb2596d071153126e65c8822e9293253481b88c4928f51a46cf492995ca419c5494925a8465542490ca871536440453848df94fe2ba4a798a928db70c040a382f889cf1244980447b88f614141ef8f2888f73c7423d854b1bc10e66670808885c70e640e490c084d74a4c9c641d380722dc20a9c7110a4a557203bc2e311be074c03b826b06ea0624842902900ce4a1c1cf81b70a962d1c3e181532446472c87086db13362b9c5498ae914d22b9456787030d9248d4798855d156a139c56146db86ea0e7c3e18067037a423c4d0407783a601dc46f89df13ca274c1ba86db073e019c3e1909513c51b6e03b89e083a7074c171c07716a5074e03b92e505c6248403b89df1526266c5738ae30f864ec41cf8a6903a6022425b85212d6e2584a3691ba85c7249449080770db62dec9dc87c327620e7c835835d05c62582492c92106fa31f2490c07725ca01dc46f892520822a4c574824d06da258449049259fae145436d969306da59148c190eb11e6177441a892106f225847f381e72d760a5c92389d70a3e53c2490d287072e004415f89b916f1237e1be944704d72dec03bc26b227a01dc13588df072b0044801891d006e40dc0a795bb02fa0cec2948a21141a24845078a2314163034595870b20aa485c8b382a9072a27ec4788d891bee41d474748df80ee09ac9dc8a1c80ef09ac89e807685c70a5cb0a407784d601dc12689612d0101de171826b11be004429480770f865afc85e8917a00631ac48e4077802214a4ab9817d200624744fd88dd00ee0e545964077806e05f44fd9287036e3fa464580f700ee415485848df84d64ee454088dd0a5255cc0f3924691bb249490b42e384d614a49008c7d0f720dec70882e300223c6492e487d9502568c53542e3873609ae43e8a1f10fa09ac1ba82e3143628844c28921141e282c28a85572aa223a446e8893142612442b6487d84d60dd443e826b03022b944cf8947210a40a40db88dd275a2ae4033808909224074536487d84d6060463a8375210a40a4a859287036e4eb4033947b01121be41cb8b47050e0cec93292232396237446f891710fa238c5744917934229bc55d8ad50d9a3cc243ec5530a1e1d24363908f292e4ed4474814f112621f40cb8cbd098a00d4093811d1a29237e6f38a928637143c875426b84d6287c0be8a1b144226145068a0f2c0e155c50592ad05c602241ae896106fa288c48094f70922053c50995fd122d09ae1358a7314fe24a4542898d02fa0c6c5f3896114861504b0e8f91036e506c8328a5b01f60e7c0448e6115ee1eec5c6431b82fa2a142ab8a830a2a2634494831b03ba066c1ae837d029e49c4543942f120253dc53c849101122a041d58a768637155c494852714ee12444808a8724be2a02135c31b15ca267c5788947152e09ac9338379072e0b8c07d81dd067629b456985231cc21224b368ffa84d72a5c52a836b03ce09ac1be8af3200a23cc41a88df255a4b8418348df95e6401447a881509e62b4c47b889306d6022465e848f0222124456382752aaa2ae2135ca9704d6295218dc8df06362b9c4a489a124ce0de407d961d03ba2b5453785230a4e12240448ff715750c6e1bc8d5b0e0a0e5c19d831b011209340be926717ce15049d64d5b95260de4b0e839f152a1eec70e48df9ab62684af68a57052e237c8f98aba9ab748148678d5b06ba0df45c3829703ce491c46f85230a4e02248958abc9ab70b8c6ad9607148209ae1b5826aa19f1c144c490e913160dac17192ad06fa433c0445205931e291414b81e711be2a2c8f9c527248d1f8678c87e0a3b31c0c36394f922d1387e71f83291c3d46e62aa923ea333079c14b88dea317179471a5177a2ee2a528beca8313c652ac579517793c22a04a558aeea2e714648755041a082286a889d44d222629ea89acad7222703ac4bcc90b16ed2336008800d03ae03048ec41778a2a279c4e694f1230643ac4bc88f30bba276441a89d7289a23344ed817716ed4406b038af2a1d326844cd9261131d438628b851d15c9434e52c81e7150d433e89589a2a1872a5c4e98a99153629147dc8a72a0cf0db483384e52481426e28e9522a1334154521836f150d42564f39259139d423e4d1899f131e59fc92b898a9cc33984541927124c13986b038e60a0e32bd45428a6f29562792835c9a3131a262ca5589809cc32bcc9f881a3228d387654b898f153229749388a952b9212240a98a8e9bcf2a5c54c8a9b14ba1b248924d5b933629fc528904f04d70a5c0f38de71ee23f347e58e1d1cc209ac6ad5065950a29cc1a08a5a9fcf3f9c4c05055a0aa0dac1b88a9aa0ab29141b68a58a09f29fc528836b1525410e5738a93068229a2820cae915ce29fc5288fcf13bd3fee0448553203a1b347fd501d95e22bdc54b42418a96150422a824108a53fee91f8705150136be67a8ffb2bb236ba806c703247140260fb937728da15fc38895830e713fee66e95d91b753fb6222921a9fcf26844c68989133e3ee44d14fdf86e256fa7ebc9e3037a267a7e7d6bb06e220e48df4fb9ad760dc441a88f322d13ebe34993ab264e4d1a7d6c2c31299161603480ed0b093eae229901d08a917862c085870bc106767de8f47097206724a8c0c50c8a246c58f94b91ede2542109c0650425) (ReplayFast.packedGroup 6 0x570c06c806705de0d3c0088397170e1e4c2ab82e301c230140b0851702ee1d1c0fa91bf0e1605e47e788f311ee23b444d87ef1126074c17d86ad029e06441f68a1282ef01dc00b95c301b21e4c033801105de155c0708c05150e2bcc5658abd0916473c2ee8a2282c3279c4e989e306de2402070c077002e570c06c806705de0d3c4668011072e2e1c3418793094a0ddc0bb837505e602240708a8314f249c488940e18e8e145c2ab91bf0e163f3c47988ed143e285417d848102c2285c070897885e70bcc8958a8285e7145c7e782f3143d0dd628b8077002e12941bb80d900ce570c177834f119a1e4c5438af31596288c8699123106e224ca24913482ef0b8c03b80172b86036403390bb05de0d3c008879313ce27444e989e313921d1c381817685c7155c03b80172b86036403382ef069e00441cb8b870d061e4c88a92ad05c602241ba95e715e62a0c55c966515a50dde06c8011002e01dc06294ed12361914a5c824908124a621bac50b0aae1b1c1ba87470e0647648b493b311da23c42f384c507ce2e821bacabd0b4e2b2a1b7d1f913b10bce8df88f311361b1c88242e38022368448d94b91eb606bc4d941f5950629dc53c851524e2507a0e9cab91b062b1a06cc01701b21f0cb5b801701b21f0c0e982f3073e0dd40fa89c9141a31ac51141f5802e03643e193b9073e0dd40fa41d380ee005c06c87c321764ee448b890909360e5206cc36f03a601dc00b90bb12862b9c57282e315d2410c47180d901110dbe0e980772cea01dc00b90bb03a60b8c91189192c360364596833b02de022449088e3260d0b8e00b87bb05c5074e0e98077002e42ec5738a6915ca29441bb94fb15d20dec920836f15250dee57280770a3a14644ef911515690dde0e98a6914fe01dc00b90bb15ce570c4948ae885cb381c72781ff040a081c6e58cf32b623b020e9d4a900ee005c85d82f303a62cb41a789212c8a0ddc4fb92872d1a0afc6fd8e431cfe081c17292e086ef2cb4490834f170e27dc861837722fa29b21bbd0950a2a49047dc8a5a83eb126c728823d046208fc7b78d3b1c5a3b2449889f083a701dc4fa82f300ee074c179834f00ee005c85d91150112420c0fa434fa132415453942f3ab86005a0fac1f514de29845368bf314c507d60fa82f3203a2ae42458ac685e7142c92086cd1576169c56441f5957a2b2c5db85a683a705f434191dc802f2b8c0fa81d3002e58dc57541d3802e0d3cb0c82f3002e0d3c1cb896103a6278454a8a81200a23cc41a96bb14390bce0fa8515002e0d3c03b939b222a418c1cb87b501120d74938855312c22bbc17994e115a2463455b42f3952a2b14a108ab683eb29ac00b834f2c32074c3c69177002e0d3c03b939b072e1efc3da835d06ea586c0be86832046074c5758a95150223948c18b790111074e00b939b0f6a2bba00bc0170742004403b83752cea2d1a00bc1d315ce074c00b83a1002201dc5748a7f152629a44a194ab200a24a44ef88f1181a403c1cc41d395da0e840088a6b1502074c54a81f5295627820fac01715dd074e1d0801700ee004448c8a952132074c801891d11ba40dc919887d0729074e490892515d5005e1d0801100ee005c1bb919f250e59d4aba93ce802f0e8400881c9002e1ee43879268802f0e8400881c900ee005c1bd926f25da03a428392f90b0a0bcc3d7962b0cfa02049af81d3094d006e0088a6a802f07d41d08011039201dc1be968d03a6005c4bd92cb14362cd45a9803916e5005e1be80772d1a0e8400881c913ee2cd45a98b73003600e404680172211006e943807b01022ca400d910896a756d464085c90f5d2cd603b8b71290a3f54965800d018251dc12341d386fa01dcb2e806916a64b2c59a85fd03a6286a5a9c37d00ee597403483a100224b2c59a85fd13ee074e0e98b7293ef302c50f49f19d6a4a0c704449ba4ba48cc8b241f5874200440e4807703ea1ee44f891c10a523bbc9d493af264a56f48d78197033e14140bd8f9d1efe245ca678f2d08223da424d824700d2502a0fac3a10022072403b81f506ee4e2463c95810ba627da4e2c5d3050e3f6c09841f580ee24641be8077074200440e4949502fa3fa494381b701d601a407181f5143e302c50d49bf8abe5a123e2c51725fd0e86576839706fa0dd41d087c5137e2d4c63e89e115020e5c4e2896098fb0e5c1be8aee98d7282ca558a0e96a701dc1cb837906fa1a0c48e8b532cae4b149de49bf95da01dc1cb837d06ea0e843e280c516a626fc1bc904096a701dc1cb837906fa1a0c80196572cb656949de49bf80ee0e841cb837d0f8a0de4341896106ea26fc5a98c0da006057cb2b49bf872e0df41d087c512c20dd404489bf16a72bbc4f08a81138b3f3c50e49bf80ee0e5c1be83790d060e84801965b029e26fa00ec00f003a051cad349bf8f722bbcb228b53152a574453542b7897a061415b45e18bc226fc4e24be79f32417c16042cb99be0b2c65a4ba38a8a493487b4947928e3a8a5bdd0f725711f8629187e09383154c8d4407780ee0d3c8ca8077069e586c4e0807720b60d3c5d18aeb2c3201dc82d8b7b00ee416c5298703152a48844798805143a01dc82d8a8114a655cc0f38f8d23e62ada5d3c49329692e8e03b92db20b62bba4e0c07720b626722f0c9c1174e12345d6458f8b1e17825c8d4bb194e))) (q (ReplayFast.packedGroup 6 0x4a321d4c069244d0e861ef80e728010e6603c8399032d0e7e4f48a4087373ef4a3786b90f110e6603480131401077603481dc872b2a0c54b900515e50df643b8f2086e70da48c04069928a0ea403483732a063864341437b8a264b221bcd58b01110dce4b58353802e0222124c249011108ee11d912084eb10847b3845284bf0aa419e86cd1b223c0c87e415b8a2a4e8a06cc70320f5032624591328113036451680c9011228a41af8a2a8113036451680c9011259d43fb40c98192036604480770fd5032651b8a2d0192036451d835302b628e44f7808882b711f45198485145e056c51c42278f7a19049dd415b8bea14945158089124606fc4e5965b010a234c0ea86bf02fa27ec5138a072a2640dc514833d055232fc6df40d99456032423e8a2d0112248c1a9815b14521c1451c80d9037e25a44e58a3503aa0dec65791e3070d036651c8a3d044e03620adca2d2d2a056c4e5422781124374a8f954882b728e40ad8a3d25a203620adc0892cea289419f815b1692281a0adc84f203245a46398a3e819328b40df825f147a28b40648a3f02b6289c4e580892dae05f45158353044e0cf413a8a3b0a2a0dcc51483831d290dce19e8a2506060aa41b9839314721ecc8c54373909e215441d88930ada14c4297833486b7580c5a4427581125b5c512817d0a522d6c3d88a29140e27ec885425f819228fc0ad8a2713960224491875d06b65b5c0be8a2514562bdc51a8caf070628a4b038a3b0e1e1fb450381e70fa1056e4e580110112248cb2d8c73222a28ec5148a2f0e0a056c51e9063146a28e43d9951f28f252b4518415b8aae097a064ca2d0112248c3c680c9037e272c1b9965b274a28ea064ca2d019228940ad870b145259d4044415b945a02240df89cb02b6144c88a8a2e82b71e3404780d881930324514808902b61c0c51d86bf2d2d056e044815b011e06fc28a89cb0d7e28ea0adc78d01b30dcc04440c9944e1e3404483730ab6281a047c557285902260ad8a3f130e28dc0478a2f09220364514870b0a260324512837106f2032451280d91452056c51f83710e16261c51b808f145e12442898275147228dc0448a3b1246155cb548a3c86f328d42a98275a51e28aa0adca37011228ec0ad8bc70c4a28b20adca3700222f1c0448a3b073628b206cc987146e01dcb6d408f811228ec292808f07ae036451b8987124606f44e5817d123a400c2848037097a4c6206cc0c9144a022451d8a37011e261c49185070e1a1c4c3888a29037a272c8fa891d2056571c01b8a2b25e20364517807d140e007cad1815a81b30324512808914761c3c51f8701130e28dc0e08a2d1456488447b88930e221c34491851309224c0465e92cd147a28d451887bf1c4a1b948ed40c9811e03ec51b8987072a28b493380d8811328dc4c3892306fa022451f81bd0382272cadc8a2c811328dc0448a2900ee2f1c516408986fa03245128a2b200a0db447b8893146e261c0e0808906f228b2064ca370a2a28ac80288f511ee20544498a3906e228dc0478987037a272c0be91f504ea4bfc2b68cbd259a28f42a88a35146219041e280c92a7109d651b8987011e123c2488111146228bca99865104ea281a044ca37130e06f44e5817d011e248c9439147036e1504604941b011232f42488123145e020c681437d946e14544c3837d1462123c966888b20320e54516807714520e64b778a3e87330e5451687bb14710df651b8bc706f90e5eaa187c886fb023c516807714520df45179533072e28f451c87bb27da1a2c51f8a25174e0dc48958088872f0e5c516437d946e28b44c3849106fa28f41cbc7c114710df6516807714521c1428a855725fe223c44d91ab144e004451c87bb147e0e5c3a3944a81e3464cb71408f930e0df45198a3709120e5451c8a37145a01dc5148a25124628ac1cc8a3f200a23dc44980f1197a1d7451a808f0ac22cac0be941a81e301dc5148a2b06da1c2c51e83590aae4a3c28a80f114750e66b368a2c86fb28cc4c3824d2cbe272c51b839914762f1c1be4399930e0e5451695bb227a28ac51f8a29200a23d440a84f3140d0e565e38a3686fb261c5198a2502fa28b45158a370a2a122403b8a290e0a0dac1ca8a3f25b60df451e8c8b2c0e4bfc513888d1366179c04494d5032d0e56244874f2cc6461a1c0c29f035a44221bdca3309121214aa4898722f628ba044c08914590dde1fd84070a110dd63a881f5096e148c488871b03020dd43ac8381293e19fc0af8321179e56421bac71b030212dc291836f80c24bf21a7c56129210bee5538a6b067a2a52179c71d0b124502177c71d0b1206042919063096e0bbc26c946f1fca0c7a177c523030212dc7f2871d063e3ef47fe42e385c604140898d3485c7359408f8d0c83eb15840c0941a83a71b94646408f802e0dcc047407783a62ccc03b41d3802e26ba0bbd62915d505863a3817481c33bd426d40d9837a272a03bc0171471019e7129378802f019c03b801721762b9c0708fff01b1038603380d900ee005c85d95c305de41040338077002e570c06c82ef209e29fc5748793237e23cc44d8ae5222a4ab45c68a1a80cf03640088077002e42ecae182ef00ce1e4c1cb8b87069e03845788af5153214548c188f311ee20d44498161157630149648ac882c32a1488a89e52d762882070c077002e) (q (ReplayFast.packedGroup 6 0x1152577c70d0e22248443b878892ab14a43ac905723610bee1a982fa869f0dfc60642fb954e2bbc6ad899d15c60d3c17d8d83152a2bbc1a782fb15c62bac9e688f1201e06fc4f08db115da51444aa4db195de356c571899d069e0bec54a8aeb0f9a06fc4f093cd11e6226c47885e70a2a418c56d85531b621af488284c91502053c5fb4db1802225ccb66935b1e920a7a6c1c1bf13e227821a7c36315290bee57181bf13c2356c53582fb15d62bbc4ce834f2cea2a54a6c8358869f356c5758a6b15de26745408d8311e6226c6c88db085f7356c5718a6b15de26740df89e10a52238c0be86bf143a2a0417d8a5313f60e1c7ef4089869e0222135c26b01113c26ab280888483090404448cd919a02222c7c58f011132be65780889907320c0444ca7994e022237bc6f7011125464a8808897632ec40444f039fda022263ccc79011131b6636808897db2fb404449ad935a0222499c93301112c7e58f808898d731ac0444c0998120222780cfa501113bbea5c80889dbf4cd40444ec1a9020222752d40f01113a3e9b8808896572cac0444e7fa5be0222730d2d7011137766ee80889c8749fc0444e25a46202220c5c18b01110e9e1d380889c43420c0444c05980a0222610cc210111306e60d8088945f28bc044491b9236022270ed1c701113866b0580889c0356940444dfbab9e02226d0cda1011137dea6780889bcf523c0444de1a94202223d5c7ab011125864b080889b7f4e4c0444d89a696022243bc877011118e631c80888c6f18dc044423f847e02220ebc1d7011108ce1198088846f08dc04440c7818e022211cc239011108c611880888447088c044422184420222112c225011102fe05f80888c6718cc04446458c8a0222123c2470111192e32580888c931924044463f8c7e02220edc1db011107660ec80888487090c04440bb81760222060c0c10111319663280888c9b19340444ce1831244da5bdcb7b011113a680c84e8818b03140444b8999c202225b2c3672509238e4718b5986a62a9a471cd8915de238c1c48b8916b2356c4ce4b5987122bb495596d71502294c5ac8a9506aa0cfc5b28a6b05520d6c50e4b6594a62a040be89f1222a2bac50e85fd281a27ec0f38e0c91c731cc54087b115c62d945358d5b133a5b5c5ac911520c62b6c2a988e309ee2adc5298aeb15021c1450e85fd281a079c91e8ea51c0211f424287a11f9611e45684b6595c61d441648dbf16ca1a168cd838302fa59d494381b701d61a141628ff29b7f2b8c3d88aeb0a2a2a046ad899d2dae294c5ac8a9504be36c659d8ada90f31d1c1a188789b131e341c4817d1ab626743e6852913e21afc50e8a6b15020bec52994d913f643b26c1d00515290bee1c4858b152a0bec2794d65a912007a6adc1c115c534d651b873e9a2b2a4c1548a7e903f207c5344c818b9a3202686c98d0552263a061c0c3124508061008db08137026c83b4d0b8ec64bd21c0c6190b2501a60348380974701a45d14b7b80d22dea670c0691f3d03ce03480f288f701a423d49f380d227ca65fc069284d0a7e034829e995f01a4ac44ca780d23e3a645c069258d31f603494d6974b01a45d249bb80d226ea30bc0690c2d31e60348ede98db01a47804b6380d22d8a0f5c06903d50ab603482ac98d701a4b154c0d80d23e42605c06920d130260349556819b01a40664c0780d248921eec06907b918c6034863097e701a4acf4bcf80d256b25e3c069259d2ede03495a6976701a4b394bad80d237825d5c069216d2ea60349332974301a495d4b8d80d250ca33dc0690cf521260348848970f01a494e4b7980d24f2a5a9c06917552d1e034902c967701a49e84b3580d24c62599c06927392cb6034930c965701a49854b2980d24cda592c069265528fe0349330947b01a486d4a3b80d247ea51cc0691f8116460348590946f01a482646d780d21b5a51ac06923991f1e03487c6946701a46574a3180d23daa3f3c0690fcd28be0348b24945b01a4af34a2b80d243ca514c0692869289e0348b3a944b01a4a574a1380d25782503c06922d52806034963a93ef01a4b3349f580d243224f8c0692cb527a60349060921f01a448749cb80d2582231ec0690c7926be034958c930f01a4ad9497b80d257a24bcc069212525ae034954e81bf01a406f496180d2502a4a2c0691ec5250e0349382926301a49e2492980d2465a050c0690141249603492ae924701a4884441980d21062490c06921ed2466034902e922f01a483f491180d23fe2484c0692139231e03488c690b301a442c48e580d2411a471c069215123760348f2a90fb01a4794463580d218d243bc0691e11164e0348592803f01a400f4839a2d220e489147f78b5a0f123f6c27703f11fae0b5816f008a2c9a3e8d18f1d99092e12580888f870b244a445f987ca17e23e0cf332b291efe50887b994361ed60df89c8802f005c1aa4793980e314c1698c3a8eb314a439f46ad9a720b4c6974683985a3e2c5fd467fa236538a100ce2b05a63882038c025040201c20c7c18f1a2d19f66cc8e8705aa3b1a2f1c5e32bde120c2448bac8bc72ecc2f1848f1751190e3878713070d189632180888b0b155c28a8d0a89e7068c9f844dba4a20222262cc6d01110d6619e90f9279909161228088802f005c1ac44a782fe1cbcb19819e893706fc4e743c58a7e) (ReplayFast.packedGroup 6 0x1b7421085929d0b0e0c5388a5d0e9e0dfc520835d14d23a145328e878cb64c5c47a88f710e6224c9e3852d26093a1617d89ef10f904ce8fa81c106f6262c53180eb092e107c0d893bd251604cc00f4e479c8e2b92740cab515b245245734e4795b236dc573481d8db62072715c5811ddd1a163a886849093148442442f380220bca00ec019003920b6164882c9c470d4cb664d8586a64aaa639d5c5048508a6114824486b30d8c1ac4bf798e62fda019c03329b50e8603c83a09aaf1acc2c946d58f661b525f9c35317e500161038004836b06d4a8b4c098c9230221eec3dd178d34261a98ede947f062451f4d07a9d62a42145c121051532860d1913a945752dc8de91d504951e1e882898c8a1b28ac490878685170a2c082850c990b28bc5c440f1801a03c260fd515148d03c600780f0983b3e346d049fd9b0a388c7154949983a307c3b08c14827b15142a18c85027a31821becd011a121d8468342e385c634ac0938d4685c7047408d8e72820f0b8c6918d57020e391a08cc053075104361be916882030404675810d13fa3282080c101023120764168949057a25322bcc5b51ec50abe3268456800f3d5c40e82af0562001c2bc821e9913026402e801e990b32242a749fd990a27f21c0c5c707012d1e5a38b8a9b7b26b44914bb783120e0cb08967712464a1c3e78f370d16002c4b0824897071c4c3ac49b19fea26e22d2c217048d08763fa8b82804f253411c8e8b1b7a16941688e87043a3a04019842d0ae222cc7a780270766337c1f283e7006e3a144d896c500ae4d840468b8726a508767438e8b1b7a16944a68bbb176e3d2c69782370402181478788af11663d5c3fa8b811dfa3584001821d224e093c74482872d893d2e21893231e9615c25dbc2d1008a2eec7458dbd0b4a11f40ff820d04165b147428cdf0b9a015c9b09309256236349968bb709a202fc7aa49b1885a00cc2b888b30fea26c477e4bb79d0e30ec4a2871326862edc18e828304ee35845dd820126d22e0273ec5ab1cf93f06008946e9ddb0624abe4e7b8d721d6a71fc30f2aed349e1f2808c9a23070450d4c9987ce33aa0b8c52902e12ebe5608999091e120c5d74c0f936a2a820b0caad15562a7c5528161154127d6345919b0f9104360898107193104060868100823334440928118847327d411c4b3183923f824f6c05d255119ee6dd8e7b05a638fa11cc239002d0b7665a8ca905ba33ca107cc0f1a4e083c6d94375a2361e4a11fc6b728dd08e633d8239047e006c008877d0ef2364c766946f206e16245988eed06ea27b2776c01b0efa1de46c980111d9a051c0b980371dd93e9649895529ddb459450e4b3180361de43be8ecd1b26051c72880110ec605ac01b9165141207e45984e939b8e365c16e8eba9bb3171c2e6828c9a4f0844607467b8cf6005a635c677243130867768dd905a63a4a33dc6490ef219ec4f648df8022237a597c48f0916264a4fac3530c4a0d524f6c62505f514462888592938b19d414849518446164a49ec15f003d24562db95692b060dda00dc011003629a2424cb4713e9006e00d80110dd30d4c52f401b87120d5400d801114da1ba43de8a6a8dd30044535801b002229b448a88490dca14842b083890c4a42e43c0854d12421ba40df81c1139e1c4cb66898a922b006c0088a6d21a221221abcb3b14cd006e1c48355002229ac00881c1131627bc53281bf139e05f400d8a710a2a29741b191830e9e189447b90eb1126176ca248a63018a3e3495183571e6e091a00dc515002207240df81c1139e262c3428a5b00361ecc31290dd14ca254453185552892120444591cf10de176c34f94c50ca247445304685a5a21a12424c01106a6297c424891513162cbc24d49158022070452f48498022212453889150022126a48ac38906aa00443d8891514d521260088a5b14ba0e2453385530a161e343a781bf17d207044e7847d13165b340be8529204606a44248917249521f60e0898a8f5306749a14771a82e4012080cc851a2204046934177940e24f400f40bd81ba02f2061cf8d1bee27143a880c30f420e0cb4c8ddd0ee251ccb0b8f6f1842443c0cb8b73289e2722061c9c518d637dc4f6864d1f1a1d442b180c5215e030c0088f6f08b6150c2a5914f0afe1c640f087a900861ddc26e81b302fa05da061c64d1f1a1d442b180c50492030c43e49c59bee03146358f8d1f4a4aac4e28a1d14a6238c54094d924513e967d28df72cd131ae7c692f9007231aa43ecf131f52004c00681ab0a9e140443e40c396a2030a7dccae729de2a92061c0c304913e966fb8ae293db107c24b928b1f1a158c3a889ed0356360a7cfc36315251dc6008864d018a390c3c185490ac61dc4379845b2d3a3d6a7c8cacd15a6276c57c8a649f1f14a44244f8d9bee0bea7c5ca0703613dfe8b083869ddf161c21089289bef37dc7774f6b946e25f27b4ca75155a275452f94ab151102f605e81ab2a993d9e01f803902693d8e2d786a09bef19146fb4f498afe1604b4d4df792363d242af8f5b018a03a47b780110492572c06282491236128c30c86a1261237da7a4c0e90c8a1bdc48d80c508423dbc00895cb04913cb63a78a9696032c045744f2b837e275a794c1bf13b53c765528aa9153a2a8498a8aac9e3327340df8a509b630bd458e91509b0749ec00f8a3d008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30fc6208c4318221664302800485fb13f427f850109ea4fcc194923b101a1f5462682fd182525265ff8c5b18c230f45f58c630062165c5c08605000a203460a87e926f606340ac475994d202aa341c3531511002605580090d051156055800908aa1a0e5388bd688ab02ac22a801118891156055800917ae02ac61181d7027a0bac27a84fd082210542dc84bd1c52252422a8c89178615ee6098c3b040a0ca458340db84a62e04085804d01b6204222ac5470a0206c209ecc5308aa02ac09e8683002230ac2a284b70a7638a43c48759186904f622a8a71184600fc05580110a8a13f429d84f5027a316c71481d90f1231ec2ce87611e1e22bc7ab8b8117de414c20884bd09fa13d48298c89082a2f2460b8949162d04f622a80ab00220f942a38501027a2ffc6338ea910b63d5c2bd8a67097a13f427a8adf082115ee0558011096e13f427a89990af6104462f905302262faa2bdc4b7133229c461180ab002212dc27e84f506a638a40ec8c6314c22e044a48beb20a6105209ec5a308aa29c4611803f015600442a2853b1c52076409e87890af6130c3b086051626271c8298be51702204c3ed8626938f12f427e84f5082a10445de8949138e042c5f28c8917f22c5e1028b169627151c25e84fd0a0213d456f8a67082129c60c58df2827b1154055801103160f942a184b7097a0d4c714823303b229c48298adf133229848bf8b13081604f4590d40326f504f661184fd09fe04f42ec937c827b1a4c648813d17e92c4e2a28543097612dc27e84f5081e25ac30f868f175e321a56fc07b12c129c61a98547096e13f428084f5082a10444a48a611332299e09581b094c32c4c14d8b9c88ab02ac5308a670d0611540048be094cf299c25b8aa315220cfc56f862515b529a60048bd694cf004488b44558d06002422a4a618156062c00885450a761e2425b8a6115822b7c5338bdf001230d2533ca67086631fc3b08c5a94cf2f6c3b08be094c302ac533845514c202aa533cbe114c30024341445597a2130c5ee40ab88aa29a401c84fd09ea56c42078a67046202ac530940314dd02ae2a38543097a01ec09680ab003d29be1a987c094cf29a4b0b8a690072518422a8a6114ce0d4c5348039097a0924537808500fa007c11095a894df29a4ad8854709fa13d420780390a0206c4096945694d30d4c537823908aa0f94b178a6894df13d427e84150b5e12ec25b853b14e229846228a6f12e529c6ac186fb0e6617b45bd4a6f98a60b6c5fe4a67896e2fec6158683186e0b6c5334a6997ae313ca9e8c4892931a442f5937c88ab41b401f84fd09ea1154ae647598ec22b7a22ac4fd09ea56c4207812f031600fc06594032be904f630285470a762e0440987db0c4e252409e82071e75062e0c58a610a8614ec534845b03160d4c2808a6316ce51820c5c5430a7629a422d82850c9a0d4c22a849f094214040c5875914d640ac5314759896e12f427f850109ea05b417a819f28821d64536c7cf18a929ae3e78c3900122f8a534c4bd195e57f4532c35314c511562a1853b08a638a422a4a638a8e15142a185010a761f0425090230362038c6c14a61808656aa52fc9df0902276a52dc25b2bb51ab63568d188db71c7c36d8147129a1b52520cb2f155e12444ca455d8aba2b9a17fc2ff1af21b52137c26f224523160b38b4c8e3f0c0446286d486270c4c38f4a3d859225347da88c4939f4a1c645841891574d144558b208bc70ba4a3745e188fa178c78b85e081f30f7c07c8474931713dc27d806292e704cc52f426384c6394a4acc035007a065a46ac697049521f69a785f509321494808803b12b2188ca8446e98ca2439236ac1330dd1143624091308937161c2c6850c88ff02a494f8244873f188423f43578f623c02099c8d5139e0d5c538887d14b6297480288f71126262c0be8e230266408c2a681a914ca245c1cf891d14d90e7e47b889311e6226c1ab8a6b073e29a443e8a5b00360e243908515220a1f24a2486bd2146298a1abca6b073e29a44c5887d14b61ecc3db8a6f14da1c1452e81bf12d20d5c4e7439f94d21b545368515073e262c43e8a5b0036297451e8a71200a23cc44d91050d7a25cc711849a947b21f436a8a6d14b61c141cf8a69131629ac00d90dd2a3e289c5328a632ba6120491f86bd0c4a1e0a36aca6909360e7c53585290daa0e7c4c58a6b10fa006c71186250cc50e7e534898b14d621f452d8a6f0aae06fc4e7839f03aa4f7cb6a847d094a29c41ae8a5d14c21c2c289928e873f28f453481bf139e282c294887d14820e7c80482951bd928f643e8a6d14b61c145378a3d176e299c4b48a5c976f2cec4c5413382fa2ddc534813314c1262e4c581c114d121f643e8a6a947b23544e7487d80360e2443e8a7116621ecc3db949914d207045db898a90fb29a424d887d1dde1e3476f8a651d0a06241c4967514661afc52e8a412a0e299c49181b3250e29b43e4874f2c26154c005815b14c628f423e864123a53bbe3c68edf14ca3a1477781c1131659d452095071de13bbe74281892092194476f8a651d0a006c7778ed300360e2452e920b0e9e405c0ba8a629ddf0d8c52e4edf94d20624742887d01d606e478681ab23ad302e75f84b70a3e50f4a128717181625ac5a04e859d0a298453481bf0382273c88a898a9acf0ee481d8d6709aa) (ReplayFast.packedGroup 6 0xd0636a94590f850c8627c85030822447a17ec5250e7250dc48c42f99a22261202cc9a100b2268a17ac52917510ad654b8a0f0bba2a2a158c2f90da90a3638185fe801300244d14251837e260210fc0091355063e0c78c9a843336cc85a8de283d708a40e9c6190c1a09120d3c98f067e062e1a9899082830d0454440f9a0761dd45d340aba2561b1c1c6912480ef014c00f40598aae1d1c1c488fd0f8205f402c898d0e160d9c80a88f111e623d483a900f106a21cc03b813306864084aa586c30d9e02ac126898f1a1a3c1c9f88307066213bc0d18535034e18149ae81b11026034c94b895d08d902ae4c6901511f2215c1b394c32bfd01de03b92ad133101de4c6901511ee224c47885e706ce155c03b912b133d01de65e847d0a1605f41c4878d0a5240acb1e91b503ba053c0b184c9098e1af41d68077036207ac1c3854b2bfa03e44c99305132d01de23e878d1916014c4cb930505f6264c9048d7e80b31d1c3ae83890f1a263c19f836300b2523484689990a1641e44cf8529204a450c38981dd029e058c0328b3506fe27fc4cb89890d7a4c5c5c18c8d11e6176c3e58865168644fc4c94059931e0d8c19f817d0e8e04cc2c2899f0a5240948a18713029e170c01b955f07a613f402c8b87133226240af8b35003e265c0d59397262e06c44ca88f101a60264052855f201e45c42a7954b08fa18847c34009931e1d3c004899b00360cec3c6898d1a1a1c2ca55900527e20db44c088f111e623e40d185310a6a069c1a99075113620d442b899106aa0cc4783943904721394277830707262624476914720ee0a2423e80d3252e55ec17d931f2166081c86f899e8013263c0558077132201dc3e0807706aa00244cc81d3027b1ef447140099336004425f81bf130200244ce40ab80ee02ac4cc899f1336142c00d899101b34fa406c40ab80ee1f0403b801b1322267c1ac8ba12b51002666591430972588a003c72d15b10016003875d000a12dc8de84ff09ea0d4c09e8645001210240a09473015505060028f6f096e04f41e88a69184d0026002813d046a308c25b91bd09762cac22283d109fa13d420b90730b9a002209ec00506a612dc8de8a63000a12dc09e930921fd04fe1278205141104f6002813d096e46f425e8caf06a6087c871413d800a3dbc0088353000e1d7425b91bd0b76150c27f853b09ea13c422c8f09080604fca39873f0f9e050409e8ea2828312ec25b86f5192904f63b08c90800f12f425b8007002200140238173237a08f42a1853b047204f422c413f8a0213d40cc818b000904169d083850519001e25b8005237a16ec25d8501000e05049848353027e1bf437a82f5020904fe00284b7261246f42dd8545027e19347218c230e66331c400937d0bd617346228bc30af6309a0a0c007000a011c25b91bd0a8612f427e84f50282105c10c864d140a414c1198caf1846015c59e8c4518760bf46134219800a12dc27e84f50282105c8de84bd06a60864657821f80fa298a10cc005096e46f42a1853b1e122bb20a0c007096e00148de84030a02050417a8f2514c9050600284bd1f3a001409ec353096e46f420185011e4a298a082cfc714c5001e2a2853b0282001c3c4813d21c6041209ec13d028213fc27a873f000e151429d878906a612dc00291bd0a8612f4280840308b232bc02b832115da3b043a186a6800f12dc00291bd0c8a1514632835309ea05041e884ff0e7e001c7b782e914d5050600284f5000e12ec09e84b72612178c8868140831712dc0a0ca65237904fe119828509e104f625e84bb058e001e25b8005237a15146328007050a19146118c4518760ca45cc4007896e00148de854518ca311461d8007020b0d4c25b8005237a150c27f853b09ea13c478480ab8e7e29b2003c23318460ca454c400587ca062c05582c90022001417a82e9000e04141a98c45184e31246298c3b0ec204f4611823317ae10cc5cd8b11053654f209ec35306522e4c5858347052a22b442040078156001417482f500220b241f28545097612c429d875d0f1221dc1428e290b7e308c0e38c45184e31246298bb918762f5c1d285a30d520ca404a802d068e211442088211e9e232444e8f57000e0ad41da86d30c16182410c813f02821304382853904a2093c8664105820a04f46114105815600141748105060607641a982f500220b240c583e5043e31146298c4f18761aa41948455056241cc3eb8c51101e086a10fcc37185a30ac6128c350d52168c1948e29000e0ac45ea885b0fae025401683b3101e10bc10f8c39186218048534105827a308c0828e29189d04f61428c4e820b02ac1a9800505d20bd400884fd09fe140427a82171c3204f46228bd7184e312461d8095005a0ca422a9073230a31449f99127020a3d8222acc53096e13fc27a873f07222e3a09ec011027a13fc27a873f096e31146138c53189a30ec6098329040e2c1458586c7161104f610b8e1920e62f5c6138c4918a630ec6098c51012a0e942d186a90c0e2574409912680132f5c6138c131786314404a82050ffd001661380ab027a0bac00882c907ca12f422a800918461d648298e2915be001420587d517fe316c5f58c6318be00c42cf8b81085a47f440647d58156308c17587d5065230ea3eac18b1892312ca5e8c4f085a26f2002ce2920a625248298b2105fa)) (q (ReplayFast.packedGroup 6 0x63c67982e516d6272209fcd871b0204fc654418f84720a740c742d39ef227f44ee418f9936063c68e8d23040a272214ec095015e1f7c7ab829d1d62391457f8dfc853b130c56d421f8f5e5604b5240278f7a009a011c0110aea008a0bbc60b13c104164318ae4817b070456c40b1958e2a345658ac106c61d3c18d4023802e008c05880b78f7a0bea059c02d0b3e10cc05b40b18046006c11c80170eee19f41188ee90c0a08f410f80950eba0044ad88353000e1f3434d868f016217347b785fb07ca02cc1a882d31d6502c604a801b047219f400880b305a633cc1728e070ffe3b2a011c0b1002e1ddc01180112b620d4c00387b10f66320400b87b30f621e3400d82310eee3ba411e821f012a00448cf810506ca05dc6f780bd25c22a0c14e8cde82ef00441728e071d5633cc3ff8f5d1d9502f600d80bd19520b5466f40bd80361b3400b87b1233e45443d9878d0eee3ba43bd8def053a29f453f951d257e40f40e0898d017a13dc0bb429d80362d541548f5d1c763a2410294628163006c11c80170eee19f41188ee90c0a08f410f809500460044ad883530162467c53a82a91c763a2c66f80db022e35848c28def040a0a72058c01b0462005c3bb8ee9047a087c04a82390cfa0044ad883530bb62a94556859515521f34381869b01622a8c7b784dc81631b342a991f119e63aec2cf80b08b2b0d4c008823d2b621cc40cb8f690f820624b3a81312bee0c7a169c6050b3a0b543138d871b36550445740b3812a38ec7458e831d1216742188f41224d008e11e823904620044ad8801b043e19f477480950c0a3754406881110263d5c7a787e30fb60b4c6548d9d1b0e008c08b8f6d0166365421584312a7e365a169c01b04623ba411e821f012a08e433e8f45003608f410f8029047219f41188ee9012a0044ad882d319e6393c7598117016610ac218953f1d750b4e0148095002256c400d82d51c76337c08b80ae853b093c14e421f8bfe345a003c353000e17bc0e6c017004f1ec417d4007843e160c00881cd000e1a143e64007804e07340a7800715ca18f42d685ab0b5e160c2c08011003625ac1aa8ab9143e1dec3d9968515ba45b4563956729822eec14d891b0011009e0e6821f000e16ac2d785830b02004400d87630b2a1a6c4b5835525ea287c3ae8f4d19d633cc65a8fc105a6009a2cac5950f99073610f85a90f9a2c8c0e645a98bc6001c57285ad0b5616a42d785830b02004400d869b12d63a4c1aa8ab9090a1dec26e848b1f223c5456345e38c7a001c572821f0b5616bc2c185810036178c34d896b1d260d5455c8491090a1ecc0048a2d15a5178e57280110f9a178c3e74007800e238c329801b0c7a16b42d585830b02176c4b583550f66137426a94c7119e236480c88930be62ba49e68a928ca7001c31e85ad0b56160c2c085db029e194c3e687c912d61decb42801b09aa531c36188cf15d24f9c54944d589aa2b8480d8a908d87531c840941c8ca7087c2c18594800f087c2c180070f9a2c8c0e685959f82467a0e6c011039216ac2d7858300360b440c4919b07060b148978f0c800f006c31e821f0b5a16ac2d485af0b2a160c008869b0d1e0d54329816f1d26001c3668af91d8e372c7278eb31d96272421681cd05362c3c4c089d9018a34e2329c01109ba2c9c3b184f909f63f0418e831f06fe4d4a31ec5ad0b56160c2c0801b0bb62aa455285150ca62754553896b06aa2a74508877b0f6601b455687030e56270446b88d91546219c4498b2716860dec27b8aa10c7a2a7a342d1a1233e0514162465391c62a9455485ad0b56160c2c0801b12d60d5454e8a110ef65a1455186cd0b4e3fdc54f8491123626422f9c553197a070400485f309024c1448d8aae8be727bc56b93cd151d178e0e08685133d14e60df8ad889ab2acc5518ad906f60704560891b1331087e1a9821f0b5616bc00885830bc63bfc2bf84d50e6e1cc42f9801b17761e4c0088d8f2d8a287418588e31a15135610f87cf0022178c0a785fd09aa05bc88a8538843f006c2d785ab0022160c2f18eff177616b42c0857f0d361a3c2f7896b06a6194c00a81fb2d8a1b0c25c830b1436005c3d9821f03822842361c145001e0d5448d80110ef61ecc3b78e2302de213481c80eb09ee4172329c3530d860044329835500221dec36796851b92245c09d46cf8022342c09d46c386a61b0c36787c90ef61b4cb4287c08da7006c00885831dfe1ab45dd857f1f2e07ec9ab96c50616087c08b95988d9f1ecc1aa46c38022194e7d992d30a462c9c1aa45e38b5616bc2c186528af70d4c3e7453980360b842f1857b0d9a14e2354ca7503ce291a329c01b00220b04168460b837e2b8a304ce451c920fac6664607940e28d22ffcd3905aa34ba2f1cad90ca62a8a2e1c0a30132091a2dfc01f014f029c79c45a394024ef22bdcfbb15c914e629c8a7f0a8b07044c645398036364492288d110562a4a170c01b14ea2aa455292451545067600d8a1b141a28445078a190aa60b820a9c18121ce14a40a985cd033a3dca27fc78119c22482278ce430c9a4672068c24301a2092a039c3eb00e5139635e8dbe80b3070402c40f381e6439217bcd8b05ee1b52264c6b1124a0bbc37d44c18ed61d6a258c67701f611e217cc2f9142111560d580ef03610ed636d8fad0da90e2636a93131b15) (q (ReplayFast.packedGroup 6 0xb9628f8d67077217acab142e1867a402a132c1bf152508fe00b81cd8f662a9a0e1c011003607347cc81c31a2a3a320e6c0110472005c00d958702de073455489d515f22a8a0e6c239002e561c0e6891f020a0d7c00d82a9002205bc74692b7070a08fc4ee825f139908fe00d81bf15f22b620e6c01102de006c54189d115f229f20e1c0111f32070c80f912d0035070e0088f99003644b453a419d896e55120c3d2d3028a3bec6628802813f00440ef818710ba005c11f8fbd0efe1dcc04f803d140e16ac0e181cd1f2e1bec0ce86af26a641449b241cd807a281c26782011676493473e904b1ace3f4a0e1c01103be061c42e8007002e08fc3bf8773013e00f45038e510b5605bcac281cd0dba134c2678dcd038649348aa916503fe164c7fa8fdd1c11061e0ef823f0472001c00882bd1ca209940c3816f097e134c6e68e0928123ad40ff83b6830f00440ef8017047e001c15e8e51030e09943b9877f047205f40ce84b7012208020cec1df047e3ef42d586bd029e0d4c00380110df61abc18f91550339061e2d583530016061c3b18f972b562cec36e84cf2b5249344a84265800e077c00b823f04ca39420e1c00703be005c11f8e510ee61dfc11c84bf096e02440e142658b9a1dcc7de85ab04720d4c00380111fa617ec13287631f2e44544bc82232b5109962e68239000e00449a981fb044628c413242bd8472091a11fc01703be08e4003801b00223b3481b823f28de163435c87810a8215840b78dc929820af41178246857b0dfc89d947d04f2091a14ec6a91421099651c897903023e5c18f87ed063908060b2893c838708e40038dcd1d923ad41db81c30856502421687f31df63f6475e881901fe38b4348812b04ca0a820efc007003602c46c941cd9fa617f42e585c91f4102c62d58007002207347b286b30efe1dcc16080b120021444a4d40b1839a2dfc2d580111eca08e4003877f0d660b0437d911b058a052400780190ee626c417382470162147ca1d84d7249a23bc8a58fd10d460c4c5e540b18bf617f42e38b3f087e02c406541cd800e3a9c00d413f8b3e10cc314811f9ea602d2072c363279a01c641e833080931b3456c402395ba300c570402195262ba45728ab50e9e45ca003c071000e1acc411400786a60d540388011004640dc0248071004600440e6802106a6001c16085890bee004415f801b0f6606d4647838701bf03a49de4091813e0b82011c02300931dec03881cd00420d4c04881470f82012425c819680930d4c0108071039a1dec04881470f820524024819a812300441628589220e012414e87c103363c8c01b8d8d2d0d012629387c080471dec3bc8071039a00841a98011031e0b9434d87b3004616242c686b7220e0af4a7e8eed1fa204fc048840d01be030402440df80223bb400d80df017625845d280e51c7e047a06fc247026a037cae540918a1202441ff8961048e04d402483a8827f0b4c45b402385ca1a3c010818f0ede1dec03881cd000e0044a3782c5027e0064007814b00460ec426c85fb079e246c058c2f30a9d008e0388011058a052c00c801500420b9434d801b28de3a4c1a9813f0f661a3c0c780ff0ede1dec3bc875d039a001c2ed81df0402153c4d8935329be091c64780c51f860bcc2fd8fd10b260f9426e8ebf00463e444b180b114be12040aa8e8085e7161c2e58c7708510b960e68353000e1f347be87ac85c3029c12342018032052c4d88f0b048d047ea6f8c8e80e307340108353000e006c00b87790eee1dec3b78793023e091c7c2809f00e21a6c34787b305c20b9418c8587280e187c2a5801b17760804008801b05a20b4c88a81df02de1d8c9a98b272d8a3634127830b14110b9600d82d100220b941c380e903aa0a3c3b1936485c3006c1238f8517760b440a78efb2ae20c64ad48009036a409c1798589220e359c17042f380362eec2c9896b0b9a0a3c06982f31e390c665188945063e1aec2e6859285c30b84179c01b0382049c68a8e8284cb094c12a8d6880e3005c01087770ef60734003807083070514969407180360b4400885fd03060b4c0384183802217dc2fe82d30305047e00d8021002e1ddc3b7877b039a0d4c00382650f9a1a6c18d86bb05e60c642c9811f28ba0b9218cc01b0b9a0c6417242f386361aec11b801b05a200441a883750b261734179946700e10dd600d8bbb046e1ab43c983748637006c5dd82370d5a1e4c18d835114620dd630e854f035a04dc08d800886a30e1c13e8107026e002218dc4f90036047c51882e5836a371208fc01b177608dc356879305a20044111861d0a9e051445b89310012537c08f8c2084cb006c00b877700422eec3c982d10ede1dec0e68353000e00443d9826509f22164111861d0a9e05147d288b684cb41141c087af28ea411400d87930b2609942fe852702fa4932132c01b05a200441ce826485bb21643d742d587322582169c5270a3e05ba0e6c353039a1ef41aa429d8292004409f957d03021faa0c7c01b00220dd20c1c01b00221624926946f0f2504fe00d82d100223bb2038c18302fa22da011c2dd1b0235ec0388d9880430044ad895af0086065c00895af001e008c010813f12de0b1209fc01114de08f4ad893b680431ccc0088f6f2b5e010c7ac8a6f01fe0084005823d046256c409d869b22224d4c00882d3027e) (ReplayFast.packedGroup 6 0x2644552823d0ef21dbc3bd8157096e5a1426c8165174202440af8efb29be291c2209663230e2a844f98c8b28fd055e5568aa9154a2a8c1cc828c82ab02dc1a9812b132202f41aa8a7515122a9400d833b155a545c9f890050e16068c298853511ea451c83b8873070e034c07d8aa10912119c270928e82570d4c05b8a89017a006c19d8355155a04ac53a84f31c4504ae1a980b7151202f401180c112460d54556874f06ba031454f8aa50eee001c5c196750f9a291c5169613154102f605b802306a600443e080c1018a248c1ae80bd154a2a247b48aad153e1d3cb3a8a472c262a844f782fa817b0d4c11f40b786a604ac3e080230256055c05b8023002204ac0aa8157047a0d4c3bc876f0ef61ddc003801b0f9a03140608923017a05ac168830f16e21ee20abc15514de03041c1892282ab0d4c3e08353017603040aa87b111be0d3400d833b140e248c1c380e90362068c58081bf27e227420aac0c50182004411e83530ef21dbc3bd8777000e006c1d987cd017a05ac15f82d082570d54095413d8182248a013c1c1004d04ae0138023002204ac0e080091c4606a416a412b804e0d4c3bc876f0ef61ddc0038b830f9a04ac16940bd897a02f2095c0c5047a00440c782d5017b06a49de812b0635012600d833b27e207040ab40278eee009c57287bd15c5009e5748a930e9e0d8c00d833b06b2460c47888f320ea226c9fa8ad909b2009c68a8a7f066a50e40d18a51166641da013cb79027a2942011c7790ef61ddc00880070036091c0e58027009205540118a9315d20d8c0b480bd17062b948c188f311364fd43f08ad8817b2a4c00d833b1a2a29fc05e900482d32ba41a98a930036277ca558a7f0f8259d452880b715d22a4c00d8ae506b204f614a8a1a8047055402480270ef2091c0e58353004604f405b87cd0f8237dc58081bf161a05a4b3a89d313c6155452f94df02b5073628b851513c504f61a6901f00360cec15481bf05be48dc4f34023827a0d4c3bc877b0022001c3e681cd05a60d443f094df00360044516928106ea04ec098847d01a6454c0114375945a00e45098f4903c10d4607481d5142604c20e6c011039a1f8456e42d3838200220e6c1c100123e349408ac722da2ae20aac7b311c60ecc0244151837e0ec2024c0270ef2091c024813d06a62a241aa8aad0e9e2a943bc877b000e006c55487cd0e060544551941d22a621d423e90190f1d054600887e0817b42fc4784049804e1de41238353039a0d4c4ea8a89154a1dec3bb801b00223da4556804915521f3438189c115464afc05e84dd164e56141698ff5153a537c8c188f711260dec54f891b0f8102f63bd877706a62a9400d89d515522ab438189c115464afc3e68a890e9e00447b48189017a547454f8f5f2b0a302c7fa8aa129be584c523404986a600447b48aa50eee001c3de89711546415c2929249153a45b454f8f8d1835009e3bc824706a61dec3bb801b029e01240138380817b0d4c1ba40278036004405e881f02aa009c4e984bf02a2006c4f180d90762279a05ec14f06a61dec3bb80bd13ba54741a889e0817b053c3ae80bd0e4206fc72340bd8eee1dec0a78353017a14e4a8e83519bee1f0205ec14f0a720d4c3e687770ef602f43b7951d15c60e0c0de8351133902f61a9877b0eee02f41d9c7b30c160ec63d989e0817b02f41a6d1e7152502f658080bd063b407c53f40bd803652ac3e089dd1f1a5472024c14f06a61ddc00d833b09b204f447187b3069a0ec40248a7d15222b8405e93f102af00240d18e22809304f447187b3069a006c0248a9315ca2ba458d8a7e8093006c0ab834d06a61de41238049027a238c3d98777029e13641d880070a16154c0e0800911a63d6c48d831d15e62a0c5638a2d28223cb45f4431d83820c721d8c01b15522a8c3669517155a2a945448a7528ca31621a6c779048e04f447187b306a60d3455483b100122ab455287032cea3e3451694df148e2a7ca268aa087630d343bb814f09b22a8c09e83530eee0d3455488e30f662a94556801b0d9a0a3423e82e2869b04f447187b300360d340e08a9315ca2ba450d829b06b10d363bc824700221ddc0a784d9027a238c3d98f6f00120d3487883b0869b1de41238049027a238c008814f0f663dbc004891b0036055c18e8a9715ca2bcc563850b0aa61d3c1b1967521e228b4a0888ed15a654b4481431d8ef2091c0088f6f0f66002448d801b0eee1d7400386cd063a350c6908d490b3e3c3c4598f4f069a28542ee83b2869b10b41d78d47094a53a41468ab4863b047c2198431086a39a48ae8ef3297e38dc34984a510ea025477b82b520324f341a6411f823e15c2024c14f0ef21ddc008800700360c7402489550cf9012618e87790092091a1ccc3b7003501263bb814f09b20d4c00d839900920edeb298aa880930e643bb814f09b2006c1db8355001207040248ae4876f0d543bb814f09b243c41a987790f9a3d6c89c83b189aa2b721ccc7790eee3b1a18ec14f0ef2091c1a9877b0eee006c18e838192c654741bac7c1047e3e3218ec7770ef2091c0a780271c960d4c3b7877b000e313c7138d370f8224d404a88090fbe3d5c8938ec51eba1a4c06181372a3a46f40d6831c86ab1ecc4714351818656047c6431d88ae0c6e23886a08633055429c42e5893e0b92179c27f1759)))) (q (q (ReplayFast.packedGroup 6 0x3b240e4816f1f2e06348da84f90f4e20947048b0322a61b0c10488aa822b00440038b532dae05ba072c481120648fa058c3531551026e8db837a812305ac4df8172801302440c7809b0092001c00d83530f820024b088d0d032e592c746409b8092001c04d811b022a337204dc0910092001c64f81211a5902465378049032e08e400b823d14de0124003801b0022024410f90772d5637740e48753001251bc33d812119c5024601e885d14de08e400b823d03ea0124038800700221dcc3bf80910136148c969809f22ca051411b8a1c813729bc8da804986a6055c3e080e5016208e41278007003601247668147002e01dc10f9076809303940248099013501261a980e5049e07d404f8157006a01240d4801f00ae2dc417c404986a603940588011032a077412781f5013e055c42e907700a6080437c8773030e0e147fa82830091055e07280b1006a004409480bb277a1f9a058c24f01ca00d4003801b1b263a9c5bf80b1025202ec7c540b1800e006c1278ea71b2608e40728071002238b462a8dcd1ca23b243028f47002e00543b98157041a44a476181f50161055e2d080070036093c7538d930472039401a875d0efe0b9c04880cb085611043168da502ad093e11e80e581ca001c69d4077806a026403b40b3847201c40038ec91c5a02cc75a418f80e20af2072c0ad00e2001c0088e511c5a08e41238ec9007207847b7857f1d6a3d0c127824d1fb63822057c23900e2001c7648d3b1c5a3ad4302811b027d01c603880af02fa0394118818e815f01c4057817d04632d440db827f1e6d039603881f50462027a057c007002e1d44a4d87a70e3201c40fa82310472027c85e869f143901c600b823104720d4c003801100e21d4459880af2382027c34f82de815f0394003801100e22cc4057823100363c4c1ce8ea681cb005c003801100e22cc4057823100362d4c0b78ea680e30c6c1a982d5042e006c19d807115262b945748aa501ca1f04b3a8d1480e30c6c1878353002e08c411c8217000e006c19a80711fea087c5bf8ea6866b06fc18d835305aa085c00d833b13c6274c4ea89e701ca0aa43e0967513a10c6e1a982d506360cd40c785db06a207340df89e313a62734a9189e686a329445498ae513be426c574433580360d4c16a830f0462001c328833515262b944ef8ae90e9e14746498da6866b0c6c58083530636537c18791e70ca208c410b800700360cecb3588f120ea0cc41538ea686370d4c16a821700e22aa45448a47155a2a940c485152a46176c79b818f8472001c0c7430f802e00440b7835305aa0c3c36e86ef073a08c411c8007013e0bec88c869e861f005c008816f0ac212dc1ce82310472001c10f89b1061d02be11880111f320c3a016c02d11763d4405741179972045c68d4319953e2aa4a988aa2861f001c00d80110fa10b7e0e18a9485ab00440fa82df05aa005a16fc2df002207d40b780071b3d0b7e0fa801b12c60b7c00881f51e66001c00d89c9061e274418c89cd01d20d349de82a9057e3a3218cc00729250c3e0fa89c91e66001cb3a949313990b7e18c801a85ab001cb45414182822aaa169c5890b06248463242d18f661e0a11bc2472bc61a9a0fac01103ea08dc0be85290d6615ca11fd5df048d08de11f823703ea004400381c9002e470c5cf423f846e14a411f8e23126205148a8423f8d7e08de48e81f5002e1df4801817d03ea1dcc3bf86e50022585c2948007006e56ac0b9857d028a4ef4488854f1c561874b558246843f150444341f5800e3234008801b1f2a1cec386911d0aea3bfc766418f8d3e0bea0b4c6dd0dde164a0b2c2e92a31055e8a688b282ab10b456041519a6610bc8f68eb08257010c12340bd816e29d45238c0f155902de0df8b01139a276c4da89d08167025430280b2804f1944b184023884e007a003c017004608c41a9876f0ef61ddc003801b002202dc01395170256012405e82bf1b8901c6a8b801b06762a2453a8aad055201c4802412b800e0d4c0118231016e009c1c3827700932dc45068a111436288c50781bf00922722013c0b7004608dc11887790ede1dec3bb801b0022009c1bf8fa902563e9c0c78bbb05a21ab4048854f023606a40d68009294e1f9a095c0230462001c5b880230312009c1bf8f3706ba02dc10b83530ef21ddc003833b0f7e2e0c3e686a108fa283c50f8a231422286c9e6815b11e214c485040f999da4cbc65a40bd897a06a4786854f04f23ea2013c1890366152c0118b6d250e08c43b7877b0eee004400d8027045e19fca2e82d103ba1faa013c023031206dc5a880b706a61de43bb80072cea30343e0800903ea2e0c3e686a108fa009c0ab40b780461dbc05b87b106a6006c3d9802304621dbc3bb8007002203e41c29287017a09ec15f8b71177637141c78a10817b0e1405e846f09f2077207cc02304621dec3bc876f0eee063c048835300361ecc0038011045e3ea433f8bbb1ee22dc458a8a1106aa054205ec01b00220e14943821f08de0b4427c87ea816f06241c1919b16a206da011c353016e2a9405e80230ef21dbc3bd87770022001c0be812b132205545c183550f9a059423e8489091e12443508aa1153e2a7420f866f23ea19a40638453077603e49f084250b25059605b8353000e1ddc05e8b831552008c0958355155a1c0c544874f0f9a) (ReplayFast.packedGroup 6 0x1c33a866d009a394c6ac8fdb268e18bc009898904d23c4c70d404d809a013c4c482951321013e00382070c5e043c7ed8d50809b001c6b78edd1da2044c12e838f136d009600380010cda19d472e8d73009a009477286911dc2044c4c44025800e08441038d011fb6384a000c0070cea000472e80251ae6063c026c0070cea09641298e13103638d2012c0071cba19cc33a8287005e384c680802507062d4471a81210bca2692012c0070cea07b476940018ce619b433a800101f21a3c34987a1004a0a1c017804d045628240038cbb130a013c7178124809f001c1318de4809b001c01787a5130900be00380532bca2c641244025800e261469f862f04563f6c6aa8afb15fa12246b68e0b1dba23047184001800e00bc0f5800701f21e34012804f00e600bc03a85a1009a35c46ac8ca50c06082c00093291aa21fc444c806f134a197c31785c10d3635ba037c007121a24aa026c007005e009402780730f7603e403a819519fe396c026820b021601ba0cac00701f200bc012804f00e61e3403a85a10c06065435095f103a24ca4ab587f10fe610ac44c88190d56073c72c83e50b8255b425441d1800e333c130818e832b001c3dd80750d3618bc0ca8ccf19f6098427589a508f208e41ef9352832b013403780070416390203ac0071b6a352c65b8dd3021609844d295f1047224349bb406f80de083c4d34073800e3a8a027c02f00ea001c0ca804f004a00bc7098dab1aa237941068e0d0d1e1a6c0398e0f09d6382a0cac007005e013c012820900ea35440ca8de480eb001c03a4195800e063c1308e0f00eb3f74114404f800e0094017878d01f2013c10480750002077c72d8259031f043c4d24001800e35c46ac86030b8a063c12d800080eb001c6a581df1ba5013e02780750d1e001c02780750d3600bc0f280250f1a03e403981951b6a0f2472d8e570b420874215842d256239520cac00703fe352c6e984eb1ba101d600394a31cb901ce003824b006a009490e8bb0809f001c9778e9a804b001c012802f049609142e18075047257e4af8404b800e3b5a012c007005e07ac003802f048a186c8cd80f90496012c2e1807503ea23fc1178601004a1a8c35087b3280e0d0475f8072804b001c2e18245005e08bc300861b233603e4125804b00ea07d447f8025031a013c94a800b00e60d043d9897680e70b240ca842b10c1013e00386010b02092c3c680f908be3afc24a9407234e1a7c3d98341059207443f88899009e171432e404f800e33fc7718ed9009e01ca025c007004a06342e1824b005e091407c821f00ea08dc0254075abca4fdc75f822e8097001c10f8e0f0c0636ac6f28e130f1a330c5b4956b0fe21fe444c87dd024201bc4d480750096122c07e8e0b08be1a6cab7865c843f001c33982872bca4a547098de51b56330c025869300de04960928e0a804b001c125802f048a03e4470821f0412009411bcfcb0c36466a012c0071bca36ac0128cc2843f001c12588e1005e03e40fa82091c82001c0128cff04b62822012c5a1004a04844c08f75041f06fc4d44209800e00bc0f541f5800e1e346eb8db5196e013c0c78dd30f42373c0f6c2571411063e301818e805f001c3c680f9049a19d41258209041e087c0f6823711c208e411e802f1b6a374c65b860314b500be003802f16d208fc3f88f7b1cb500be0038cff1956180c2e2802f03ea197a11fc00716d21fc43f987fd10324ce445882a11dce3b8c0928fea847b001c11c8e131c1e37946d58cc30c062da4ab587f10fe6226440c85770cbe0a84ab784830d36382a11cc0072c0107b6003878d05261e6c72e8dd71c2607fc0f64237800e091413e82090a9a451a10fc2090392001c33a824504ee09e4125820f121a253a104c6750411087630185c50c52543c32f4209800e092c104820f807a4be2104c3530f824be4003824b006a3f141c287ae8003197c00081f5843a22fa0f6c0071dce35cc70981df80a2257a0e7c0071b6a39644e18cce8387001c16841958b4247fc0e8418f84b607b20c3ca19143e283c4b48a2082e70f94256415782f6066a0a2c007048905062d58d56822b0454571412b86a62b8c5538115837e238c4f040f9800e3a7206dd20b039e0502059c00727fd02be003871e813f001c4a682b080e3001c1254049800e0922016c523253627a200dc20b061636a200bc20f01f100466778ce90866326a004c48f15c5001e004823d000e004400b875d1a763dbc0594009801201240c780bb0182281c016814f04720d4c038800700363a9c6c98b7f05aa077c11f81b080930454024802d06a6006c0fa801702ee5922016c35305aa0454003801101b62cc411c800901fe01c40578ec91c5a31546cf816f097e012411e8f8d1a7602540168eb5002e16ec2688f27099a13fc7af40498012001c0388e2d04723b240248cf5012e35ac0748353013d02be08a800701b608e41a98009009201c4b3a8b3b032e04ac9de80af013f027c11f94d8815f002488a8b3b022a08f47ad80ae822b001c72840db822a08e41a98009009201c400395171d9233d47168ead070e03a47288d6b012f025c06d412b80e20044969812b02e504561a9801b001200440038d9f206e3a349708d15022a2cec0e19650822b001c1a98009002e367c08a83651d5a006c00890371d1a34540248cf50472)) (q (ReplayFast.packedGroup 6 0x166c3158a0b1442287c36483430392286c2ab8b310706466c4fa8651072e000450b926301ca2852315d2c304d5166e1a98a1089b70f9421583af099e0f82253c6950d2e1a221dac2a104a60fa41e4439d86a6291a1aaccdb04a50d0601a803900e10afe1a98aaa8493090c1f285db040e083419d85e50c56097211dc3531539080e803901481bf249c1da406f8122037c1a9826b00061ef406d86d50406188434c81d5004201bc02c8a9f13222aac544848f15ee1dc45518ba114e9080e0be84550a5201c410192c501d23bec0cc420386a60514038817d08aa09ac00187bd01b61b549de907727b206dc0d18277040608e448b92788407288c50793f11419037e1a9800301221b543e080e9277a08ec03880df040508ee34c868b23de04e409b823b26c62582101c67f09a63e6499d8f4681bf0e7477d80df1f6502461a9862d0f82191403880c7028a168c36a80030c8a01c40638145195e05fc2948203164a0c241189077057e1a842a385f3094e024417f42038e66180435c8b250cfd000e1a9873d000617a439c862509b6088c29c400386a6166c31280db0b36191439e872103da083c1a0820d1436080c124800306aa19dc34695470421166e39e87210e860d4c34f86710cd614e406d40038b363cf445288a71eae1fcc893800322ad080e2cd8fc9043a514c10187fb0416222413d8f3d06a91d0e10783410b3607b40a2869f04f60a04105834b03e91cf639e87430d3e19c433585390eb215cc39d47639abe35dc1038d528eb30d4c119827b0502036c0f6820f043a082c3ec81f48e870d4c39e85e90aea088c29c87388e830d4c482473d86a6189439cc0db00e51cb61a980da8d130f8410483e9042109ae39687b70e1e49b49e48667238a1cf4344826a8e5b1cb43db80b28e5b1c7c36a87b70a4214a41a9816f01b6258c187471f8c4a470c0e14711971619b433389188e1b0d4c19e838703c50b0e0c0817b05851bf61a98a9e8df34a243de8b6e8dbb05fc7c044bf956e2b442428ae28043286c1a984bf070a2ba45528a9306fe29fc80288f910ae23cc44d835d13362b8cb1a80210db912fe1a984bf15491bd628780d881970d4c2c589f103460b844b9402186a61f040be8455154a2a4c7dc833d0c4a1ef40998ae50042418c5b18ad914fe143c88290df0d7a176c2ca914720ee09f414484db00923b040eb80ca8ddf0d4c7cf8aa48dbb0d4c0598aa48db73abc75c84331a651b4e39d87410e222462169cd2b1a521d8412b4007800e0b4a367c00719f11aee003960e844f001c11340d1800e034235cc0070db50bde00382f683d7001c0f54389800e0e221dac007076913c600384f085ff001c17f41d3800e074a356c00711a90d5e00383568d57001c43e437d800e0df223fc00708fd1a460038a2a8d0b001c40e467f800e28f224dc007093519f60038c848cf7001c60e44c5800e1312337c0071c85198e00395008cbb001c5774653800e30122c7c0070b1d18f60038e1c8c6b001c632462f800e379a316c0071b41136e00384da8737001c1cd4623800e251a044c0070111186e0038be684d7001c135460b800e20b2302c0072145180600387c28747001c1d145ff800e2e222fdc007176117ce0038f0284cf001c13345e5800e256a2f1c0072be117660038c068b8f001c71945c5800e1e92084c0070211170e00392908b53001c780459f800e43d22cac0071a1115f60038e8e8aef001c3114575800e39fa2b9c0071cc115c60038e248a73001c51d4531800e31ca28ec007129914460038662845b001c11644ff800e289a27bc0072c8513ce00393be89d7001c70044dd800e37ea26ac0072a3d134e0038d8a899f001ca3c44cd800e3782261c007280912fe00393fc895b001c6584229800e08a2254c007235911e600390ac88e3001c62e446f800e2f62233c0071a3d10fe0038784886b001c7684429800e34f2212c0071d2d10360038ece87c3001c76d43c9800e39521dbc0070f110ece00387828763001c6b64399800e3b621c0c00719fd0dd60038ee286ab001c7734351800e3a7a1a0c0071bad0cee0038dc2866b001c615431b800e394a187c0071b450c2e0038bc485f3001c62b42e7800e30a216fc00718d10b5e0038cf685ab001c76e42d1800e33f215ec0071cb10ac60038e9a8543001c72b426d800e3272134c00719f5098e0038df084bb001c6fc4259800e3a6212bc0071a49094e0038cce849f001c6b7424b800e343a124c0071c6909160038d628487001c720423f800e34c211ec00719c908de0038e94843f001c6ac421d800e3502108c0071dc1083e0038ee48417001c7094209800e34020ffc0071d2107d60038d7283db001c72e41e3800e3b4a0efc0070ac624840e886df0f09074600389210c6a42aa07bd03301ed073e0bd801e832b001c121844b0489063e003824282db0314537412587c2142402f85d88227371c00382d71d3103de42c846e80eb001c20f862307be03dca3f402194362b9455a85dd004101be7f78aac809f19340a2404d92ca05b2012c92111ca1f22000c3530ce619d40008025050e00bc0268007009e0844ac9404f800e013c1028e130d1e3832027c0071a021a3c67e404d800e39746f28ccf0d1e078a012c007000219b433a80250d1e1a4c3d0804d1ab2395c729804f1bca09b40888988809f) (q (ReplayFast.packedGroup 6 0x35c242817681ab037c13180d718022a3c24280c301ae146497f889710ae222c43780d501be291409e83d52782440c13082710725098e2ab80d70ca219cc547848507aa4c14445886f220604f63298a8c81bf037c33a838501aa030c06b813d121a55e40df89d1046f0d7c11b413d86a61d7439094e5027a155c98280e9111e226c2a2823ba392032a09ed2ed070a093409e80e903824a5a09ec1bf2af2276a06fd2ed151e0d4c06180d701aa19d409e871b0e2a1c0424295c9299625cc35e86c71522479c7508b4b01be157c7af413d870a155c4b687af151e14fc3a281c9260a22348078765292e1af45488ea123cd03561a980d701860d0c4b9833f01aa0e0c1c28a7303821c140d388cd0ca624cc54683cd09164f74a658a910d7a2d2c8f340d586a60d0c4b9833f027a2a3c06a81c106ce069a06ac55701ae030c982888f10ca121406a80e9034e431406540d58186035419f85570e4224345398177856a473a09ed2ed06a60d0c4b981c1034e2334075849d10d1035619f86510cea19cc2ab80d7148a2a3c24283d5260a222c43791b30dfe2a3406a8653034d030e06d875d030e030c09e866d019605dc11d833f0c56479a11dc35316ae18ac9078f1906ca0a54131417786a6032c5ab87b71f72294490781f7041629fa09ec353030e030c5ab87b7027a08ec06d875d02ee3ee403941778f6e09ac38780d70aae0a7c242930502ee223419f886b0ca6272c546869f25c610743108d07086d0a7e3158f2882ef155c98887570e8a1edc982888d201e1d9c31088c70d3d030e09e823b030e036c06b84bf15c62a5456885130aae4bfc19f87491116223441d886f201e1d9c310829f14a6030c0bb89f111c65682061c35306c20f5432893c7236614d45628337018a030c2d2429fadae05da09ec23b23c608ec07581870e1e25b409e890d07ba05dc075852902fa284c4fd93bd02620e844b0413d86a616140c3870f12da08ec30b8365027a0a7c3d082511cbd0a7e1288e74827b0d4c0c3870f12da036c3ae823b0c2e0d9409e8f13001a00640d5829f09b60d4c3ae833f23ce3ee209ec4970cf204f43d080b2827b193c2cd813d031d193e09e80488c2f03ac483459b8b6a193a2c2c23b01d6061c387896d08fa16140c48383121a06e4434867903563d9c11780c1031d16161a980db030e0c3c23e823b0e1e25b41b283dd09b7094413143dd81d647bc9de90e4861f0cfc54a426386361e840f6425186a6536211dc23b030e0f74128899a8477061c0e0823a830f2b947dd8ae5030e5b5c431418781ae036c1318a55030e2b942898a9706c20c3c2428aeb23c62b4a187cae521f64bfa131ca5501b62b942ab80d715d6478c569848507aa4c14329888b158e21bc9e082612205061e19f8a9681b7036c572818715cd08ee0dd89df0c562b8a0c3ca9316b629fc8b78a51030e434456c87b10ea2035c11d86e7087e032cb48856303ce2b0c26783af1c2d08ee56c813302de207c19e830e830f45bc5ad87b10a5205f49c38133019627ec19e820a81b70d4c06b81bf0382061c11d89e5134214a40be862b13e23614b6b8a990c2e57b44fd813301b6098c542423b86a607040df823b0f820f76315899c847737d438f89e0830f2bc457587b309aa13fc5638add0b4e136c35e8dbf1799035e11d80d7156e061c3158584830f08ec55c83dd1576061c06b8ab7156a08ec0e091e313250f761a9823b156e035c27f8ab30a1e4b4453b870509aa2abc2ac90ef149206d43d98a8b04be1b5431d8ab50c5e36fc29e86bd0dbe48fca1f847d07ba504206bc0d71579098e154903704c5035e55a823b037e275c11d80d715721e342cd85290d7e24c40d48e2281af1c841a980d70e062ad428a8ab715162aec9e688f3113619fc4b980d9037e2acc39381c113ae158435e899302fa506c26c968520464794100859f2a1919fe54593cd11ee224c55a942b13ae418c55981c1197a264c7108a2d28222aba1b3c8cd1245035e1a9878d156a1d740c387c9156e2a2c1b1833f037e01640f189d701ae0d9c1c3420b83ce082a2c2d42b13ad0d6e1a98c46830f2ad47958ab5030e0d6c53b8367957a1614099875d00b242345fb8ab3029e40321adc187157a2ad43ae83672256016459d8ab2830f2ad40c38ab30a4619fc53b81c113262a2cb6b833f2c0e0d7c524813302ce32fc06582a706b519fe1c18a330b3707044c9418795161b1c55a85151562514447488e70382224c44d899328924bfc8828aaf097e29dc1c1926281cb2b940df911513c5032e50e859b143607044c280e51446032c5048187142e4e5c50a862d9bee18b20c3c59b143607044c281bf145a2722065c0cb141a166c50d81c12cea2612065c59b14361ed41a9859b1436283c0728a23200a23dc44988f3113623c483a870b06c61d3c0e089850b16032c2a0854d143e145488286bd167628640c38cbd087e11f40ea87cc81cb28742cd8a1b0f6a0d4c2cd8a1b0c56287c28a80e509fe1354ae98a19142a4b445068705038243bc4c28a0f036a28248f1825f142e04cc240923f0d7a2fb2072cc750b3628843158a1f141a19fc3638a190a461af40728167207e2d2c50d817d0382261488a96d725ee24cc1e6467f8b36286c2ab8515220a23448079031141d0396510862b143e286c50580e5141a581c50740e586a6) (ReplayFast.packedGroup 6 0x12dc0028f5a83f3189403887bd06f20ecc37281f902de1b8c36a81e1001e3d1c31141f986fa07e431283790f7a0ecc13580032c2e091c18386ab199601f40418b1917e50c1e3de862507660de4b0b830683f314a43de862507661b941bc80032d7e032c0cb94731f2e07e46d7437d8f7a18941d986e306f201c4a3981e1001e3e3a183c7bd0c4a0ecc3728379097222e43de862507660de436a8f4709a50bce2ed953501950ab61a9888b20320bcc01082ac85e70d4c445901905e60ab615682f085e70d4c4ea87050a2a223c44d872b0bb6451435e87ef111a21ac0bc87c116b2478c25284ff038654140bb8aa30c421bf46f5850c85e30d4c55642e586a6458a156d00515110a7e04280d6852744540104203967a0c7a0facb510c320bcc11741b98826035a0c3c3530c4a14443de80b10a2a152c2a68541076e2cb437888cb0d7a18bc0d181a90356061c3a781b90dee07d455181772caa2a7a0fad5d3094a0d8c0ad81bf135a3e0c4bd8a5f13b106e61a980b10a2a481c467901923064f34a6f951713222d8c482418786a62a3c5488a890aa60bc4381854b0a821bdc0bacdad151903560a4814305ed02c606a8ad301622b940e081bf133e278c075817d20ee2ddc0db8a970a82151c2a680d700420d741568af3158e0dec44590192cd64dbc575410580421ecc71c8ebf0c76216206fd0a50041036e242872281ab035406f845f2a5a2b9406d802081bf037c57280db81b602c2072d17b0755037e57280d50162295406b8021090a144c579836901be4f1c299852d2701037e4378873111623d4982852f262d03561a98a9715ca0354578855701ca02c419f80df15060d7c0828af30f920e54101901311e223e431086bd20ea215c0ba858b01d2068c0d481ab03ea590448b8393012e0df20bac05915c904160588a9701be2a0c1af80d515e20cfc07283852dae267c065829b0635037e05880df15c903961a981051551037eb3a8fba81b703947dd40d595d60d4c5728a970c4a03543d98aa915e61d3c06f8add0aa6142c06d8ac702ea035c2d3848b06f61af45f4888b0b3e2a0c4378187227505d61a98aa9152e2bcc1b18ae521b206e456980d301d21204a24899f251e4e9c44540db86a62b9406a8aa90f66036a06fca9701aa1ecc579874f15ca18942b0829301ae037c328866b0cee19c43498ad302d205d41db8ac711422482149c35301aa1ecc5798aa915ca0b9456381b901d23eea0dcc55521b22b4c2408a9706c606e4445856d038207344f5899e83732a5c3a7901909d232841ca40df86a62a5c06a87b315e61d3c5548ae50a26037c563855509160dec5f4888b150621bc1bf8189030e06e414982910b2a07c41118168830f034c07d93c115a5037e1a98aa915ca036e33d8fba81ab18941d990ef01aa19ac3388a2506a62a5c5548af3179a0d8c0f1837f1f324b840ff40d586a643bc312851115ca1a8c23e8aa915e6035406b80db158e2c7c7dd40db86a62b942898a970e9e2aa42aa8be91fea2a0a06ac35315522b942528fba8187107c8f080d680db2dc4065402186a6036c06a80d718ea032c03680c30a32177406f8ae71f7229fc3a4941906be437c56c88db0042215c5a48a5081bf0d4c06d806d01ae032c63a829f01aa061c542833f01be155c1b28a431692070442a898d1126478c9828a7a830f036c03680c30196035c2ee8519053e437c46c889306f607040c38ac90c5a26820c3c35301ae01b406185190196177486f88db10ae236444980d506be0a7c19f80df0aae0e4c5a493052b52478c526406d86a6032c63a829f01b6035c15f8a75022a155c03681870bba473c2488485091626440bb927d0df901b61a9811501ae0a7c06d82bf0c56275463a8a75019606f44c891e302ee12141ea806d16ae0a741b285130f8a222c447883110ca0c1c1f882a710922a8c1d786530df90d9e573883f14fd0d8619f95ea86b7198c34c86ce863b0d4c18e8a7486673c641ce43198bba032a0c3c353030e2aa217cc6732ced0a7e06d80d516b20a7c19f8aec853f036c5ac80c30e420d6a138c8911685098e1a994e4822b0d4c55240db81b604545ac4021870a4bb40108a33159e59d44ef856907aa29fc1af82f912cd045613180db0229098e1a980db0ea203547f08271110a25cc5ac833d04c60e8a138c0db01ae2b6c2d484cf295a2b12131c2a91501036e1a9875d04c6036c38f8aa884c71ecc27f807304c64b4426a87b301aa035cae9829f091609c45518a7d067a1c140998dbf056b1af48dc429f84c64b4426a87b301aa1bf453c833d0e0a04cc3128dbf0c761af436f923f287e11f435142718f6609c419e85a709ca04ca138c3530a321c8487792d106ca13543d98a750e0a09c44b983190d9a189443a85e70a2220c443788d11e0a47dc4ea85db20ee4b0406993c102ed09c63d982710ca219b43338673144a05dc1cf83b284e30d4c9688a75075e18c40e186bd28d6179c46892fb1421098e1a980d721de4b4406a836514fe2944552870509fe135456185190f662b6412f81330c7618946df86bd0dbe3e6ca1f85e711a20ccc39440d581aa2a6454a87b309aa13fc54686911a0e3ad20bbc353154104f61a989d481ab2a4c54a835301aa0bc454440018d16000206ac3531512035406180df0706098c539813d08ee2a3a09ec7210aae))))) (q (q (q (ReplayFast.packedGroup 6 0x125c0594077826201da046c8fb04f201de64b8000809b13ec4a28dc0805f216424b401d805e00740658227009a04a403c806982fa0392026c0cb0bca01340c5812b005e032c03b822b044e007434d8575027201a40ae819680ef02340a2404d819600bc095818b009a051403b808d8bc61a6c1274077805e0074095812f03a90136017801d02560f0406585e5005e08cc06280cb044e00740978085009900be00e817d024600d406580010256062c0469279022201dc82993f7250e149c24f81b504061a3c2fa924d07fe10248ad8bb3005e1e7c5c38497234a12a2101c2d5024e0af20dad3f7093e176c3508287040d04460be80cb0002039403e80d702221a6c124820c834f177405841118222069c1504111824e044410f4123800204ac091869b0095048e2f280ca811b004c04c80e4803b0074537404b836a048a00ec12b01960074097869b0bc900760b6804b1be6032c113801d0bca02ec50388e101ca01ec026c0d7099a061a00ec16d0096032c11380bb02561a3c901804d0272248c23b80e901c606b44b084bd011a00748d082a8803b4d4c2d7858512123e0c00e408d8bea17a439b873107c62eca00ec321003a0e1a026c0cb044e02ec503816d009637cc095868f11c2032c113818b04be02349b1959711c216bc3478df3083206c401083870a96153430f8a310416080c39b859f092d012e095804b0d360132025c0cb044e02ec2f1804b11c2015c134ca0701c9013606582270176281c065818b044e051412788e10176097c046801504d21cdca0387370a5606c4010822f0a82153424b9675076e232c026838884d3238420c81b104163f0c2a387311cfa027a12fc07b01c9093e11c95f90271089e095818b068200fc2f18239028a1a6cafc91ee841b0af4087824e840f0ac4121820704b9082e09493bd006a02ec4b08a0710523cfa0f1c3eb0791062e0c5812a82470a840918252836b049c0908268834f043c1d8418b84861a540c58e290675062e065820d0561061e212825907ce0ac20a9c4a706b504ce1c0839907d60dd2078c4a501ad03969de8d6481b30b64197407587ae035a02cc20721d50006000818b13360164000818b1346266c4c7836300ea04cc0a9898101ca26542aa817d01e202c428a80d902b6266452084810ac2506c1b08997139e4364605838681e3263c000818b00ea04cc0a98981134605f419e83630a520d843de81e300060b7c3868c8d0a5e332c3d440e58002062c4d1898f06c601d407280b101e20d820a9d3d3031503c609987bd08f2190453780030eaa0ecc38681530a710396000818b00ea04cc4d1898f1336145406c93cd133223cc537889b240e1af484389bf07860d8432086050b3e24848a3907705de2ccc1c340758002062c4d1898f06c6266c07289990aa6061c2b180f101ae069c05893cd02b629bc478848506c2179c4cb921f0c8201d478a95390afa0104657854d139e05742c241a7844e0d82078c18b01e206d479940f18002062c4cd80e51332142c2a989a30e9e0d8c0588703279a056c53788f308fa43ac293889b0bb61c9c35e83610b2a18d432689bb228e41dc7c380f12d1e02fcaf295d527a9061e000818b1336263c07289990a16154c4d1874f06c6265453781a70a4e06d4058815b08fa12048758361132e176c0c390d920222d048a39077070e00eca468c8a836b243c1b041a78002062c4ca899b0a16154c4d1874f06c6035c520916d02b62fa40a780b1204a2632072c18b20c63cca000c3610316266c010898f036a266427f8b47134202c479981a70a2a03944ca820b00020d94a5888e72cee097a1b2c17d0162147c25b86bd2cfe3a845a581670a8206648a3879f06ed082e5a380e5132a02c427f89a10a3e12dc1b286bd2cfe2d2c3628db913122634065946d04150d9628a818b2962239cb08825f91361e1a0dac98f0316266c01085530a160d9426a92d121de1b5c4ca81b5131a2624058870504be04cc0828bed12ea265a1b2c98f0316266c01089a1034e3ccc3a4818b02fa18ac0589451276a23ac0a7885716ce4be4065967113110d86149899c85030a040c742a980420d843418361022a0d941c2829306c20e74267835d0196169436a826b055202c488a94552c0e04f441982bf0bce13fc4c18aa28b4b0a7426784a5222a04f417e80b1224620dc4188893119e188c2d293771c11188e058813d0a2e1ecc88282bf0d7a14fc3e2903b09ca478c30bc48102ed169614e8e091f9a1a9217ec5f50f6e2e2c38785251c221c4437582fd0b0e2eaa1b0c365070a0a4c2d29115069a185c3d980cb052a090c1b085348c2f524c06545a5a22a0cca1b2cdbd05272b8c5ac90c705260bea0a8c1510db50d4e1a98364804b0d4c01240f786a603da14ec3530539166e1a986a8817b0d4c05e458b86a6307a0b0c35302c116161a98f7e8a8b0d4c7b4453f86a6575a29ac3531f7114be1a98642872f0d4c1cb41b586a606d2296c35329a514361a9951689d30d4ca6f44e586a62c3226dc3531645134e1a98b5c899f0d4c53a44bf86a624ba25cc3531259125e1a987c8886f0d4c3e543dd86a61f321c3c353070d0eae1a98b5e87470d4c5b043a196e6032a1cfc53701950e564a2894a86fb1e8c3e343798a4a280a030d46d128a0182183c6b1060e1a9c4a186a2860f0d4c3b587c8800b) (ReplayFast.packedGroup 6 0x6fc4e987050aa6128c0758a8f094a00840e184d50d7a05d2252ca931522070438286c71bbe1da4a6583ad0c4211f42408a8d018a115a251c7051526037c83b8a8f0a8218bc01086c71bbe1da4a6583ad0c4211f42409537151912761c2849c89430a7c09c449f86060d4c1ae8a93037e274c0be81c1093b03a40db449b89aa0d8224cc3f700ea0ff21b0c3611ab62d62249c1c500ea035a247c0fb2275123617d83b909ad11de06b93f907f5119e12380a0887f01d423a40ff81fe59f2045c0ff0115105e07f9528882b03fc257417381fe05ca043c0ff010d03f607f80fc827703fc83e40018276000209bc137000104e609c800087c30f84000408181020002078c0f1000101ee03d8000853f0a7c00040c5818a0002209c4a300010d7e24e8000825b04b4000412f825e0002076c0ed000103a6074800081c7038c00040e781ce0002075c0eb0001037606e8000817702ec00040c18182000203cc079000101fe03f800085970b2c11e42e186be0b82208c4c923d1103e0d485848817387c0f6409384f6024a1b8c713147d050e1b881428813483c16a437d8f320df2203c5630d75101635884c086271adc189435b8a760d6a201c00f0b4510062aa855c87cb193450241c38c4a070a045c3e501150f3e1f283ce87ff0f942fe40d7882e035a1fec40f01ad0fee20880d687f3124c06b43f78932035a1f4c40101ad0f8e20180d687730ee406b43bd877a035a1f0c4a101ad0f6e20280d68103020406b43d987f6035a1ebc3f901ad0f362fa80d6879717ac06b43bf877e035a1ddc3bb01ad0f0e2f880d6878317b406b439987fe035a1c4c3fd01ad0e0620480d686ef102c06b4375880e035a03dc07b01ad01f603e80d68107020c06b42fb8a3e035a149c3db01ad091e1ec80d6838b149406b40939f5e3f8a028c051038a024cb68422baa42007a10cc4fd290d07e62bd961083ab163c11441438cb65b2a09ac32f0041041e1c38868814b0934065946d12a502162b1864d03a9016e4908877076d00b6b068f6f237a011c2dd8cb32a3a00b4a9f8f5f0a3e001400482e9014a0edc714810100b619742f68c0880b70edc312952500b6021448440a5814a3d7c01685bb0eaa1d443a9892112d617b41ee40a5808e16ec659843f1b7e0292016c0470b7632cc016960d076610fc31280a58ea20bea016d60d0b7646f40238cb31ebe147c0528009005a041c1db89210baa0e82083c6370c4a21641ee402d8012011c8de8f5f0b7632cc016951d020e1db40a1851f1f6e302417492b48203040409a8000828746f402385bb196654747af83f71f42050c0fc805b010a007a0fcce29001201da083c51f014a0edc3a889211f6e0f742528a6e814b1b9432e873e81431c6428440858142029482c402da37a418c02385bb19661f82004c03b020e00242dd91bd1966418c3f04009820e00ec0048f270b6e457c6598f83010a100c20381f9005a18941bb41f99b6e418c264876b0c360bda016c07d033612dc016817b0b7e091a089c1131b2d0026083803b0012418c1e5908b0455002608392b1043218dc324862521165a0c25b84d90a46021420181930702002475e81f907b90866083803b043208ae04285fa843300ec1e685830253182c36a4107852600ec1ba8107017604a410c915f00f608aa10cc03b0431041e083829300e10dd61498107007617ea149c625052629ba1b2c51d0da9041e01d932106ca0dd408343818dca34d21bbc77500123af2083c0011c52515c083437586ca0a147148f5f237a00ec2dd8cb3264201ecb0685312a3a242406e813686cb3d7c8de85bb00760d94537807b03c23e244b043659ebe46f401d85bb2642012453781e11f12046409b435b8a860014229420d8826035c1ad8365041a33521b2c3e707da334a1adc41301ae39b466b83e91ccd0cee83b813c865f000c0584321811a0e7a17ec589097624a2177c6fd091e0452004c00100122b1215fc491091a2b0a010cae715da0afc0e080010c5a0afc0df89e5038200045168ad51592155424082ef01ae00842898af5272e295cb3a8a852c8a2fa2177c2bf037e27940e091150001033611180cc83f321641bb4171828e05c439f90572c4105c62908170822f045c6dd40038c4a0bbc17e81f90f7a1b9c001948b019645940f5812f21650bf60fc862505de1b9c3de82fd0ac615cca4580cb013a49e48b242fd8f7a0bbc371849b0b2229ba177c7bd0c4a0eca0efc625167e077a16fc52701ad0b561358b5705fa0082154c0030a521cec36986eb0b1a18cc4d7428383b218fc0a242119cea0e4410841d38d2e093a066c145019a16342c38a2f052503360a28639028a063c319858d0b0e033430781d3050610dc2bd838524590a0e0a28633000218440e982830956178416f4283831e0b54177814503a616041548283178e00042868d030242398a177c145031e074c14782a91b5e032a16fcd75021e39d216ac58d0b0e160463e81450b1a161c51782fa855318e4962425f84460512127c01701950926272848114be06fc0bb422ba77a258210cc59f1f15006e00d8218844f14542878ad8817b02f4272421d87c208742178210841b39941f58e6c841725bc1ee947501ed080e20a80d683c7127c06b41d58ea20eda0dac25303c60af2098c2dd092d04ae1c88466824701c4a38818e8223)) (q (ReplayFast.packedGroup 6 0x4b9a00cc0c7017e151c0a59313195e136c26c401581fe2df400c80ff0ac619340b687550ea210141cd8f991e8e0054007814903a2101c26b80c506c215dc0019253198e05044bf8b45062a16f20e8c16d01fe3d1c0a48f990eaa1d4420280190d6616dc0e88ba30e3a2d142e8864d0b4505b6326816d088e0b467b7807082db446c07f816d0ac619346628173018a116c8f5842105a201220d0c5d31c9a0682168cf991fea08ba0b6c66f003203fc35e8413092a11e434d816d0162032c2f88f3118660a6c0bb416d88f203fc32682d1198e05b2168c5631f7a135a00cc0ff0d660b4400c86fb0a460d843a08412803303fc00c876b09ea16e45be864d02db4b9c038401985a213d435985630c9a131430d8e2b1e8e005400c800f02da16ac25685b9080e013c062822f0b4609ec2de416d8cde193437d8411099605b2168c64d0e6a1b9437185291e8e003c1e7816d82da101a07fc5630c9a001c042839b07660b1400786d501fe0e2416881e10c150e260e281e307b903fe00382c502921934160911b0766021407f83e103c60f7426d850907122e0c3a040ff8ac619341cd903d000e0b14007801505820b441e7863d018a03fc886874081ff3ff407f45f582ee0bc43cb839c8b7b022c1cf42d18daa003c00a82d10b5e1a12168c6d50b7a16ec065863d018a022c03585f105a2341416d8cac8be31774197c32f06c116f632685f30b7917b601f933c8613020c18445eb818200022a4c0e9026d065e6458196861301f400f416382fa115416f85492a4206640b1933d061201da2a4c17d08aa0b7c041807d02ae007a252c29f09490ede29e8549076d02ae0bf80aa8bcb059c83184170abe421c4628ef50be512961f084a48bc701d45d945e189222b3a2dfc24701ad1696326857a888b1114ab045a38d3e0d82079c67701e5164652881e714fd163e07581388b1b1e3424b4451828a11440c745858d4e0d822bec329011115d60129571194e21643578007092d027604e933c82af05740ab447396a211ca2aecf3f1a4d0e56ad885cd1fb6015c01c9361046635f43f68221072a17fa2adc0350302251404380ba86bf0d7c1b0453b867e0222295c6a106c1149e1e683608a4b078c32286a08a3f01d41fb92108a3b19147c3450f80ea54ba27ec3fd0012035a26cc945015504d6b2395590269065e20f843e81132a4c0cb808889ab03a49ec40278d4a009c1fe44cd81d212741c2917481130224549446b80ae022a0a1c46b028502264e984cd011107e617c81f8899b070434144c99e7e142404583d8894746f470a8f8288bb0d841e68498869b1a54ad8807084d709ac1b04197837e1a0a044c34d0d0602245399143032e02c42518a45069a1a0c0448a730302032c14a819f05be17747244197832e053c1a68683011229cc22e889515220604549819f05be45b41ff8a8d018a104c0004197869a065a22eca5d0d060224539834d01961174341808914e60604549834d2286065c0cf80b1029e0b7c2ee86c28983104c1b044af81e206e222ec45d152112ae078836089531c0c2aa963f213e053c23344a78cee0d82252c0c50001128e074868327b20224539434d80f201fc1a6812d00d10d36341829f00f201fc549808914e606041a6435781d603921a6c0cb069e039452280eb052a5a9c547430f8c8a0d82149c07900fe05f407480e484cb037407241758b6e0f3a055c2930a11022654981c106062a4c0448a91069a008413289d302ea2a6c05580b1094614a40be8987033e01fc03c80e482eb09944e9834d00422a4c0448a910aa605d41ab80b10e0a20bc915817d029e23642338893061e4c1454780eb01bd0d5e132842d13a50d3654991e7069a2a4c0be8357151a119c1bd888f113640ac06591c90161119e16f829f03310d5e1a68303018a126c326817d0946474c262841320560f721a6ca9301122a442858303029e06fc4e9834d0c9a031423386bd176a179c468888d220a32f4058847d06ae474c25144678c9a02142cf84a2869b02245488a8d029e2a4c8b6815f853e0b7c8da408986062a4c1a68561037e274c291906302fa2974a0d84a50162145438280890d7a441446c88930336057c7ce8467151a46e4a24837b08fa2a3c14f807507f5119e32680c523d6116c00f854b01c641da044c56102fa506c8318523096e1364b429037094e1d44042904501125584233805a894f165425144a58ac2418c37287e10c010d3654981750e5a06fc95689d282eb0c0c5498175069a0d8425280b12d8e18ac0108a9b0382128c9cf854114ba032c3f0855b00de2912252ca93038205d41a6852302fa0c0c25284a7093a291424fc303093d129e0108a930a2a143454d84a3224a49042a096cf0da912961b0834d15261454390817502fa0c0c2b084ff2836128c0d481ab0b2a007c35e80e300f2441409c88d908fa104c44992cd151910b6315836082eb2a4c0e0817506062a4c21681bf13a605f4294849d148a127e4fd80cb03ce0972216c1751522127c549850b06062a6c0df870b13a605f429484a3085a0084047847d00e6261c00e8136885b05d4146c00306c105d65488a930a160c0c05881c1037e274c0ba8a9b0156008425185950d7a0a34903847d11a2179ca3583ad06c2189407c9537085a2a32251c17d228e06c4074838682eb0d845498a910382) (q (ReplayFast.packedGroup 6 0x337c1758f6f29160042021d473195208f4166821b0daa33240eb86ed0466128c00840338c06170467a8597047a2f0424b8ef50f1a337c32f82cd117e22f44548843113e202c2ef834526b2086c191832b1992339c13b83ab09a614547c9403199de33341b08cf50d2633c430185c100560a6c14b85970bba00c420b845f0cc222f444f86270eba00cc24b92ed074500ce677823d0ec233cca398ca90ebe227c9ac860319ea00ac3db84bf09720454178888309ce169c383888b154612d437682cd0da900c6677860319ea08f4015842b0c5222bc45988b511321fa4423865f0f1a00cc16481d903ae0d243ae8761092e33cc3769473167a0f3c08a8ca919be33a401881bd02b100ce0ce823c80570d8404a83a1012a33040198043199200ac1428cef028e326c05a87e50fb615bc3ef8899047a047c3b08cf319ea1d7466681970e6633c4301825b0b1a197a04ac043199200ac0a38cf501b21a6c04a40d9828e326c01980b50fca1f6c0218cc900560a146778cf519da165c9ac8cf10d2602560ba81008067010c664802b050a33bc0a38c9b085610c40088ceb0b76011cab080f08057051c64d80710c8a025401582f7013e00cc79387f919d21f8c05a842f03a633aa015c0431992051c0388613193632d40158ccd047a3e9c673838b01b21fe43f987e310323e8c1528ca32bf2005a06cc147193600ac11e945301b233b467985cd0281051e0218cc9047a03147e4823319de32d412781970b4233c43018361012a051c3ae862711661fd47758ca902aa088c0198fa719ce24ec2744033996a0b2c04f80331e4e33a20aac04319923f246778ccd0466093c0cb8cf10c0632d42d081470eba189c45a8847012a173411e81d10daa0d24512838b013e3e9c6734147808633247e48cef047a00843b08233049e176c67a8cf30e6602c439288d911260d8434d8ceb0b5602542e680c5092e00940a3861d011214d419f85150dfa122ca24851f02ed051e11e87610bb633d4679873301621c9446885e706c21a6c67585ab10b207442c98d570daa0bdc370814f1e4e42240aa8ce8812b5ae40654043847a060c0cb8ced049e02546798043018a38a4677876106c200841d9802d0d2633a464c84ae8087060c0cb83a1042e060c0cb824f009216d43068c9b012a33cc666823d0ba6164c0d0804319520b6c36a832505725a64673404380860ba40a381650daa05c40b580b10a461b24010864d005a2c9a0d0c1e1047902560c18197049e080c67785b1030618340cb8ccd1c5251cc64d8ca9012a56743ef8f57074208f414385d31946355c0d0923a8407085c11e8621028a15cc17581e18afa337a0c1ccf1199a095410b823d03c2060c1c880e9073907866788255047a0e4415141d1996a08f416c82cb028233ca0d0c32919bd067600a872c832f0d843478cf4830f1a6c67a4183994633247df8cf082eb0a1c33295f90a5505a6afc83950201000e73a86951cde0a84001873300421d84739414b822a397c731849109121a3c061817682930b5c1f5840c8253105c34d8202815302a494f804882270f341fb849281733ea4239405b8b5e1ab200ac14906c2005402d864d018e03142bf80030ac618bc05c9253033a0c1c3a089e90a46044c926852a8227173c2e88508817300543268635078a3dbc02d85890251016e00a85630c9a02e400386350b3e016c7c383c5078e16ec2d680bf009e07d429540b9802a19340a580b9055e0f94210816902ea011c03840b982960d8400185630c5e1b5400a864d018a02c40c1852b017219a4335816d011217d419e82588173193400a81830a56031c05f80c50296158c1b0862f02d205d4a9b80b9245e1a1a05cc003016218bc36a949d02da022405c86b3198e51bc08940b982ea146405c833d030d060e1b085ab00063b540a5416d890e17820a1cacf028629fa0a5c3610006158c0b683c3033a2484337814b0b26052435780c5018e1d0416f89e9033e0e64284416d802a19340b6852b0292522c2b9827b00d905b62b183610c5e0054326852b0d4e052c0b48687245e54e420f83bd0776355c2c982fd030645440cb414b86c200542b1864d0df20ee48c84149802a193416882ae802b005435e80cb06c2078c2098495000602c47988acf038205da092c29914a1028616f8523079d0056050801504663dbc31e4015802a0d9205cc11515460bc42a991530e062404947814f073a0d748a886068143158c326804f024a0edc05c80a10032005423e81e12b5e3dbc32380c50daa032c2f8814905360d8408a8aa300063fdc0584149857a39dc1678e3c824b19342b940ffa79a0222050c0ff0a46028207fc64d01fe2c9c223804881ff19342b18ea5288a013a050c7410c9a0314024401983c60d8200ac5630c9a00541cd848d01fe00647a381490cde1d5488d85630c3600540f183f90d66193405081250e2614e41238b44824b16a432684c50ac61bec92985ab0d02168a050c0150141006600a801901430b7c3a083e0803303fc3b5801503c60064050864d00e102860e8814b02da03fc2dc801503c60f8435985630c9a10f421084230b26091c02480a10e5e1ccc0d08509040604941618039010d02861ee8cc701424af426b894505d9074607f85630c9a02e4a22416d8ac619342a1800508b5052e07f876b002a078c00cc0192236) (ReplayFast.packedGroup 6 0x406076800500e2063c7e4827d02010556020803b031e09e408040ef81de0884148414d8b6616b4295414184fe0512098c2ff06021adc16241278622027a08fc14507a2063a078c17d0e810236046818e81db003c1f483e3017b0014127409d867e162a047c0bd09ca04545678a510f2a2ba2007c005001e023c0788144811f003c0028041031d003e08f8005011e003c201822f0b0217ccab0408f823e001404780410076027435683211e6a01c204ec08f0076010408f80050be601c403b8415269a03b479a408f823e023c00280f1003e17cc04e80712ac2452c09785810b0616dc1cf822f03de0b1c17f411f801a03c4002811f017601c208fc0f1023d023e02280f1011e047e00285f30139023e002811f2886023a08fc04501e20446002807081e316cc222409d80e20514020809c8147028c052c05301f9023e097824e810b1d040004059822a12140bb404787ee0d82002c0051edd00b614d833f04850016002817d000e46f40b385bb008e558417d819a800b001c2dd80472ac200b402c8021010a04f408a85170e8202941b880050e021c3c28682f1011e11f40394005800e01648de86ed000a011c2dd956105f61d0439f80a707020fa450380bb000102960168021237a1bb42dd80472ac20bec00280a50e26062405340a5873a032c267859b28da3f3c6f182f108120942042c741000e00b402c85bb008e46f4ab081cb06c20f3452782d51602032c16a80f100420c7480a88f3100a01cc04281bf1f9e2942042c31d13be02f44e68113052a084a039c54901d202ec9de813900f6007a02cc741000e46f42dd80472ac20bec01680050196022402c857b092e03c403980670dfa02141ce80e9070a19d497589c5046a08cc0b4852a810b133c08a80cb049a0dac05281e728da1e846ff8e051bc61204130817701d6353a033c08900420cfc12c8243052a019a039c1890e36098c1b740678042022419f833301d24bb41c28675048a08dc1a8846114f5016601080890e9202c417d80b500e607342ab833f00b231d40c4834f05e20444274815b08fa09241b08b8d0bc501660658085181a4be4728835d05e201640334085819651b42cd8e0880cf04f41788839099d01861e08592800f02540628007010a011c04a85070222031400280e5003e03a40d4830f009208c44dc84430abe0004984852a800f001c04a80c5008e001403084fb00ce0446009826480cf02540628067010b038c260813680cf00140238007012a0314033806109f6039400f80e90352021432282510b4a3942042c0492b9618644dc858708863f4429540618196044408f80dd01d2018400f9287056e0e1c18e80d9010a008419981e704ba381c1b087610c8a380a06cd47305d64542033c007012a031402385bb000a0de406c8111023e0374503801f00ce1bb43738db0823f04dc03b855d07c1019e08f8005018a011c2dd83790222142407280e92b96012439f80a70c8a172c03383ce823f001406280470b760de408885870c7201241128a0717660d5c4bf80a682233cfc071807681b303142838a370e1e1c4c31c8571009214bc172928701c60ea2053c73f07ae142204ac741000f011c2dd80050142036400380a707720f8c14f807d023e51cc0ae8193012a32bc264842307ca116431c82e3146e2164088853e823f001c053807d07020a7c1f1811f1c5232bc0bd902b0b76011c050800502f613241b0852b0b9e16ec02380a10d4e00943ce84970c0a3ff48d2411f800e029c1c0829f07c603642dd8047014200141b086450a3a11648e9842108460c240a6817b05760bac26485930c0a34d442c85cf092e1a72053c5bb008e4ab41e74031857a1d8473b400786c216ec023800718e20f3a003c031008e16ec05081e3000e1a3c08f400783c6001c01880470c8a03642dd80050a4a0f2c1e680a723a608cc4f485751fa1029e2dd80051f62153c024810108423ea413e81310087289430240078062011c2dd8c71079e001c29283cb079a0092003c0470c8a078c7c382330b7602843cc868f0c2a049c2df8405000e329a018c0470c8a16ec053854d006231c41e781e300861a9c2ec81268087011c2dd86a3088e078c24a804917220f3c05196d3008617949c5801e824f1534023864501b216ec05080050c2a0df473d945b0eb6053475086b5079e078c0558caf1f0d029e023864501b216ec05080a70d46049c02489e9033d049e1198b510201029e02386450b760284002844703c601241e780a7008608aa08fd4dd01ad00be51b802e81b3110c227844d0abe158c1b080d90aa21504024811f261214ac5a89076823f012401085bb008e0f3c04483ad0b8a040419f8b51154614942ed83cd016214b48ae40d98b76011c1e784a4816b14d403940958b76011c05081570b76011c050801f02fe067c18489b3079d010e02385bb014205fc78d403386aa3362018c0c508261472008c011006233ac0c3836080633334093802a80230044666802b024e33aa008c02b049e0044714962e8023093c67680cb16e600ac666829b052e33bc1b08597047a33d43498cf10b8200c40f183f70022230c45988b511523d3c42385df06920b247b78ce9074a2ce464d82332916332467981c70d8100462e08cef0b2e08f43ae87610ebe33cca398ca900661c842ef88a5114e3d5c44f93590086)))) (q (q (ReplayFast.packedGroup 6 0x440558e50801b015400680cb003201ac00980110156112c0f980c7017e0084109809d19ba335c01981a6813b015400680c70196004400980190042084c05581f3089203b423e846b2bca0274088808900da08cc00e90770e5a0cfc2a688c503e20e748cd829d1a99027605581ed013a0222109c0cb00d602ac23e85db0232024429d81ec813b008404e872d067e177446281f1041710b40584203838229420f9c74100a9050e0f881c115d2050c52841f1873a162c08a8aa302ee4d9c178406780ce0d82021c04306c1000e00183608297052c1b04135826a0d820f3d0ef06c1078e2048360825304a41b0411382260d82079c0f306c1078677c836083bf143c1b04027804e0d820edc51f06c1075e1e1836083a70d341b041d189320d820e7c4af06c10736a4e836083970be41b041c783be0d820e1c28306c1054e0a98360834313fc1b04105820a0d8206fc0df06c1067e0e18360833b12c41b041978af20d820cac67d06c1064e6358360830f31e41b041858c4a0d820c1c62f06c105feb47836082eb52641b041739eee0d820b8d21f06c105ae517836082d328a41b0416793ee0d820b2d2d106c1056e71c836082b346241b041559e2a0d820a4d03506c104ee3db8360823f1ecc1b041198d360d8208bc69906c10446349836082031a3c1b040f78d160d82073c67506c103563398360814f19ac1b040a38cd20d82037c67106c1016e2f7836080831a541b0401180aa01041b081e300d60042019c529177e00cc397824f16e6522c36e822a808300340208021018e01541b081e308d6022c07a805b0d361a4c147823300d9016e00680c7017e13147c540418032010404480cd001a031c02a813b08d601b402d83610bde1a6c17a806e80b7176c032847d00aa0ffc182849501220a6c06a40418082003406380550466006409d846b051e4cfc1b0869305521d8c05885dd021e39e2020c00d018e0154029808b0031003602a800d0c96029c1b081e300b6032c05180710092076c13c804116e5028e02a836103c6003432580cb00d61254053807103b216e400a802101560124051803281570a5c14d839c814f03b4006864b212e023402a40a18de20052046d0770e8100360658019001a004e24a8360801b015403587410142008404680ed08fa05cc322909720ee003431591a10162177404881c114a2466453f400d80d61d040be80ab0026003404580a6815701ac3a0817d014a029e788802108fa02c424b85dd01660242050c08d01da19342b1845b1f520122046c0ed011a193400a863d09e2425c9b686e70dbe38ac05083dd070a03da050c0ed011a19342b191eb212e00541d38111009102360768055011a029c03b80ab06ee1a6c05080e6814f03ec08c808d01da015421581010d5a0654073817304f2029c1bb8daf172a045a08cc57100aa1d040808385228e0a042a682dc811b0154080808d032a01c4322811f02e6020c97c8a010231047e97680fb023310dc055408381061d02080c0ed00aa04041b08645212e0124110872d022200e43a085c304fa451a088ca011f150406076805503ae1d0418790970092280483b40fd840e032a073c43707ba0054373863c813b083c04e8d7681ab0cfc0f640c5801a03f2057cf3f011502ae0558d5f020634b2055c11b021e344a053ce6b02363512050d2ed02e502460bb811504e24c02046c08d073d021e29d8020810b198c3d0814908690156260805480c7014c06e9287003d0186187804c80bf0b7c14f83fa80ab0c3c062804d8222115a022c3df01ce11d2020c0530115009602a805e803703b400280cb0036009401d81550a6d0096076801b0a56032c00280250082175c0228b8501190116065801b004a01040f980ed029a01141ba80a11a4d0116076801b029a032c0128589000a01040f880450baa07cc2eb8509009a063c06a801f0176017e0be8086809b001406a8d88808b001425e84b71b12047a020c00516e1009600d80cb000a2dc41b080ed029a00140668593003614ac3228f832ac20bec01285030e2e4d7c06b402581da006c2958645004a05347c1956105f6001406685930976032c28483d9002d0096076814d1f06558417d8005019a164c25d801b0a0a141c02f8d8f01ae0c5c2ad8185031e04643d5401b819603b40a68005019a0104022802525623e0c25b80610036164c04f8063009a4594110936b0289018e25b8fd08037001400d801080c30104076814d004a55840ab4025808a032c076814d000a009476a83ff0b9a3be43228071018a00be0b696bc804b00142288221008a010406580ed029a03341ed838107ae01840ab85f70b26191403886a3018a110422780250e8227a4284854f005e1abc2cf40618a0212f425d801f0b2607cc03183cb1b5e09f41054045808203b40a68005019a011425b84bb079e0182022c005019603b40a68041008a02bc0488daf0e6608e40668a3708a208840538741018a0212053c37902020f3c05581cf014d04062af965903390246076814d0082011400280cd146e1144110837907024c2425b80910b2617a42ae8f3f039e3cba048c55f096e162436c85f901223a842ae40af800a114413b8c0c808b0104076814d2ac2149a020c0cb01da05340028041007601140aa8071020236bc34a820b0e6602ba0abc3cb06c1027e35786b7013d) (q (ReplayFast.packedGroup 6 0x8c0c6804d02ee005420e800905e21c2c4da839d01d2022419d804f0a1a1d3c0d188f112264a3a004c003022a013400a817700461bf42aa8009015a10b405885152892222c446886f10d63c7c1d68055004e0a7c02f813907a6520a02ac003004601340bb86fd022a10b405885152892223c44d8031099e08ec255404d804600c40be80eb006600bc14982e48047000c08a813d0a2e00c426786fd004611f41af84ab259a05dc445841d00860f54418886f20321194328804f05e2078c26680b106a609bc1ce40238006045409e8517001202b437e80310046009c0bb80eb006600bc9de803501e6041a013c37b111e2194446886b111621bc2458555083a010c8e8843b01a61944310813903fa14aa011c003022a04f428b86fd0aaa00240568031099e008c0bb8015083a5124446888f10d6226c21d8621009a02c41568027228a0bec29f404d80060a340f1852702c2194429540278006045401186fd027a145c0bb94490aaa00c42678027055a0082011c00901d600cc21f93bd006a01ec0114027800600c426787050dfa04542aa8009015a05dc00a841d289248f491f888b111a176c437886b087210ec1d68761003a009a004c003009a1b5401886fd00aa000409b80d30012008402c826b00b603ac0bb405b8006045437e8043053e151202cc115099e02c438295c901d60052004c003030a00240a84055800604540268031099e1bf41af84ab02ee0f54289837b0086222c44780d32032226c432807700ca032455180590042068402a40598daa46ac058826b00a9013e8028088809b000c065804d02ee00c426786fd022a013c25583d50a260dec021888b111e034c43790191136219403b91d12392019432880b101922a8c376852102ce0156044900505e1013e0268115002a00c409b8549053a3f2c6ff404d86be03ac09b404381364f02018c031016202240c4804305e213541ce811500061bf42aa8901002a122c07581b10a9611f421f40438006062437e9611093a59dc0b283830396045432880f7020208c420081b702ee075402480d32bca001406d81ce8063000c37e8115011206240f182f100620dec445886f2032010c0bb835f2bba03ac01984e9026e4ef4b3580350dd1010e00186fd166e4f044ab839c80670d7c2c740318006078c178828d095600cc089813902ee058407480308067000c178807b01020d5c039817702c200c632d839c802b000c00a402f81d6037a016c9cd272e279a015c1c508b9006629381ce802f394470482050055005630b86fc80271b5413081b50e5a0cf408f81770cb60bc2006c3670229002e19f8020800700340018060800f002c062400380aa1d04003800d00060c3c063801302fe3032009c0bf002a01540098007094e05b400b830902f601f406380e4800f005402a800702da005c05f80c70e82029403e830902f60392003c017002a0034001830f0b0a004c003802100aa0784051839701963f6c0558741040e01b47258529000a2f3c018876103a20f9c7344017800602f400a830f0006003402a820d037205b424881cd024a045200ac00d0006015400a824f000a33ac090820c802b00540068055061e000c2c28741017e031c50380130f42001c24b80170a52004c0018007001a07ac1c3800506b631bc7b98b831f7a033c58e4017801a0c3c0098015017e031c50382890282001412081b0802b01541878741018e3034009800d03d6001412091468027000c006830f0a5500460dd89de8007176c003800d00aa004402d8527019601ac3a085290026000c248816d0a6a05a40f68253066a01048c980ae802701540358007004202ac14d817102da0242008c007004202242ed800d00aa02c40658741005a04542ab8515002215b4446888f201e226c84890df0daa133ca468013015601840638caf16520dfc0f785c90e2e061cb5e401380aa022400380210162032c01685db022a145400885570ada223c44d90df099e003473a81012cee125a008c11500aa1d040be8007001a1224248817702ae077c03a82df02e2030c24b84e9263a02ac61c814b08160c4c284400780aa004400380ab0195001e24d828d001a193402680bf002a320c003852b014e01bc5128043124216540fa81c2800f0044006864d009a0a34058849b002a158c02a8013000e08cc120874106b60f140aa80cb20c609d4021829b044e37640ab8059022a2a8c178808906ba154c9d14013801a193400c80148023003432680150022004c00b801984be006402187f71241006600680550b9a055c0f0802f0195005e0098011001a193402680bf002a320c2b18007046609042d7835b08a6071c13a83b70202289406c85cd003e03d4147401380220034326804d09360054641856300aa004c00382410e820d6c22983c502aa418c4f48275076e289459e85c90b9a055c18f816d0285004e326822900aa0034326804d002202fc2b184dd01961d04050804f09360a342c384211daa3eac27482df0702477c9bb838719a10046006864d0b0a14ac24d801500aa032c00881cd014e01bc512804312420edc1e281d903860eec049816d16e9004602a800d0c9a013406587410a5600440f580150c9a158c006800704820554af29076802300540068055041a025400b400d80aa032c00880ab003200342f8801302323922009c0cb00aa) (ReplayFast.packedGroup 6 0x47c08c8021000214ec00e402380120e341c781ed076a04640da40198ca2006a009c00300262b0c574801901a6002407580dd01d2038c5678a51083a0da432d813511e623d43f78873102a11a423693c108fa13bc27080230182007c94380030032038c06e8013003e06bc0048ae901d229441b480eb159e196c09a88f30fde23d440a80d3158621cc9e0841d08d211f423684ef09c2008c96283d3106a23c42f380270052103c4848ad908ee156426381c5075a02c40e785db249d00a60018009002600640748ae914a20da40758acf0cb604d447980d3158623d443993c1083a11b41e984ef035e038c06e801f097a1fbc40a846908fa138401181ad258a1b54014802d08ee0b7c0b7402d80060bec5d983fb01ae17242d6800509a23c9c293847f024e2372014c46713be022419e822c804f12f4574814f08ce103c8a8881f054e2b645b282fb062229fa011c0eb159e2ba40748a510cb60da407180dd01a60004032829f0102277c0658063003e0a541398191042e053c20785308033004c5748003002600242b58ac312821bbc0118acf083a00649ec808914fe401438588f111e623d447b88650fde20d4439802708fa12ac8bc83d523a2194432b802d00620194097829313be05e428d958f16ca1f4c0c882ab17a600a402840318006006400493d914fe022480288f111ee23cc43288350ad61c2c01384ab11ea21cc5618023159e107423e917923a2194432b802d11f2215c3a786ef277a01dc060801b01763e2c00f85410346432c1598ad90daa23144ef81792b1e0e4c0f2853513161bcc593402d800612ac23e907501121d3c00493d914fe008c56786ef158600b403b80c1003602ec7c585410346432c1708ad90daa23144ef81790a36563c98d90d7102d00b61ea847d14fe1c2c2b58065025e0a4c4ef81790a36563c3e990d50fb20e44237402780064f6453f8023159e2b0c00481390526277c0bc802727f60f5428d87d308e20e446174027827204dc01a80728033000c0118acf0dde2b0c528802700421d1c9cc801880470d7c0198137006a242c01181b10a960112013c28d0162032c00c85190bba548c0444019895604dc09c8035017601ec1344015acc204d2009c0030026139400180270026006455f8acb02fa00540db808906ba1d3c01684d51d0e292a016c00300262b2c013817d01121d3c83b81a30a8200542898019157e121400482e514f20a4c8028be9027223c4ae980ed20ea231417086d4804f000c0098019157e2b2c00480d301ba03a40718a4b06d2196c09a88f511ee21cc44984e502fa009c1008467090a1bfa013c0032ba64c140af401981d60d7c0098137027200d400c40239216039200cc003004e1392009c0130aaa002400c80e927b202240118ad7005a29ec3a7848b0a262fa2011c0e9277a0d7c01984a7026e00d487240198012008c00c835f01d600cc9de803500620dec44581bf2032009c58089cd21ca0da43288134806303ac1af843f0a96109c7c540198046004c0048a4d15ae0da400c802d0132038c01889db02fa119c0a7803d0402007c566815d0daa21e4254832f004100c60df8008805b002400a8f288033004c56b8009149a0da4011855509160dec445883b203204d4328802d01122404058828d0042006419f82170b8d00b6001848b00120da42aa92c5037e276c018802d14f500c60449143120202c2011c0130aaa002401180eb01c6293449c893715ae0da40188303011206243a7804d0916144c1bd928f1202222c44687010e0e1c24058883b2032403c14681350042195419f94b12a9618842ce80491146085cae58827066e0cc42c381a512fe57cc4be86d11599013600484ab00020a7c79440318026008c0758ad7001229341b48a7b005a12ac000829f016d00b638585550916144c94780888047000c009813706be12ac56b802314f60b94385817d011d008e09b835f149a12ac1bd888b2032223c432851300ee019423e93bd0aaa02240c49221120206c427680b10a82151c2a680c907e60fc40688acd0bb60eb42908a4f13f24e4200cd4c914f602240c4833f0362068c0f440138012004c016801901a6008c03b8065026e12ac289837b111e2194a7f848121aa222c80c801300124f6404493db00624f3458040318b32034c09b84ab06f62234807800901620a340108749067e52c4aa586bd0c4210cc02482d3085209dc1a5812a804700240098023005b06fc0164023883a155424080ad0012004c00c80d3004612ac1bd888d10d610ec310888b1076144c09793d901124f6c06080bb1f16068c02a8021051a167c05886bd24e248fa011c023027206fc01a80730059006600984810012010c25581bf005a03a46ae83910761004e24085550026034c02184ab053e000405680310ada138428a9159016221c400c886b172d00c602184810aaa222c446886f10d6456478f83d3075a017a009c481083a117c2aa8009002a144c1bd804307aa222c446888f107621bc80c886b11361194011804d1e3e10ec1d683af0c4200c4097817d20ee06dc04481a306ba0154010828d0b3e144405886bd02324f348828ae1150e418c1bf801314b101563a4833f1f260cdc185809705cd0136056803180ee01fc013c07900d1008e2898137015a009a00ac4ab0941002600180310dfa133c08a85670aaa))) (q (ReplayFast.packedGroup 6 0x13f40109015019623e442b85352c690016001801d002a29fc0068011158600040078483159e01d4005815900120a6412680070a4e075c0ab80cb0b26164425d817d0a12469400280170daa56c43004005800600745618001001e120c5678075001605640eb81570b26004425d800d02fa14241fd8005013d005e06580b10bb601946c682151696201c11388d721bd0056001800d002200745618001001e120c5678075001605640c0801503ae055c51896050b250056001800b003a2b0c000800f09062b3c008800d002601d400384fd092e02d2009c003030201d414685270056124c3899057007625f4a9389148023007400082df0021003e0018013003a003c5678075001605640008009053209340038e751862125c3a082df02fa13f428481d702ae28c406581f70b2237a2009c01d001e2b3c03a800b038a149c0158493007600241268001053200740058c31019600942848c6f0e2616446ff400f8006002400e800715d20da4561800f0001002e0018009003a001c57483691586000423e800b008e2b3c007c65b27ca13b400a400b80021d04001800b0002105c23e80b1001e05f405885290012093400386d51e2240acb1e81dd006e0e1c3898b34801f000c294801d000e2ba414680210e8e2b0c200800906d2000414c83430726213c42888532032403c43290150f22408453f84e309da1af41799056801700740038ae90a32002c56c80ff0006002400e800715d20da456188f3113603b40068523240e1af45938b4b00424fac36a400b8016000c00e800715d22b0c0048369021a0ebc2ac847d128224fc0008299279a0dcc09a85330e9a1d2c32c800f1f360fbc43d878b10d9003e07686cb0d9a228c42583470791002e001801d158600044798865001d0026004801d14a100260018001003a001c5748741011205f41b18009004214d400580130336007c18d8257023a040c00b821f02c613aa00fc11b047d005e00182a104ae105c08180fb043d004e2948523016244ac56c400b80061d040be8455267a00d401e804b0212066407d841705bd002600180010e8205f422a800912b24cf2004c003003a001c574800101120d8c14680b1230623cc432874102fa11540c280090462006c561800b0daa418c0b18ad9001f0fd4065400b81121d041ac86f5067a046c0878ad90496148c2b08b3309ad002600181450bda0122003c00d0416000c0048089001a05f400580010e42003c1c1816503f259dcb0881b71fd200840888007014a4cf419f85c4801f000c0058001001e005c15f84170382004c08f8210802f000c007800901120d4c0058001002e06840cf8183044e1af42a8801f15862b3c53f8a5115b215a420e9105053212cc46790fd10620cb4a2a80ca803f002c00ec1c10001005e00580010382002c004808900420cfc00682df02fa29fc24f8a50801f0024044800d02fa002c00080d501be003c16f804700ea076c05c853d0a86152c0c189ed0a12451c010879f067e13dc101400f800602240058001057e003c0e0801380420224006817d00160d9c53f86d50e0a25a4b44400f8016047c0cf818302b6041435e85510e021c5436a82c1247e0cf468a81fe801b1d04000400b8006078c058800105de1bf408a800b099e1c1400682b5033d003600080210e82000c007800b099e078c05881150a2a1bf4000800905de4b3444588310aaa159c1ce808905be00341a9804700ea035406f81db0172150c20d80cb28da0a74133945518320cb2007c0030016133c0f180b1022a145437e800105de4b34447889b23561b5444685e7037a3c8409e92ad15450036001800b099e078c05881150a2a1bf4000800905de4b34382888b10de20c42c5817722b213bc14e83530619002e00186fd0002002417781e30162045428a92cd111621bc0b281f90b1605dc93b86512ced0026004813b0162079c01080e7070a002c36a81c902ea1ebc380808924c20032005c001001e03c4005400f80060e1497680090002039c2a681ab03521ebc27c85030e2a1c6400d819502d64cf401a803f007a04a406681310a5616ac2c9400b870a06ca004c14902e60e148d140018052000c0448013005e0004004813b023e008419f800b0f361e8400e800f024604b402980dd035a00e40cb80a9003e12f42a78565002e0a7c9c582010a46558407040178002003c0968013023e0024005838300ce032a007c00300020224009811f0012008419f801d026e046408b834100e24c84007806909e61392007c05701f9002e001800100164b1401a841880170004009800b0072018c20c400b80e2063c30980f716da133411740018112003c25580010026002400b811f0016007200bc013001e12ac09c802303ae055c01380170195009e02e81fb050e217c47295808047003c05e81ce801f008c013802d084a000c007402d8006009c011802d001f003c2d685eb2ac100b60048391002639ac08f8086804f002401383910c12000c0078005027217ac1cf9561050e0532013c023004e0f2415e8253001e0fb415040278012009c331820f0412003c1f68210804f00241c78023002604ec0588319098610d400787a10002062c295402380260eb40118027005a02140a9813301f2180c09f82b107d6051c136402d804e0eb400483910c11009e013802981660022013c0090026) (q (ReplayFast.packedGroup 5 0x3c0bb8009099e1c2c20e800b0ad604542aa8011011240141b688f111ea06f4947887309be138443f91590346034c19d4009800a001c004839d09d2000c003800505e2003c0bb865b0dfa00049f28903022900260018005069e0624007800b0012000408a8417010600345d0816305be06648a18aa30daa053c8a980b0801f00043a0808900060014007839d0016002402386fd022a0dec4478865111a403c2f3888b20321554289800705e2000480292211202133c27680b105e60a345c180210d7a3fc47cd80ed0e5a2d3c551400f8006002c0048047000a1bf408a837b1116406441d800705e2129c007828d0a5200843a3817d011203ec8028219099e0dfc24794252692064c23d81a3054e085c636872d0671003e0588003000e001417887030016002402386fd022a0dec447889b1bb6032a005c003000a0bbc00040098006001c00282f10dfa0004004839d001605dc2c5865b2afe222c08a816128920a3428a80b08017000c0028009073a003400382f10dfa000408a800b06f6144c445888d111e40642f3900f10ca003c14680212992133c044922109da0bcc5c186bd1fe23e6c39686ed1545003e0018005022a1bf42aa8009073a001c00782f08017000c00286fd022a1554004839d000e0bc4005800f81622404044400b8006001408a86fd001a05f403a815900164b34445901905be00241ce800705e20a3400980212992133a005c075000a045428a850b01622a8c01583bf1ed500260028009001605dc03a819c8017000c00286fd083a001c178856b0002002c47888f511ee21cc44981150aaa512404484df09c21d3c43f91590346034c046400b801a0014003800f11160054328800a802b000c17886fd2c4e00463a78088801f001408a800705e232f40448aa3200a2e84267400b800a001c178800b009e133a005c88d00360dfc0778089000621bc00286fd022a155420e800d00120b7c00382f10ad600043a7800b01a645641e984e109da118c1fd83fd251e068c18492c5064e4d6c0e9821c80170dfc89d8f0d03460c244408ceb17e2042c61740098006001437e811506f6222c4379019001605dc20e93c700320022005c007000a0bc4253808901f64014950837f099d002600180050dfa04541bd888b20320004006800705e2010c00480d31546022480284cf16f244ec2a08b4c80130a2cb274005801e032c0018001000a0afc0058009053239d4000806b049a01040808cd51ce24d541a093030116014c6ae400f8006032c0058001000a0afc00e82591d6e17c429a40058006002c004801d000e2ba41b48ac30002003c2418acf00ea004400a8a7f000a) (ReplayFast.packedGroup 0 0x3000a1bf400382f10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36787 : (runProg 6 (evenMask 217) (s36787,get4 s36787 0) p36787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h28 h56 h64 h78 h79 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5042 u112 112),Z992,Z992⟩,⟨Z1875,Z6202,Z1875,Z1875⟩,⟨Z2681,(R (R Z7526 u28 28) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨Z1190,(R (R (R Z5134 u14 14) u56 56) u78 78),Z1190,Z1190⟩,⟨Z2051,(R Z6650 u64 64),Z2051,Z2051⟩,⟨Z2834,(R (R Z7690 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z354,Z4016,Z354,Z354⟩,⟨(R Z1359 u92 92),(R Z5353 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2234 107),(R Z6855 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2999⟩,⟨⟨(R u107 Z548 107),(R (R Z4733 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1616,(R (R Z5577 u56 56) u112 112),Z1616,Z1616⟩,⟨(R u113 Z2507 113),(R (R Z7205 u28 28) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3205⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨Z1071,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1071,Z1071⟩,⟨(R u109 Z1924 109),(R Z6398 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,(R (R Z7578 u28 28) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5150 u14 14) u78 78),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2088,(R Z6736 u88 88),Z2088,Z2088⟩,⟨(R Z2889 u88 88),(R (R Z7739 u28 28) u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1411 u92 92),(R (R Z5426 u22 22) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),Z6969,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3052⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4766 u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5792 u56 56),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2529 49),Z7263,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,(R (R Z5102 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨Z2774,(R (R (R Z7643 u28 28) u88 88) u92 92),Z2774,Z2774⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5166 u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2172,(R (R Z6796 u28 28) u92 92),Z2172,Z2172⟩,⟨Z2950,(R (R Z7761 u28 28) u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1526,(R (R Z5503 u22 22) u56 56),Z1526,Z1526⟩,⟨(R u109 Z2317 109),(R Z7008 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u16 Z797 16),(R Z4879 u56 56),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1772,(R (R Z5989 u28 28) u92 92),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7442,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z5118 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2006,Z6582,Z2006,Z2006⟩,⟨(R Z2810 u56 56),(R Z7664 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z330,Z3873,Z330,Z330⟩,⟨(R Z1330 u28 28),(R (R Z5182 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2212 43),Z6834,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2982,(R Z7786 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z495,(R Z4404 u112 112),Z495,Z495⟩,⟨Z1574,Z5548,Z1574,Z1574⟩,⟨(R u109 Z2361 109),(R (R Z7118 u28 28) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3176⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R Z4917 u14 14) u56 56) u78 78),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u107 Z1830 107),Z6094,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2650 u56 56),Z7492,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R (R Z5074 u14 14) u78 78) u84 84),Z999,Z999⟩,⟨Z1879,Z6326,Z1879,Z1879⟩,⟨(R u49 Z2699 49),(R (R (R Z7530 u28 28) u64 64) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z1194,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z2058,Z6674,Z2058,Z2058⟩,⟨Z2867,(R (R Z7694 u28 28) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z358 16),Z4068,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1382 u28 28),(R (R Z5370 u84 84) u93 93),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6883 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R Z4754 u14 14) u78 78),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1625,Z5585,Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R Z5090 u14 14) u22 22) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1939,(R Z6457 u88 88),Z1939,Z1939⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z7594 u28 28) u92 92),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3795,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,(R (R Z5154 u14 14) u78 78),Z1255,Z1255⟩,⟨(R Z2097 u112 112),(R (R Z6754 u28 28) u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u49 Z2902 49),(R (R Z7745 u28 28) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z380,(R (R Z4144 u14 14) u78 78),Z380,Z380⟩,⟨Z1471,(R Z5445 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2278 107),(R Z6978 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R (R Z4794 u84 84) u112 112),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5819 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7401 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨Z87,Z3603,Z87,Z87⟩,⟨(R Z1145 u88 88),(R (R Z5106 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1984,(R (R Z6542 u28 28) u92 92),Z1984,Z1984⟩,⟨Z2778,(R (R (R Z7647 u28 28) u88 88) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z294 u78 78),Z3845,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1307,(R (R Z5170 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2178,(R (R Z6808 u28 28) u92 92),Z2178,Z2178⟩,⟨Z2959,(R (R (R Z7765 u28 28) u64 64) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4184 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1545 u14 14) u22 22),(R Z5521 u93 93),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u109 Z2325 109),Z7029,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1778,Z6002,Z1778,Z1778⟩,⟨(R u113 Z2603 113),(R (R Z7448 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z159,Z3671,Z159,Z159⟩,⟨Z1162,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1162,Z1162⟩,⟨Z2020,(R Z6598 u64 64),Z2020,Z2020⟩,⟨Z2816,(R Z7671 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u79 Z334 79),Z3878,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1341,Z1341⟩,⟨(R u43 Z2217 43),(R (R Z6841 u28 28) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2986,(R Z7796 u64 64),Z2986,Z2986⟩⟩,⟨⟨Z505,(R Z4496 u112 112),Z505,Z505⟩,⟨Z1581,(R Z5554 u112 112),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7134 u28 28) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3184 u64 64)⟩,⟨⟨Z944,(R (R Z4955 u22 22) u93 93),Z944,Z944⟩,⟨Z1850,(R (R Z6130 u28 28) u92 92),Z1850,Z1850⟩,⟨Z2659,(R Z7506 u88 88),Z2659,Z2659⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1008,Z1008⟩,⟨Z1885,Z6358,Z1885,Z1885⟩,⟨(R u113 Z2713 113),Z7537,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3761,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1198 u88 88),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2067,(R Z6698 u64 64),Z2067,Z2067⟩,⟨Z2872,(R Z7704 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z362 16),Z4088,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1398,(R Z5395 u84 84),Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z6895,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z589 u28 28),(R (R Z4758 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u16 Z1639 16),(R Z5714 u93 93),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2518 113),(R (R Z7248 u28 28) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨Z1959,(R Z6470 u88 88),Z1959,Z1959⟩,⟨Z2762,Z7599,Z2762,Z2762⟩⟩,⟨⟨(R Z269 u14 14),Z3811,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1276,(R (R Z5158 u14 14) u78 78),Z1276,Z1276⟩,⟨Z2102,Z6779,Z2102,Z2102⟩,⟨(R u113 Z2924 113),(R (R Z7750 u28 28) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4152 u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1487,(R Z5474 u22 22),Z1487,Z1487⟩,⟨(R u45 Z2301 45),(R (R Z6992 u28 28) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3083⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z4805 u22 22),(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1745,(R Z5839 u56 56),Z1745,Z1745⟩,⟨(R u113 Z2553 113),(R (R Z7413 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1150,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1150,Z1150⟩,⟨Z1988,(R (R Z6558 u28 28) u92 92),Z1988,Z1988⟩,⟨Z2787,(R (R (R (R Z7651 u28 28) u64 64) u88 88) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z299 u78 78),Z3859,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1315,(R (R (R Z5174 u14 14) u56 56) u78 78),Z1315,Z1315⟩,⟨Z2199,(R Z6821 u88 88),Z2199,Z2199⟩,⟨Z2965,Z7771,Z2965,Z2965⟩⟩,⟨⟨Z463,(R Z4312 u84 84),Z463,Z463⟩,⟨Z1563,Z5529,Z1563,Z1563⟩,⟨Z2329,Z7086,Z2329,Z2329⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z905 u22 22),(R (R Z4909 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1782,Z6034,Z1782,Z1782⟩,⟨(R u113 Z2613 113),Z7455,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3318⟩⟩,⟨⟨⟨Z164,Z3682,Z164,Z164⟩,⟨Z1168,(R (R Z5126 u14 14) u78 78),Z1168,Z1168⟩,⟨Z2038,Z6614,Z2038,Z2038⟩,⟨Z2820,(R Z7675 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1351,(R (R Z5190 u14 14) u78 78),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R (R Z6845 u28 28) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2990,(R Z7816 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z509,Z4592,Z509,Z509⟩,⟨Z1590,Z5559,Z1590,Z1590⟩,⟨(R u49 Z2491 49),Z7142,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3189⟩,⟨⟨Z980,(R Z5002 u93 93),Z980,Z980⟩,⟨Z1859,Z6145,Z1859,Z1859⟩,⟨Z2666,Z7513,Z2666,Z2666⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1063 u22 22),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1889,Z6377,Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1209,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1209,Z1209⟩,⟨Z2081,(R Z6719 u88 88),Z2081,Z2081⟩,⟨Z2880,(R (R Z7735 u28 28) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z366,(R Z4108 u56 56),Z366,Z366⟩,⟨(R Z1407 u92 92),(R (R Z5414 u56 56) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6936 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z613 u80 80),(R (R Z4762 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (R Z5748 u56 56) u93 93),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z7253 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1130,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z1130,Z1130⟩,⟨Z1965,(R (R Z6490 u64 64) u88 88),Z1965,Z1965⟩,⟨Z2770,(R Z7626 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3817,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1284,(R (R Z5162 u14 14) u78 78),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7755 u28 28) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4163 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1491,(R Z5482 u22 22),Z1491,Z1491⟩,⟨(R u45 Z2312 45),(R (R Z6999 u28 28) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3099⟩,⟨⟨(R (R u79 Z776 79) u111 111),Z4819,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1768,(R (R Z5915 u28 28) u92 92),Z1768,Z1768⟩,⟨(R u113 Z2557 113),(R Z7428 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R (R Z5114 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1993,Z6570,Z1993,Z1993⟩,⟨Z2805,(R Z7655 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z319,Z3863,Z319,Z319⟩,⟨Z1325,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1325,Z1325⟩,⟨Z2204,(R Z6825 u88 88),Z2204,Z2204⟩,⟨Z2975,Z7779,Z2975,Z2975⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4356 u22 22) u56 56),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5538 u56 56) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u45 Z2334 45),(R Z7109 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z927,(R (R Z4913 u14 14) u78 78),Z927,Z927⟩,⟨(R u107 Z1818 107),Z6065,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7462,Z2626,Z2626⟩,Z3325⟩⟩,⟨⟨⟨Z172,Z3710,Z172,Z172⟩,⟨Z1186,(R (R Z5130 u14 14) u78 78),Z1186,Z1186⟩,⟨(R Z2047 u111 111),Z6630,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2827,(R (R Z7681 u64 64) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z345,Z3886,Z345,Z345⟩,⟨(R Z1355 u92 92),(R Z5330 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2229 107),Z6849,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2995,(R Z7847 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u43 Z522 43),(R Z4680 u56 56),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u79 Z1606 79),(R Z5568 u56 56),(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨(R u49 Z2499 49),Z7191,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3199⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5015,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1866,Z6178,Z1866,Z1866⟩,⟨(R Z2677 u84 84),(R (R Z7522 u28 28) u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,Z5044,Z993,Z993⟩,⟨Z1876,Z6218,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z7527 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z182,Z3733,Z182,Z182⟩,⟨Z1191,(R (R Z5135 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2053,Z6654,Z2053,Z2053⟩,⟨Z2835,(R (R Z7691 u28 28) u92 92),Z2835,Z2835⟩⟩,⟨⟨(R u16 Z355 16),(R Z4032 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1360,(R (R Z5363 u84 84) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2238 107),(R Z6862 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4736 u22 22),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u79 Z1617 79),(R Z5578 u112 112),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2508 113),Z7206,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1072,Z1072⟩,⟨(R u109 Z1925 109),(R (R Z6410 u28 28) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2742,(R (R Z7590 u28 28) u92 92),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5151 u14 14) u78 78),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2091,(R (R Z6738 u28 28) u92 92),Z2091,Z2091⟩,⟨(R Z2890 u88 88),(R (R (R Z7740 u28 28) u64 64) u92 92),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1467,(R (R Z5427 u22 22) u56 56),Z1467,Z1467⟩,⟨(R u107 Z2272 107),(R (R (R Z6972 u28 28) u88 88) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z618,(R (R Z4767 u14 14) u78 78),Z618,Z618⟩,⟨Z1678,(R Z5802 u112 112),Z1678,Z1678⟩,⟨(R u49 Z2530 49),(R Z7264 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3599,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),(R (R Z5103 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1980,Z6518,Z1980,Z1980⟩,⟨Z2775,(R (R (R Z7644 u28 28) u88 88) u92 92),Z2775,Z2775⟩⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R Z1304 u81 81),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2175,Z6797,Z2175,Z2175⟩,⟨Z2953,(R (R (R Z7762 u28 28) u64 64) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1532,(R (R Z5505 u22 22) u56 56),Z1532,Z1532⟩,⟨(R u109 Z2322 109),Z7020,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4885 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R (R Z5990 u28 28) u92 92),Z1774,Z1774⟩,⟨(R u49 Z2579 49),(R (R Z7444 u28 28) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3308⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨Z1159,(R (R Z5119 u14 14) u78 78),Z1159,Z1159⟩,⟨Z2008,Z6586,Z2008,Z2008⟩,⟨(R Z2811 u56 56),(R (R Z7666 u64 64) u88 88),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1338,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),Z1338,Z1338⟩,⟨(R u43 Z2213 43),(R Z6838 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,Z7788,Z2983,Z2983⟩⟩,⟨⟨Z499,(R Z4408 u56 56),Z499,Z499⟩,⟨Z1576,Z5551,Z1576,Z1576⟩,⟨(R u109 Z2363 109),(R (R Z7128 u28 28) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z934 u81 81),(R (R Z4918 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1833,(R Z6098 u64 64),Z1833,Z1833⟩,⟨(R Z2651 u56 56),(R (R (R Z7502 u28 28) u88 88) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1001,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1001,Z1001⟩,⟨Z1882,Z6330,Z1882,Z1882⟩,⟨(R u49 Z2700 49),Z7533,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3758,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1195 u88 88),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2060,Z6682,Z2060,Z2060⟩,⟨Z2868,(R (R Z7695 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z359,Z4072,Z359,Z359⟩,⟨(R Z1383 u28 28),(R (R Z5371 u84 84) u93 93),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2243 43),(R Z6889 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z558 107),(R (R Z4755 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1627,(R Z5587 u93 93),Z1627,Z1627⟩,⟨(R u113 Z2513 113),(R (R Z7238 u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1943,(R Z6458 u88 88),Z1943,Z1943⟩,⟨(R (R Z2758 u22 22) u56 56),(R (R Z7595 u28 28) u92 92),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1266,(R (R Z5155 u14 14) u78 78),Z1266,Z1266⟩,⟨(R Z2099 u112 112),Z6755,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u49 Z2908 49),(R (R Z7746 u28 28) u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z383,(R (R (R Z4148 u14 14) u78 78) u93 93),Z383,Z383⟩,⟨Z1472,(R Z5451 u22 22),Z1472,Z1472⟩,⟨(R Z2294 u112 112),(R Z6980 u88 88),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4798 u84 84),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5826,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7402,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨(R Z1147 u88 88),(R (R Z5107 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1985,(R (R Z6546 u28 28) u92 92),Z1985,Z1985⟩,⟨Z2779,(R (R (R Z7648 u28 28) u88 88) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z295 u78 78),Z3847,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1312,(R (R Z5171 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2195,Z6810,Z2195,Z2195⟩,⟨Z2960,(R (R Z7766 u28 28) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4188 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1556,Z5523,Z1556,Z1556⟩,⟨(R u109 Z2326 109),Z7073,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z883,(R (R (R Z4906 u14 14) u22 22) u78 78),Z883,Z883⟩,⟨Z1779,Z6014,Z1779,Z1779⟩,⟨(R u113 Z2604 113),(R (R Z7451 u28 28) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3314 u112 112)⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨Z1164,(R (R (R Z5123 u14 14) u56 56) u78 78),Z1164,Z1164⟩,⟨Z2021,Z6602,Z2021,Z2021⟩,⟨Z2817,(R (R Z7672 u64 64) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u79 Z335 79),Z3879,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1342,(R (R (R Z5187 u14 14) u56 56) u78 78),Z1342,Z1342⟩,⟨(R u43 Z2219 43),(R (R Z6842 u28 28) u92 92),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2987,(R Z7802 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R Z506 u78 78),Z4508,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1583,(R Z5555 u56 56),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7136 u28 28) u64 64) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3185⟩,⟨⟨Z945,(R Z4957 u22 22),Z945,Z945⟩,⟨Z1853,Z6134,Z1853,Z1853⟩,⟨Z2660,(R Z7509 u88 88),Z2660,Z2660⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3525,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1010 u28 28),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1886,(R (R Z6362 u28 28) u92 92),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z7538 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2076,(R Z6706 u64 64),Z2076,Z2076⟩,⟨Z2874,Z7706,Z2874,Z2874⟩⟩,⟨⟨Z363,Z4092,Z363,Z363⟩,⟨Z1399,(R (R Z5404 u56 56) u84 84),Z1399,Z1399⟩,⟨(R u43 Z2247 43),(R Z6900 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z593,(R (R Z4759 u14 14) u78 78),Z593,Z593⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5715 u93 93),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7249 u28 28) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R (R (R Z5095 u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨Z1962,(R Z6474 u88 88),Z1962,Z1962⟩,⟨Z2764,Z7602,Z2764,Z2764⟩⟩,⟨⟨(R Z270 u22 22),Z3813,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1278,(R (R Z5159 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6781 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7752 u28 28) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4156 u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1488,(R (R Z5476 u22 22) u112 112),Z1488,Z1488⟩,⟨(R u45 Z2309 45),(R (R Z6994 u28 28) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3089⟩,⟨⟨(R (R (R u79 Z773 79) u80 80) u111 111),Z4813,(R (R (R u79 Z773 79) u80 80) u111 111),(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1754,(R (R Z5843 u56 56) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R (R (R Z7424 u28 28) u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1151,(R (R (R Z5111 u14 14) u56 56) u78 78),Z1151,Z1151⟩,⟨Z1990,(R (R Z6562 u28 28) u92 92),Z1990,Z1990⟩,⟨Z2801,(R Z7652 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,⟨Z1316,(R (R Z5175 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2201,(R Z6822 u88 88),Z2201,Z2201⟩,⟨Z2968,(R Z7775 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z474,(R Z4316 u22 22),Z474,Z474⟩,⟨(R (R Z1566 u78 78) u93 93),Z5531,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2330 45),(R Z7094 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z906 u22 22),(R (R (R Z4910 u14 14) u78 78) u93 93),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1784,(R Z6053 u88 88),Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7458,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3321⟩⟩,⟨⟨⟨Z165,Z3684,Z165,Z165⟩,⟨Z1172,(R (R (R Z5127 u14 14) u78 78) u93 93),Z1172,Z1172⟩,⟨(R Z2043 u111 111),Z6618,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2821,(R Z7676 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z342,Z3883,Z342,Z342⟩,⟨Z1352,(R (R Z5191 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u43 Z2225 43),(R (R Z6846 u28 28) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,Z7821,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1603,(R Z5561 u112 112),Z1603,Z1603⟩,⟨(R u49 Z2492 49),(R Z7144 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3191⟩,⟨⟨Z981,Z5012,Z981,Z981⟩,⟨Z1862,Z6158,Z1862,Z1862⟩,⟨Z2668,Z7517,Z2668,Z2668⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1064 u22 22),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1890,Z6382,Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z7569 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1218,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1218,Z1218⟩,⟨Z2082,(R (R Z6721 u28 28) u92 92),Z2082,Z2082⟩,⟨Z2883,(R (R Z7736 u28 28) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z367 16),Z4116,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1408 u92 92),(R (R Z5420 u22 22) u93 93),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6945 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z4763 u14 14) u78 78) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5766,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z7254 u28 28) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1131,(R (R (R Z5099 u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨Z1967,(R (R Z6494 u28 28) u92 92),Z1967,Z1967⟩,⟨Z2771,(R (R (R Z7633 u28 28) u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨Z276,Z3818,Z276,Z276⟩,⟨Z1290,(R (R Z5163 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6793,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R (R Z7757 u28 28) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4164 u14 14) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1519,(R (R Z5483 u22 22) u112 112),Z1519,Z1519⟩,⟨(R u109 Z2314 109),(R (R (R Z7000 u28 28) u64 64) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u16 Z794 16),Z4825,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1769,Z5958,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,(R (R Z5115 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1994,Z6574,Z1994,Z1994⟩,⟨Z2807,(R Z7657 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z321 u15 15),Z3864,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1326,(R (R (R Z5179 u14 14) u56 56) u78 78),Z1326,Z1326⟩,⟨Z2205,(R Z6827 u88 88),Z2205,Z2205⟩,⟨Z2976,(R Z7781 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R Z485 u14 14),(R Z4380 u93 93),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1571 u78 78),(R Z5539 u93 93),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2335 45),(R Z7110 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z928,(R (R Z4914 u14 14) u78 78),Z928,Z928⟩,⟨(R u107 Z1819 107),Z6066,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7474,Z2628,Z2628⟩,Z3328⟩⟩,⟨⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z1187,(R (R Z5131 u14 14) u78 78),Z1187,Z1187⟩,⟨(R Z2048 u111 111),Z6638,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2828,(R (R Z7687 u64 64) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z346 79),Z3898,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1356 u92 92),(R Z5333 u84 84),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2230 107),Z6850,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2996⟩,⟨⟨(R u107 Z542 107),(R (R Z4696 u56 56) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1607,Z5569,Z1607,Z1607⟩,⟨(R u49 Z2500 49),(R (R Z7192 u28 28) u92 92),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3200⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5018,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1867,(R Z6186 u88 88),Z1867,Z1867⟩,⟨(R Z2678 u84 84),(R (R Z7523 u28 28) u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z5048 u112 112),Z995,Z995⟩,⟨Z1877,Z6294,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z7528 u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z1192,(R (R Z5136 u14 14) u78 78),Z1192,Z1192⟩,⟨Z2054,Z6658,Z2054,Z2054⟩,⟨Z2836,(R (R Z7692 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨Z356,(R (R Z4052 u14 14) u78 78),Z356,Z356⟩,⟨Z1371,(R (R Z5367 u84 84) u93 93),Z1371,Z1371⟩,⟨(R u107 Z2239 107),Z6876,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u79 Z1618 79),(R Z5579 u112 112),(R u79 Z1618 79),(R u79 Z1618 79)⟩,⟨(R u113 Z2509 113),(R (R Z7217 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1078,(R (R (R Z5088 u14 14) u22 22) u78 78),Z1078,Z1078⟩,⟨(R u109 Z1930 109),(R Z6450 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2755 u56 56),(R (R Z7592 u28 28) u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (R Z5152 u14 14) u78 78) u112 112),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2094,Z6739,Z2094,Z2094⟩,⟨(R Z2891 u88 88),(R (R Z7743 u28 28) u92 92),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z372,(R (R Z4136 u14 14) u78 78),Z372,Z372⟩,⟨Z1468,(R Z5428 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R Z6973 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u45 Z637 45),(R Z4785 u84 84),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5803 u56 56),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7277 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3601,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,(R (R Z6534 u28 28) u92 92),Z1981,Z1981⟩,⟨Z2776,(R (R (R Z7645 u28 28) u88 88) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (R Z5168 u14 14) u56 56) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2176,Z6798,Z2176,Z2176⟩,⟨Z2957,(R (R Z7763 u28 28) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4176 u14 14) u56 56) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1540 u14 14) u22 22),Z5512,(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u109 Z2323 109),(R Z7021 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4894 u56 56) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z5993,Z1775,Z1775⟩,⟨(R u49 Z2588 49),(R (R Z7445 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨Z1160,(R (R Z5120 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2017,Z6590,Z2017,Z2017⟩,⟨(R Z2812 u56 56),(R Z7667 u88 88),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨Z1339,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1339,Z1339⟩,⟨(R u43 Z2214 43),(R (R Z6839 u28 28) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,(R Z7790 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z500,(R Z4452 u112 112),Z500,Z500⟩,⟨Z1577,Z5552,Z1577,Z1577⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R Z7131 u28 28) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(R Z3181 u64 64)⟩,⟨⟨Z936,(R (R Z4919 u14 14) u78 78),Z936,Z936⟩,⟨Z1837,Z6102,Z1837,Z1837⟩,⟨(R Z2653 u56 56),(R Z7503 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1002,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1002,Z1002⟩,⟨Z1883,Z6334,Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z7534,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3759,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1196 u88 88),(R (R (R Z5140 u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2062,(R Z6686 u64 64),Z2062,Z2062⟩,⟨Z2869,(R (R (R Z7696 u28 28) u64 64) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z360,Z4076,Z360,Z360⟩,⟨(R Z1385 u28 28),(R (R Z5378 u56 56) u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z6891 u28 28) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z565,(R (R Z4756 u14 14) u78 78),Z565,Z565⟩,⟨(R u16 Z1628 16),(R Z5689 u56 56),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2515 113),Z7239,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1955,(R Z6466 u88 88),Z1955,Z1955⟩,⟨(R Z2759 u22 22),(R (R (R Z7596 u28 28) u64 64) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1267,(R (R Z5156 u14 14) u78 78),Z1267,Z1267⟩,⟨(R Z2100 u112 112),Z6759,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2916,(R (R (R Z7747 u28 28) u64 64) u92 92),Z2916,Z2916⟩⟩,⟨⟨Z386,(R (R Z4149 u14 14) u78 78),Z386,Z386⟩,⟨Z1473,(R (R Z5463 u22 22) u93 93),Z1473,Z1473⟩,⟨(R u45 Z2299 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u79 Z764 79),(R Z4801 u22 22),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z1731,(R (R Z5828 u56 56) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z7405,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3262 u111 111)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z5108 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1986,(R (R Z6550 u28 28) u92 92),Z1986,Z1986⟩,⟨Z2780,(R (R (R Z7649 u28 28) u88 88) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),Z3854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1313,(R (R Z5172 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2196,(R (R (R Z6819 u28 28) u88 88) u92 92),Z2196,Z2196⟩,⟨Z2962,(R (R (R Z7768 u28 28) u64 64) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z455,(R (R Z4296 u84 84) u112 112),Z455,Z455⟩,⟨Z1558,Z5525,Z1558,Z1558⟩,⟨(R u109 Z2327 109),(R Z7083 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z897,(R (R Z4907 u14 14) u78 78),Z897,Z897⟩,⟨Z1780,Z6018,Z1780,Z1780⟩,⟨(R u113 Z2605 113),(R (R (R Z7452 u28 28) u64 64) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨Z1165,(R (R Z5124 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2022,Z6606,Z2022,Z2022⟩,⟨Z2818,(R Z7673 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z336,Z3880,Z336,Z336⟩,⟨Z1343,(R (R (R Z5188 u14 14) u56 56) u78 78),Z1343,Z1343⟩,⟨(R u43 Z2222 43),(R (R Z6843 u28 28) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2988,Z7806,Z2988,Z2988⟩⟩,⟨⟨(R Z507 u78 78),Z4512,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1585,Z5556,Z1585,Z1585⟩,⟨(R Z2456 u64 64),Z7139,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3186⟩,⟨⟨Z959,Z4969,Z959,Z959⟩,⟨Z1856,Z6138,Z1856,Z1856⟩,⟨Z2662,(R (R Z7511 u64 64) u88 88),Z2662,Z2662⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1014 u28 28),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1887,Z6366,Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z7545 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1206,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),Z1206,Z1206⟩,⟨Z2078,(R Z6710 u64 64),Z2078,Z2078⟩,⟨Z2877,(R (R Z7733 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u16 Z364 16),Z4100,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1401,(R (R (R Z5408 u56 56) u84 84) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2248 43),(R Z6905 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z606,(R (R Z4760 u14 14) u78 78),Z606,Z606⟩,⟨Z1655,(R (R Z5721 u56 56) u93 93),Z1655,Z1655⟩,⟨Z2522,(R (R Z7250 u28 28) u92 92),Z2522,Z2522⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R (R Z5096 u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨Z1963,(R Z6478 u88 88),Z1963,Z1963⟩,⟨Z2768,(R Z7604 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3814,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1279,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1279,Z1279⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6783 u28 28) u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2930 113),(R (R (R Z7753 u28 28) u64 64) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4160 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1489,(R (R Z5477 u22 22) u56 56),Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z6995 u28 28) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3090⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),Z4814,(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1755,(R Z5854 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z7425 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1152,(R (R Z5112 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1991,(R (R (R Z6566 u28 28) u64 64) u92 92),Z1991,Z1991⟩,⟨Z2802,(R Z7653 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨Z1317,(R (R Z5176 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2202,(R Z6823 u88 88),Z2202,Z2202⟩,⟨Z2970,Z7776,Z2970,Z2970⟩⟩,⟨⟨Z475,(R Z4324 u22 22),Z475,Z475⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5533 u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2331 45),Z7098,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z908 u22 22),(R (R Z4911 u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u43 Z1789 43),(R Z6054 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z7459,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3322⟩⟩,⟨⟨⟨Z166,Z3707,Z166,Z166⟩,⟨Z1173,(R (R Z5128 u14 14) u78 78),Z1173,Z1173⟩,⟨(R Z2044 u111 111),Z6622,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2822,(R (R Z7677 u64 64) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1353,(R (R Z5192 u14 14) u78 78),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R (R (R Z6847 u28 28) u64 64) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2993,(R Z7822 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R Z511 u78 78),Z4616,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u79 Z1604 79),Z5566,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2493 49),(R Z7162 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3195⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5013,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1863,(R Z6166 u64 64),Z1863,Z1863⟩,⟨Z2671,Z7519,Z2671,Z2671⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u22 22),(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u45 Z1892 45),Z6386,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z7570 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1222 u22 22),(R (R Z5148 u14 14) u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2085,Z6722,Z2085,Z2085⟩,⟨Z2887,(R (R Z7737 u28 28) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z368 16),Z4120,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1409 u92 92),(R Z5422 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z6949 u28 28) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4764 u14 14) u56 56) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5775 u56 56),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),(R (R Z7255 u28 28) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,(R (R (R Z5100 u14 14) u22 22) u78 78),Z1138,Z1138⟩,⟨Z1970,Z6498,Z1970,Z1970⟩,⟨Z2772,(R Z7638 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z277,Z3820,Z277,Z277⟩,⟨Z1296,(R (R Z5164 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6794 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R (R (R Z7758 u28 28) u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4168 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1520,(R (R Z5484 u22 22) u56 56),Z1520,Z1520⟩,⟨(R u109 Z2315 109),Z7001,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u16 Z795 16),(R Z4851 u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨Z2574,(R (R Z7434 u28 28) u92 92),Z2574,Z2574⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,(R (R (R Z5116 u14 14) u78 78) u93 93),Z1156,Z1156⟩,⟨Z1995,Z6577,Z1995,Z1995⟩,⟨(R Z2808 u56 56),(R (R Z7659 u64 64) u88 88),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1327,(R (R Z5180 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2206,(R (R Z6828 u64 64) u88 88),Z2206,Z2206⟩,⟨Z2978,Z7782,Z2978,Z2978⟩⟩,⟨⟨Z488,Z4388,Z488,Z488⟩,⟨Z1572,Z5544,Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R Z7112 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3158⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4915 u14 14) u78 78),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u107 Z1827 107),Z6074,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z7489 u88 88),Z2648,Z2648⟩,Z3357⟩⟩,⟨⟨⟨Z176,Z3713,Z176,Z176⟩,⟨Z1188,(R (R Z5132 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2049,Z6642,Z2049,Z2049⟩,⟨Z2831,(R (R Z7688 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z349,(R (R Z3979 u14 14) u78 78),Z349,Z349⟩,⟨(R Z1357 u92 92),(R (R Z5335 u84 84) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2232 107),Z6851,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2997⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R Z4720 u56 56),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u79 Z1608 79),Z5571,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2505 49),Z7193,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3202⟩,⟨⟨(R Z988 u81 81),Z5019,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1869,(R (R Z6194 u28 28) u92 92),Z1869,Z1869⟩,⟨(R Z2679 u84 84),(R (R Z7524 u28 28) u92 92),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z996,(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),Z996,Z996⟩,⟨Z1878,(R (R Z6310 u28 28) u92 92),Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z7529 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3737,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1193,(R (R Z5137 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2056,(R Z6670 u64 64),Z2056,Z2056⟩,⟨Z2839,(R (R Z7693 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨Z357,(R Z4064 u22 22),Z357,Z357⟩,⟨(R Z1381 u28 28),(R (R (R Z5369 u56 56) u84 84) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6880 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R Z1620 u93 93),(R Z5580 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7228 u28 28) u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R (R Z5089 u14 14) u22 22) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u109 Z1931 109),(R (R (R Z6454 u28 28) u88 88) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7593 u28 28) u92 92),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R (R (R Z5153 u14 14) u56 56) u78 78),Z1254,Z1254⟩,⟨(R Z2096 u112 112),(R Z6747 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2892 u88 88),(R (R Z7744 u28 28) u92 92),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4140 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1469,(R (R Z5439 u22 22) u56 56),Z1469,Z1469⟩,⟨(R u107 Z2277 107),(R Z6976 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u45 Z638 45),(R Z4789 u84 84),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5807 u56 56) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7399 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3258 u111 111)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R (R Z5105 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,(R (R Z6538 u28 28) u92 92),Z1982,Z1982⟩,⟨Z2777,(R (R (R Z7646 u28 28) u88 88) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5169 u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2177,(R Z6806 u88 88),Z2177,Z2177⟩,⟨Z2958,(R (R Z7764 u28 28) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4180 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1544 u14 14) u22 22),Z5514,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u109 Z2324 109),Z7025,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4899 u56 56),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,Z5998,Z1776,Z1776⟩,⟨(R u113 Z2602 113),(R (R Z7447 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3312⟩⟩,⟨⟨⟨Z158,Z3656,Z158,Z158⟩,⟨Z1161,(R (R Z5121 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2018,Z6594,Z2018,Z2018⟩,⟨Z2815,(R Z7668 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨Z1340,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1340,Z1340⟩,⟨(R u43 Z2216 43),(R (R Z6840 u28 28) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2985,(R Z7795 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z501,(R Z4456 u56 56),Z501,Z501⟩,⟨Z1579,Z5553,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7132 u28 28) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z941,(R (R Z4920 u14 14) u78 78),Z941,Z941⟩,⟨Z1849,Z6110,Z1849,Z1849⟩,⟨(R Z2654 u56 56),(R Z7504 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),Z1005,Z1005⟩,⟨Z1884,Z6342,Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7536,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3760,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1197 u88 88),(R (R (R Z5141 u14 14) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2064,Z6694,Z2064,Z2064⟩,⟨Z2871,Z7703,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z361 16),Z4084,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1397,(R Z5381 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2245 43),Z6892,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1633 16),(R Z5711 u93 93),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2516 113),Z7246,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1956,(R Z6469 u88 88),Z1956,Z1956⟩,⟨(R (R Z2760 u22 22) u56 56),Z7597,(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3810,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1275,(R (R Z5157 u14 14) u78 78),Z1275,Z1275⟩,⟨(R Z2101 u112 112),(R Z6763 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2921 113),(R (R Z7748 u28 28) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,(R (R Z4151 u14 14) u78 78),Z392,Z392⟩,⟨Z1477,(R Z5473 u22 22),Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R (R Z6982 u28 28) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3079⟩,⟨⟨(R u79 Z767 79),(R Z4804 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1742,(R Z5838 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2552 113),(R Z7410 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1149,(R (R Z5109 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1987,(R (R Z6554 u28 28) u92 92),Z1987,Z1987⟩,⟨Z2781,(R (R (R Z7650 u28 28) u88 88) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),Z3858,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1314,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2197,(R Z6820 u88 88),Z2197,Z2197⟩,⟨Z2964,Z7769,Z2964,Z2964⟩⟩,⟨⟨Z459,(R (R Z4300 u56 56) u84 84),Z459,Z459⟩,⟨Z1560,(R Z5527 u112 112),Z1560,Z1560⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7085 u28 28) u92 92),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z904 u22 22),(R (R Z4908 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1781,Z6022,Z1781,Z1781⟩,⟨(R u113 Z2612 113),Z7453,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z162,Z3680,Z162,Z162⟩,⟨Z1167,(R (R Z5125 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2032,Z6610,Z2032,Z2032⟩,⟨Z2819,(R Z7674 u88 88),Z2819,Z2819⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,(R (R (R Z5189 u14 14) u56 56) u78 78),Z1350,Z1350⟩,⟨(R u43 Z2223 43),(R (R Z6844 u28 28) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2989,(R Z7814 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4540 u56 56) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1587,Z5558,Z1587,Z1587⟩,⟨(R u49 Z2490 49),Z7140,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3188⟩,⟨⟨Z979,Z4992,Z979,Z979⟩,⟨Z1858,Z6142,Z1858,Z1858⟩,⟨Z2665,(R (R Z7512 u28 28) u92 92),Z2665,Z2665⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1888,Z6374,Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R Z7551 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1207,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1207,Z1207⟩,⟨Z2079,Z6713,Z2079,Z2079⟩,⟨Z2878,(R (R Z7734 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z365,(R Z4104 u112 112),Z365,Z365⟩,⟨Z1403,(R (R Z5413 u56 56) u84 84),Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R (R Z6907 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z4761 u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R Z5734 u56 56) u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z7251 u28 28) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z1129,Z1129⟩,⟨Z1964,(R Z6486 u88 88),Z1964,Z1964⟩,⟨Z2769,Z7616,Z2769,Z2769⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3816,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1283,(R (R (R Z5161 u14 14) u56 56) u78 78),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6784,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7754 u28 28) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4161 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1490,(R Z5481 u22 22),Z1490,Z1490⟩,⟨(R u45 Z2311 45),(R (R Z6997 u28 28) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3095⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z4816,(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7426 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1153,(R (R Z5113 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1992,Z6569,Z1992,Z1992⟩,⟨Z2804,(R Z7654 u88 88),Z2804,Z2804⟩⟩,⟨⟨Z316,Z3862,Z316,Z316⟩,⟨Z1324,(R (R Z5177 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2203,(R Z6824 u88 88),Z2203,Z2203⟩,⟨Z2973,Z7777,Z2973,Z2973⟩⟩,⟨⟨Z479,(R (R Z4352 u22 22) u112 112),Z479,Z479⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5537 u93 93) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u45 Z2332 45),(R (R (R Z7108 u28 28) u88 88) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z926,(R (R Z4912 u14 14) u78 78),Z926,Z926⟩,⟨(R u107 Z1815 107),(R (R Z6062 u28 28) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7460 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3324⟩⟩,⟨⟨⟨Z167,Z3708,Z167,Z167⟩,⟨Z1185,(R (R Z5129 u14 14) u78 78),Z1185,Z1185⟩,⟨(R Z2046 u111 111),(R Z6626 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2823,(R Z7680 u88 88),Z2823,Z2823⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1354 u92 92),(R (R Z5329 u84 84) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2228 107),Z6848,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2994,Z7830,Z2994,Z2994⟩⟩,⟨⟨Z512,Z4624,Z512,Z512⟩,⟨Z1605,(R Z5567 u112 112),Z1605,Z1605⟩,⟨(R u49 Z2495 49),(R Z7166 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3197⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5014,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1864,Z6174,Z1864,Z1864⟩,⟨(R Z2676 u84 84),(R Z7521 u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3555,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1067 u22 22),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1918 109),Z6394,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,(R (R Z7577 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R Z5149 u14 14) u78 78),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2087,(R Z6730 u64 64),Z2087,Z2087⟩,⟨(R Z2888 u88 88),(R (R Z7738 u28 28) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z369,(R (R (R Z4127 u14 14) u78 78) u84 84),Z369,Z369⟩,⟨(R Z1410 u92 92),(R Z5424 u22 22),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),Z6950,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3047⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4765 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z5779 u56 56) u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2528 49),(R (R (R Z7256 u28 28) u64 64) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1139,Z1139⟩,⟨Z1973,Z6506,Z1973,Z1973⟩,⟨Z2773,(R (R Z7642 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z283,Z3821,Z283,Z283⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5165 u14 14) u78 78),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2155,Z6795,Z2155,Z2155⟩,⟨Z2947,(R (R Z7760 u28 28) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1523,(R (R Z5489 u22 22) u112 112),Z1523,Z1523⟩,⟨(R u109 Z2316 109),Z7003,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u16 Z796 16),(R Z4872 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1771,(R Z5982 u88 88),Z1771,Z1771⟩,⟨Z2575,Z7435,Z2575,Z2575⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1157,(R (R Z5117 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,⟨(R Z2809 u56 56),(R Z7661 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨(R Z1328 u28 28),(R (R Z5181 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2210 43),(R (R Z6829 u28 28) u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2979,Z7784,Z2979,Z2979⟩⟩,⟨⟨Z489,Z4396,Z489,Z489⟩,⟨Z1573,(R Z5546 u112 112),Z1573,Z1573⟩,⟨(R u109 Z2360 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3167⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R (R Z4916 u14 14) u78 78) u112 112),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u107 Z1828 107),Z6086,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2649 u56 56),(R (R Z7491 u28 28) u92 92),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3372⟩⟩,⟨⟨⟨Z178,Z3719,Z178,Z178⟩,⟨Z1189,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2050,Z6646,Z2050,Z2050⟩,⟨Z2833,(R (R Z7689 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z353,(R (R Z3980 u14 14) u78 78),Z353,Z353⟩,⟨Z1358,(R Z5339 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2233 107),Z6853,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2998⟩,⟨⟨(R u107 Z547 107),Z4732,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u79 Z1615 79),(R Z5572 u112 112),(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨(R u113 Z2506 113),Z7200,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3203⟩,⟨⟨Z990,Z5020,Z990,Z990⟩,⟨Z1873,Z6198,Z1873,Z1873⟩,⟨(R Z2680 u84 84),(R (R Z7525 u28 28) u92 92),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36787 ok36787)
