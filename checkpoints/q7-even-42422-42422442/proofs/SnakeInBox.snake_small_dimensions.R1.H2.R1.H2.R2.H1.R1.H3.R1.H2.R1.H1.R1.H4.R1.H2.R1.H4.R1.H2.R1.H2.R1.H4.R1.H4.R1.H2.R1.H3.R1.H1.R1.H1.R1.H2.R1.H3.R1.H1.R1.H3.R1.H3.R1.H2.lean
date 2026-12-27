import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s26824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 8264952076524132401176) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 950363984107126792) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 7010555475006696325162) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499205) (lf 3244411) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167038635) (lf 918844280247222300) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167996939) (lf 116010826154026) (lf 5167996939) (lf 5167996939)) (lf 1925227)) (node (node (lf 711647915559436422) (lf 13087719478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061900174174208146) (lf 8264961094718503436332) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535388905489) (lf 828753600028393480) (lf 44535388905489) (lf 44535388905489)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 98965710602256) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001528610987) (lf 139651802185806) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 882782500026875916) (lf 1630359) (lf 1630359)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 123155906756752) (lf 9371873814539030609944) (lf 123155906756752) (lf 123155906756752)) (node (lf 125908377182341) (lf 950357387439915022) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 936849889374634032) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 900827137522073616) (lf 13624254603) (lf 13624254603)) (node (lf 3288703013) (lf 774706005379743774) (lf 3288703013) (lf 3288703013)) (node (lf 100344237589254090412032012) (lf 1071972721602969648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1957999)) (node (node (lf 44533509398537) (lf 1597560) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573461) (lf 9371954890327439704108) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 828760197098258440) (lf 123709085556881) (lf 123709085556881)) (lf 13872496543863466164312)) (node (node (lf 10268893331) (lf 837748703581650960) (lf 10268893331) (lf 10268893331)) (node (lf 4362510365) (lf 7527136372163099492404) (lf 4362510365) (lf 4362510365)) (node (lf 15101272265) (lf 9002749779680795328532) (lf 15101272265) (lf 15101272265)) (lf 3293461))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 927836086473162780) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1044951121959649300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1098975073887158320) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 100066497314844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768634421388) (lf 6863008537417445982238) (lf 96768634421388) (lf 96768634421388)) (node (lf 1695823) (lf 134154580066420) (lf 1695823) (lf 1695823)) (lf 7449944145)) (node (node (lf 11879456909) (lf 1008913531397734458) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 113261912113206) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762089264516544363790356) (lf 9002947931467330224136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816755)) (node (node (lf 101715094462613) (lf 810731499300290584) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216672799) (lf 7822284280641524072506) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 8781397866791225835556) (lf 1827019) (lf 1827019)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 7046750245) (lf 837768490630152220) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035269) (lf 116009483468836) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 1044949470007853136) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 105564995944592) (lf 1144001175227400222) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297806) (lf 828739306377019400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662515)) (node (node (lf 12013756563) (lf 123158389522528) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 974919) (lf 8560054939110678544396) (lf 974919) (lf 974919)) (lf 17114783935)) (node (node (lf 10671579283) (lf 6862963498122637312024) (lf 10671579283) (lf 10671579283)) (node (lf 4362592305) (lf 7600977402648716738632) (lf 4362592305) (lf 4362592305)) (node (lf 6241755165) (lf 882795694166409252) (lf 6241755165) (lf 6241755165)) (lf 3227955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 819738703118647320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55531042086981) (lf 1044951121154342920) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 792727000153718826) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 1008918473160097820) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 1044951123436044330) (lf 13758980235) (lf 13758980235)) (lf 8255299691)) (node (node (lf 927828394321764486) (lf 12886237248) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3557187605) (lf 7527172396562072010796) (lf 3557187605) (lf 3557187605)) (node (lf 6510223433) (lf 6494019600652427411464) (lf 6510223433) (lf 6510223433)) (lf 8523817079)) (node (node (lf 954846693886673028) (lf 109960827043856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998078634) (lf 15033368672) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 9002947933666353479692) (lf 5973385289) (lf 5973385289)) (lf 3293453))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 819741997224149020) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 950349691261059092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 7674701315354766327856) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 878304192119652376) (lf 11476885643) (lf 11476885643)) (node (lf 3020201997) (lf 105563719991326) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114897932) (lf 950373882530496562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 8523735119)) (node (node (lf 10035389090457605734408) (lf 878307492533633076) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 828761849185206420) (lf 105565196386356) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1008921229322158224) (lf 882806691161735176) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1693419988264484952)) (node (node (lf 10671546515) (lf 7600923328666862616592) (lf 10671546515) (lf 10671546515)) (node (lf 1423172670513905708) (lf 1144013269855305780) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 761931) (lf 792714905525813268) (lf 761931) (lf 761931)) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 12080021532) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 950350791846445092) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 104465953554494) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017453136398098436) (lf 105564055535644) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 35737416605713) (lf 7084387480700872769566) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465358) (lf 1071972722542493758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315726385)) (node (node (lf 14026940553) (lf 927847087293972544) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 8559928838321111941132) (lf 121510330671253) (lf 121510330671253)) (lf 16846250171)) (node (node (lf 12416393365) (lf 918817891967795224) (lf 12416393365) (lf 12416393365)) (node (lf 106115691372703) (lf 1144016568390189114) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056403) (lf 828759099465662500) (lf 2056403) (lf 2056403)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3277173) (lf 1122313) (lf 1122313)) (node (lf 3288637449) (lf 1144013269854748700) (lf 3288637449) (lf 3288637449)) (node (lf 128106595131529) (lf 950357389050527782) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 1071984262045859944) (lf 8121032807) (lf 8121032807))) (node (node (lf 43432789811215) (lf 837764092583575587) (lf 43432789811215) (lf 43432789811215)) (node (lf 92487031319405306755432466) (lf 105564659515436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523156041) (lf 6493893499862860808200) (lf 44535523156041) (lf 44535523156041)) (lf 2007157)) (node (node (lf 29139004497941) (lf 774698303697944592) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845495992472) (lf 112163608428616) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777875) (lf 7231916387398939181068) (lf 1777875) (lf 1777875)) (lf 2089185)) (node (node (lf 12550627467) (lf 9371720692151699734552) (lf 12550627467) (lf 12550627467)) (node (lf 12953575609) (lf 8265096221399022469198) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 8781695104366632828964) (lf 14832804045) (lf 14832804045)) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 12953313425) (lf 9371783742546483036184) (lf 12953313425) (lf 12953313425)) (node (lf 117111747322053) (lf 116010825908236) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 936842188229836842) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 3288703019) (lf 1008922871206674460) (lf 3288703019) (lf 3288703019)) (node (lf 8634004080183119200394) (lf 122607895969840) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819)) (node (node (lf 26939175854093) (lf 13691805772) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171301) (lf 900814491527741484) (lf 7852171301) (lf 7852171301)) (node (lf 114912858317001) (lf 8560054936911655288840) (lf 114912858317001) (lf 114912858317001)) (lf 8523800631)) (node (node (lf 1237015) (lf 9664659472) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 7527091336166825705524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 1098955282677858316) (lf 8120967257) (lf 8120967257)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 954849988058529820) (lf 1351843) (lf 1351843)) (node (lf 4899528711) (lf 950356288330924052) (lf 4899528711) (lf 4899528711)) (node (lf 8929278100447367282850) (lf 8560226095687728234544) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 954870333587488792) (lf 15944059559947) (lf 15944059559947)) (node (lf 97318390292645) (lf 116558836432926) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 116011228921918) (lf 114912724033677) (lf 114912724033677)) (lf 1144045712696983758)) (node (node (lf 114908697059469) (lf 878307492667850806) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098979476296204436) (lf 116560312827956) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1745107) (lf 1071957875511640072) (lf 1745107) (lf 1745107)) (lf 8523833451)) (node (node (lf 12282159239) (lf 7822320286348798918672) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244511) (lf 7527136373262611120182) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1098979474081218580) (lf 614427) (lf 614427)) (lf 3391773))) (node (node (node (lf 1006706695) (lf 3178861) (lf 1006706695) (lf 1006706695)) (node (lf 127005875298439) (lf 13422362652) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 950357388916310052) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 1071971072872398928) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 116559171977244) (lf 95117487743109) (lf 95117487743109)) (node (lf 532529) (lf 7600923336363444011038) (lf 532529) (lf 532529)) (node (lf 131405666967751) (lf 127557509677160) (lf 131405666967751) (lf 131405666967751)) (lf 1657385143260282928)) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 113262180548666) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 8559955859918876213260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 14563877001) (lf 1143997876691763224) (lf 14563877001) (lf 14563877001)) (node (lf 140200551866527) (lf 8265060184905422045248) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 792723701618835492) (lf 2056347) (lf 2056347)) (lf 3457321))) (node (node (node (lf 1677860873) (lf 3408249) (lf 1677860873) (lf 1677860873)) (node (lf 1333122667527847972) (lf 864793387331960860) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7969930299079227113608) (lf 950367284655325222) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 860233)) (node (node (lf 9961593089371192508422) (lf 94566053412899) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816485367955) (lf 123156845821996) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412361) (lf 6125057697579801018376) (lf 53331750412361) (lf 53331750412361)) (lf 13724918087124272316468)) (node (node (lf 46732801187861) (lf 918813493921284112) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 113263388508236) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777815) (lf 8781442889593360089100) (lf 1777815) (lf 1777815)) (lf 3187075)) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 1004392885984198664) (lf 12953526449) (lf 12953526449)) (node (lf 778319) (lf 855785095410728998) (lf 778319) (lf 778319)) (lf 3309885)))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 1335431) (lf 1335431)) (node (lf 15100747921) (lf 7822320290746845429784) (lf 15100747921) (lf 15100747921)) (node (lf 117111478853765) (lf 1071972719187050508) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 7674647272159237783600) (lf 1925349) (lf 1925349))) (node (node (lf 2885804043) (lf 774698303698001936) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 6641602572536254922782) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1044951123838697520) (lf 44535388872717) (lf 44535388872717)) (lf 1126030764498567338)) (node (node (lf 44533509398543) (lf 15033172035) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740181) (lf 8265069181109560524844) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858284177) (lf 7674638242969750470664) (lf 114912858284177) (lf 114912858284177)) (lf 17114783927)) (node (node (lf 3691192343) (lf 819734305072136208) (lf 3691192343) (lf 3691192343)) (node (lf 3959857197) (lf 7822257255745224917044) (lf 3959857197) (lf 3959857197)) (node (lf 8120901657) (lf 8560226076996030562318) (lf 8120901657) (lf 8120901657)) (lf 3358995))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 810742494416699420) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 950363984912433172) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1044931877821808688) (lf 7852630117) (lf 7852630117))) (node (node (lf 42333143965709) (lf 1335324) (lf 42333143965709) (lf 42333143965709)) (node (lf 792728653582860428) (lf 6715425577628246376478) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 127557510299752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654017630414)) (node (node (lf 14026940559) (lf 107214598504502) (lf 14026940559) (lf 14026940559)) (node (lf 11437512784544503578662) (lf 102266795671606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 882780301003620360) (lf 1744981) (lf 1744981)) (lf 2089211)) (node (node (lf 1261056275853262868) (lf 1143993478646005776) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 69823350956063) (lf 9371846809433940754486) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 6494001601647080685604) (lf 1810643) (lf 1810643)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3260783) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 15033171996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1004407181514620964) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8560226103384309628990) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 139651063988252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105564995944592) (lf 900806794946347038) (lf 105564995944592) (lf 105564995944592)) (node (lf 113813078204559) (lf 134154579509356) (lf 113813078204559) (lf 113813078204559)) (lf 8255348851)) (node (node (lf 82814444134824463330082835) (lf 1144026463994478627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651925142) (lf 139650460008506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974937) (lf 7674584201973245181964) (lf 974937) (lf 974937)) (lf 14093884494345342271550)) (node (node (lf 2080612379) (lf 711652312061558808) (lf 2080612379) (lf 2080612379)) (node (lf 9371810785588751548574) (lf 8265069192104676802624) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 1044936279626416164) (lf 6510321741) (lf 6510321741)) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380184383522) (lf 927847081589604380) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443753096) (lf 1098994318696153126) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108541542600)) (node (node (lf 113809185431687) (lf 12080144436) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213631667) (lf 7084360466799689891884) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 8560027915313891016712) (lf 53331750412305) (lf 53331750412305)) (lf 134706483601589)) (node (node (lf 99516071190675) (lf 6715389541134645952528) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254906427) (lf 139651667968076) (lf 8254906427) (lf 8254906427)) (node (lf 1827015) (lf 1044936278015803404) (lf 1827015) (lf 1827015)) (lf 3260675)) (node (node (lf 10551960982613777399822) (lf 116558433779736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 1004399483054063624) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 8560226090190170095654) (lf 1827023) (lf 1827023)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 10671546511) (lf 9371756720948718764056) (lf 10671546511) (lf 10671546511)) (node (lf 1663171) (lf 1004407179635572744) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 7231916403891613597738) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3277179) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 954873077803057180) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291179273090748661770) (lf 950363986388828202) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449976939)) (node (node (lf 7600770206283894702214) (lf 12483584058) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 9371765739143089799212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223437) (lf 7674593206973476683784) (lf 6510223437) (lf 6510223437)) (lf 1103514964915290292)) (node (node (lf 117110136316053) (lf 100065222246416) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 123159530176596) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 8560226075896518934540) (lf 2023575) (lf 2023575)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 123158188507288) (lf 1143997876692516888) (lf 123158188507288) (lf 123158188507288)) (node (lf 7822338331541218279556) (lf 116010825924622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1044936280431722544) (lf 1990887) (lf 1990887))) (node (node (lf 10403045515) (lf 1144021517400522768) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 98966650126366) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 116010826219570) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523735147)) (node (node (lf 82209907429028706310520840) (lf 17046683683) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 101716973625493) (lf 1144008871808794668) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 7674647250169005228040) (lf 123709085524113) (lf 123709085524113)) (lf 1693419988264583272)) (node (node (lf 10671562903) (lf 9371783738148436525072) (lf 10671562903) (lf 10671562903)) (node (lf 4362444829) (lf 900818889574252596) (lf 4362444829) (lf 4362444829)) (node (lf 15101272217) (lf 6494019607249497178132) (lf 15101272217) (lf 15101272217)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 954857684640038940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 116008409726996) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1044936280565940274) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 107214597963804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 7527091324072197799966) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 1004410481794383934) (lf 61028197523471) (lf 61028197523471)) (lf 7449944113)) (node (node (lf 14026940557) (lf 1144021520219095098) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 116560447045686) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 8781695088973470040072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114816747)) (node (node (lf 10268893321) (lf 819738698689249304) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405495) (lf 864793391090106426) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 6494019616045590200356) (lf 2056415) (lf 2056415)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 3288653833) (lf 864790088797028380) (lf 3288653833) (lf 3288653833)) (node (lf 114912455598217) (lf 122606553235492) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8781695128555888640080) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 89620801847326) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 7674476113383164837896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577880243)) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 123158187999296) (lf 101717107974297) (lf 101717107974297)) (node (lf 581655) (lf 765688909715030028) (lf 581655) (lf 581655)) (lf 17114718399)) (node (node (lf 10671579275) (lf 7822194189957278826520) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 7822338331533634011208) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 8560226089090658467876) (lf 15101305045) (lf 15101305045)) (lf 3326259)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 10671562897) (lf 9371765728147973521432) (lf 10671562897) (lf 10671562897)) (node (lf 97926681079912863791333380) (lf 1044957718224109576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 8781442906086034505770) (lf 15101305041) (lf 15101305041))) (node (node (lf 900803497552822404) (lf 3408255) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1053944578863022218) (lf 1144026463994478620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 116009886122026) (lf 15772278987) (lf 15772278987)) (lf 7449960523)) (node (node (lf 927828394254614662) (lf 12885450816) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852171315) (lf 7600959372857044434988) (lf 7852171315) (lf 7852171315)) (node (lf 53331750363153) (lf 828755799051681800) (lf 53331750363153) (lf 53331750363153)) (lf 8121147495)) (node (node (lf 954862087250813074) (lf 112159850332176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078618) (lf 139653010145376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 1044912086612508684) (lf 8120901717) (lf 8120901717)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 837756396002066460) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 950350790772703252) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8781505959779352690736) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 878307490654584856) (lf 13624500363) (lf 13624500363)) (node (lf 7315234853) (lf 109961766567966) (lf 7315234853) (lf 7315234853)) (node (lf 114912724082885) (lf 1044951123972915250) (lf 114912724082885) (lf 114912724082885)) (lf 13503584176538450182222)) (node (node (lf 79724190736521) (lf 900827139937992756) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 109963242962996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229187940496) (lf 936849886690279432) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1693419988130267224)) (node (node (lf 12282159251) (lf 8265006115321614434320) (lf 12282159251) (lf 12282159251)) (node (lf 1423169371576303644) (lf 7084387493895012302902) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1007709) (lf 828760197903564820) (lf 1007709) (lf 1007709)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3260771) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 12214255644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 950352990869733412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1071961177267748926) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 107215269134364) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 8264979101420431556638) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929432590) (lf 1099000917376532542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7315529777)) (node (node (lf 114910844559497) (lf 954870336271843392) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107859607) (lf 105565599039546) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 6493920523659648335884) (lf 134704470204565) (lf 134704470204565)) (lf 2056437)) (node (node (lf 101715094446217) (lf 927825091356753944) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117023) (lf 7527172407557188288576) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 7231916400593078714404) (lf 1728667) (lf 1728667)) (lf 3326245))) (node (node (node (lf 4899020807) (lf 3309941) (lf 4899020807) (lf 4899020807)) (node (lf 7046832165) (lf 837769590141796380) (lf 7046832165) (lf 7046832165)) (node (lf 128107132035209) (lf 116010826121254) (lf 128107132035209) (lf 128107132035209)) (lf 8121032807)) (node (node (lf 43432789794823) (lf 900814488306286627) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816619602099) (lf 112161729380396) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 828740405888663560) (lf 53331750412365) (lf 53331750412365)) (lf 66528306159701)) (node (node (lf 46731190542357) (lf 9663905808) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897460) (lf 123158724870216) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827033) (lf 7674638245168773726220) (lf 1827033) (lf 1827033)) (lf 2089153)) (node (node (lf 837756402512576650) (lf 98966247473176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 950337595827666952) (lf 12953575601) (lf 12953575601)) (node (lf 1810645) (lf 828759099599880230) (lf 1810645) (lf 1810645)) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 15100797073) (lf 7600923333064909127704) (lf 15100797073) (lf 15100797073)) (node (lf 125907840344261) (lf 122607895674892) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 1044928579286925354) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 123153356161052) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 950363986791481392) (lf 1679437) (lf 1679437)) (lf 16040943787)) (node (node (lf 44531361898509) (lf 13826023502) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852171285) (lf 9371846803936382615596) (lf 7852171285) (lf 7852171285)) (node (lf 123709085573325) (lf 765686710691774472) (lf 123709085573325) (lf 123709085573325)) (lf 17114783987)) (node (node (lf 1677910035) (lf 139647641436176) (lf 1677910035) (lf 1677910035)) (node (lf 4362559541) (lf 9371765743541136310324) (lf 4362559541) (lf 4362559541)) (node (lf 6510288921) (lf 828759097989267470) (lf 6510288921) (lf 6510288921)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 86869471903772) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 950357387842568212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 936845486764720176) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 107212585238552) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 123155906297886) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 122608298688574) (lf 121510062301325) (lf 121510062301325)) (lf 139654017663206)) (node (node (lf 9731956873) (lf 900827140072210486) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 1098979473275912200) (lf 1728707) (lf 1728707)) (lf 8523833403)) (node (node (lf 1253401) (lf 7600977371862391160848) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 7600923349557583544374) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 8560226080294565445652) (lf 1007643) (lf 1007643)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 100066766635142) (lf 13690830876) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527527676485877768) (lf 116010826104868) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 6912794663) (lf 127555697737832) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 116561319460892) (lf 112711552868493) (lf 112711552868493)) (node (lf 401425) (lf 7822284265248361283614) (lf 401425) (lf 401425)) (node (lf 114912858267791) (lf 1071984262045827155) (lf 114912858267791) (lf 114912858267791)) (lf 1657385142991847472)) (node (node (lf 3422724115) (lf 1144024269602144328) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 116560715481146) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 666609717912698892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14093884496544902529118)) (node (node (lf 14564139161) (lf 6346391613663047041048) (lf 14564139161) (lf 14564139161)) (node (lf 140200551833759) (lf 918839885153534016) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 828760198977306660) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 40133852274697) (lf 40133852274697)) (node (lf 1333122667527831560) (lf 102262634922012) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 8560226109437932765320) (lf 1044951123167608870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121032777)) (node (node (lf 87420906365067) (lf 1144008871808172067) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213615283) (lf 11543707692) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 6493992579054663139336) (lf 5436465225) (lf 5436465225)) (lf 13724904574675183108148)) (node (node (lf 83417800140907063963435012) (lf 86871082516496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 9002803818478277361676) (lf 1728711) (lf 1728711)) (lf 3195139)) (node (node (lf 34636696838159) (lf 109961363914776) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953526449) (lf 950350789967396872) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 936849888703545382) (lf 1040479) (lf 1040479)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 15101075609) (lf 9371846792941266337816) (lf 15101075609) (lf 15101075609)) (node (lf 125908377247941) (lf 950340894765252622) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 801737497943359536) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 3020251149) (lf 6715389548831227346974) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162573) (lf 1044957720908464176) (lf 59928820162573) (lf 59928820162573)) (lf 7315693645)) (node (node (lf 26939175837705) (lf 15033983072) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025331) (lf 927836089292013612) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085573265) (lf 8560081958509419560968) (lf 123709085573265) (lf 123709085573265)) (lf 16577781943)) (node (node (lf 2080563219) (lf 7084387473004291375120) (lf 2080563219) (lf 2080563219)) (node (lf 3959857181) (lf 8264979113515059462196) (lf 3959857181) (lf 3959857181)) (node (lf 15101272277) (lf 8781695092272004923406) (lf 15101272277) (lf 15101272277)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 3557138469) (lf 819749693805658140) (lf 3557138469) (lf 3557138469)) (node (lf 15503843527) (lf 1004407180440879124) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 8781695110963702595632) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 548892) (lf 42333143932933) (lf 42333143932933)) (node (lf 96768634470564) (lf 6862999530218191224862) (lf 96768634470564) (lf 96768634470564)) (node (lf 990906280989769868) (lf 127558315606120) (lf 990906280989769868) (lf 990906280989769868)) (lf 7449976937)) (node (node (lf 114910844559503) (lf 1144021519950659638) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327403610181) (lf 8560226073697495678984) (lf 64327403610181) (lf 64327403610181)) (lf 2056435)) (node (node (lf 1261056275853262856) (lf 711652306021744664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 828753601907441700) (lf 1810635) (lf 1810635)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 983068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 950367284521107492) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 936853183346114622) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401546) (lf 774706000279396382) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12886352044) (lf 9371846796239801221150) (lf 12886352044) (lf 12886352044)) (node (lf 131405532684431) (lf 1099009165123027054) (lf 131405532684431) (lf 131405532684431)) (lf 7852679219)) (node (node (lf 10403094675) (lf 1144026468625399884) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729111) (lf 738667311950757900) (lf 729111) (lf 729111)) (lf 115457101795695841518534718)) (node (node (lf 1946378251) (lf 9371657641756916432920) (lf 1946378251) (lf 1946378251)) (node (lf 1144019871287689374) (lf 9371873836529263165504) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321693) (lf 101166076493860) (lf 6510321693) (lf 6510321693)) (lf 3309867))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736873683535806474) (lf 954868679756480540) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1663051) (lf 1099000915765919782) (lf 1663051) (lf 1663051)) (lf 128108541542600)) (node (node (lf 113810124972175) (lf 13087703092) (lf 113810124972175) (lf 113810124972175)) (node (lf 6863008549520194945170) (lf 8264952087519248678956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465169) (lf 738665112927502344) (lf 5436465169) (lf 5436465169)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 6862963493724590800912) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840811) (lf 116562057658446) (lf 3959840811) (lf 3959840811)) (node (lf 2023647) (lf 101164465881100) (lf 2023647) (lf 2023647)) (lf 3293443)) (node (node (lf 10551960982613777367054) (lf 123155503644696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 950357387037261832) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 8781695105466144456742) (lf 2089183) (lf 2089183)) (lf 3506497))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 12819095703) (lf 6863008534118911098904) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 950373879711924232) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 7674638261661448142890) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 1144024264971190300) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 950367284923760682) (lf 13893214411) (lf 13893214411)) (lf 7315742795)) (node (node (lf 927820697673220230) (lf 13087752250) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 837764096744439852) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 8560036922513145774088) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 117110136283269) (lf 102264245534736) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001260109995) (lf 14228062292) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 936825695555420172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123158188507280) (lf 774706000279355420) (lf 123158188507280) (lf 123158188507280)) (node (lf 8412634141899923931268) (lf 122607895691278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 101166881800240) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 107212584484888) (lf 11476787339) (lf 11476787339)) (node (lf 3288702989) (lf 100066161770526) (lf 3288702989) (lf 3288702989)) (node (lf 100344827939109294114947084) (lf 950363986925699122) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735143)) (node (node (lf 10035389090457605750796) (lf 17046683715) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 941365585509941392) (lf 8560090965708674318344) (lf 941365585509941392) (lf 941365585509941392)) (lf 1693419988264583256)) (node (node (lf 10268893319) (lf 7379562399781945344016) (lf 10268893319) (lf 10268893319)) (node (lf 3557138461) (lf 9371846808334429126708) (lf 3557138461) (lf 3557138461)) (node (lf 14564270233) (lf 765693307761541140) (lf 14564270233) (lf 14564270233)) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 1008900880973791260) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1071972719723921428) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1098979476094484530) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017453136398098442) (lf 102265520603164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362477613) (lf 819742001653530654) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465414) (lf 1044951124778221630) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7449747505)) (node (node (lf 114910844559501) (lf 900827140743299136) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771141) (lf 6493893502061884063756) (lf 134704738771141) (lf 134704738771141)) (lf 17114816699)) (node (node (lf 12416393367) (lf 837753097467166744) (lf 12416393367) (lf 12416393367)) (node (lf 106115691405471) (lf 918836586618650682) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 828755800930730020) (lf 1826971) (lf 1826971)) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 7046832167) (lf 918833285130780700) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906181) (lf 1071972720797663268) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 9003056057440805912656) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 107212987891742) (lf 17043571204103) (lf 17043571204103)) (node (lf 92484965266054652776169490) (lf 100067101294636) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8781650092016033906830) (lf 8559919828922833928200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846315699)) (node (node (lf 1220629) (lf 83572547584016) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 12885884992) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 6567833600744187363340) (lf 974871) (lf 974871)) (lf 140204578889919)) (node (node (lf 12550660251) (lf 8264916047727113371672) (lf 12550660251) (lf 12550660251)) (node (lf 106115691389105) (lf 1008916275747618888) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 936838889694953508) (lf 15101305037) (lf 15101305037)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 12953313433) (lf 8264979098121896673304) (lf 12953313433) (lf 12953313433)) (node (lf 97926681115941660810297348) (lf 950352989259120652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843417) (lf 9002803834970951778346) (lf 1843417) (lf 1843417))) (node (node (lf 900803498022609030) (lf 3441023) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 1008919572671741980) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1098994318964588586) (lf 13893197963) (lf 13893197963)) (lf 7449960491)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 7822320301741961707564) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 7231889363602151653384) (lf 5436416017) (lf 5436416017)) (lf 8121147447)) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998013082) (lf 17046683768) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 8781695091172493295628) (lf 5973385241) (lf 5973385241)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 918821190502694940) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1004393986301149204) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 8560172052492199690288) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 116010422992946) (lf 114912724082829) (lf 114912724082829)) (lf 140203773485263)) (node (node (lf 9731956877) (lf 918841538447507508) (lf 9731956877) (lf 9731956877)) (node (lf 1098979476296319124) (lf 112162266251316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 696403) (lf 1044936277747367944) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 10671546503) (lf 7527172381168909221904) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 837769594302578742) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 9002812830075578630164) (lf 761883) (lf 761883)) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 12482723868) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 950356289404665892) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1044949475108126800) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 109964249595932) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288702993) (lf 837756400163045406) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644899552838074382) (lf 1044951125986181200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7047094321)) (node (node (lf 14027202705) (lf 1008913531800387648) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 828743704692031500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007261)) (node (node (lf 119309428007061) (lf 1008889885857382424) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911309471) (lf 9371846814931498893376) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 7674638258362913259556) (lf 2056395) (lf 2056395)) (lf 3162407))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (node (lf 7046733833) (lf 927841584031383580) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906121) (lf 122607895887910) (lf 128107668906121) (lf 128107668906121)) (lf 8121032777)) (node (node (lf 9961376916589078724614) (lf 918828887084204067) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 100617462112403) (lf 113261241024556) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465229) (lf 828743704423596040) (lf 5436465229) (lf 5436465229)) (lf 66528306045013)) (node (node (lf 46732801155093) (lf 810727101253779472) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992472) (lf 13422755912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1777863) (lf 8560081960708442816524) (lf 1777863) (lf 1777863)) (lf 1843393)) (node (node (lf 1946329101) (lf 100065759117336) (lf 1946329101) (lf 1946329101)) (node (lf 12953575601) (lf 950340894362599432) (lf 12953575601) (lf 12953575601)) (node (lf 1810637) (lf 7674638259462424887334) (lf 1810637) (lf 1810637)) (lf 3244349)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 15101075615) (lf 864774699392434200) (lf 15101075615) (lf 15101075615)) (node (lf 112713432342661) (lf 1044951121422778380) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 1098971775352274986) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 878285499884830736) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 139646433427484) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1004407182319927344) (lf 42336231399437) (lf 42336231399437)) (lf 16846250155)) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987297813) (lf 7600977387255553949740) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 6567833598545164107784) (lf 114912858316945) (lf 114912858316945)) (lf 16577880247)) (node (node (lf 2080579607) (lf 7084369458605781860368) (lf 2080579607) (lf 2080579607)) (node (lf 4362559533) (lf 7084387492795500675124) (lf 4362559533) (lf 4362559533)) (node (lf 8120901705) (lf 7674638246268285353998) (lf 8120901705) (lf 8120901705)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 1144001175226662940) (lf 1400995) (lf 1400995)) (node (lf 13893181639) (lf 116010825973780) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 8781587024572645507120) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 1144021517937393688) (lf 15944059559941) (lf 15944059559941)) (node (lf 95119232770189) (lf 10604183582) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 116011631575108) (lf 121509793800333) (lf 121509793800333)) (lf 131407344877774)) (node (node (lf 97316511015049) (lf 918841538581725238) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638307680295) (lf 12080578612) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 7674701293364533772296) (lf 1990867) (lf 1990867)) (lf 8255266875)) (node (node (lf 1261021641035644936) (lf 8265069165716397735952) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356211743) (lf 864791192066850870) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 8781587009179482718228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 126456052375714) (lf 13825064988) (lf 126456052375714) (lf 126456052375714)) (node (lf 99135754527527676485861384) (lf 122607895871524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1071984267011932264) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 10939727900) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477585) (lf 9371810767442782191646) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967695) (lf 1071984268823871592) (lf 131405666967695) (lf 131405666967695)) (lf 1657384043480219696)) (node (node (lf 3422740499) (lf 954875284275494988) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002017000365523092) (lf 6272631652368769122316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884496544902398014)) (node (node (lf 7969822186296669536392) (lf 86871619387416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864796144299327646) (lf 9371864829330008408128) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810525) (lf 9002812838871671652388) (lf 1810525) (lf 1810525)) (lf 3162411))) (node (node (node (lf 4899086345) (lf 3449251) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 1144016568389681180) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 116009617686566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108541542600)) (node (node (lf 113809185431691) (lf 12080021539) (lf 113809185431691) (lf 113809185431691)) (node (lf 133602810945683) (lf 139649520484396) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523123217) (lf 828752500516749320) (lf 44535523123217) (lf 44535523123217)) (lf 16443662549)) (node (node (lf 83418980840614172431630340) (lf 94567664025616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228341811) (lf 123158993305676) (lf 4228341811) (lf 4228341811)) (node (lf 2023635) (lf 8560090967907697573900) (lf 2023635) (lf 2023635)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581241) (lf 950352988990685192) (lf 1581241) (lf 1581241)) (node (lf 778271) (lf 1044936279760633894) (lf 778271) (lf 778271)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 15101075601) (lf 918817894920978456) (lf 15101075601) (lf 15101075601)) (node (lf 117111747289221) (lf 950349690858405902) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 8781451916583824146480) (lf 1876163) (lf 1876163))) (node (node (lf 10403029131) (lf 878301992559493136) (lf 10403029131) (lf 10403029131)) (node (lf 7315234859) (lf 6862963501421172195358) (lf 7315234859) (lf 7315234859)) (node (lf 59928551661581) (lf 116010288775216) (lf 59928551661581) (lf 59928551661581)) (lf 7315497005)) (node (node (lf 44531361882121) (lf 983075) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 8265096202707324796972) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 792708308456046600) (lf 123709085556937) (lf 123709085556937)) (lf 1144050111280365750)) (node (node (lf 2080563207) (lf 7527109330774125920272) (lf 2080563207) (lf 2080563207)) (node (lf 3959791645) (lf 837768494790950964) (lf 3959791645) (lf 3959791645)) (node (lf 14564368585) (lf 6567779561946705330196) (lf 14564368585) (lf 14564368585)) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 900814488306286620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 950367283447365652) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 9003056039848619868208) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 1597468) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768634470540) (lf 8264952079822667284510) (lf 96768634470540) (lf 96768634470540)) (node (lf 990904631520952460) (lf 14161477740) (lf 990904631520952460) (lf 990904631520952460)) (lf 7449976913)) (node (node (lf 9731940489) (lf 864793393975787578) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 64327135043605) (lf 936823496532164616) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 1261056275853246472) (lf 774702701744455704) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 69823216705591) (lf 7527136375461634375738) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 7674593222366639472676) (lf 2056413) (lf 2056413)) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 17046683676) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614601) (lf 1044951123033391140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 8781587032269226901566) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 774706001822973982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879678096) (lf 918821193455861790) (lf 11879678096) (lf 11879678096)) (node (lf 8781650092566125297862) (lf 5239505895649074839560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691)) (node (node (lf 12013707411) (lf 116561319755860) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 112163071557696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680007) (lf 8560036924712169029644) (lf 680007) (lf 680007)) (lf 17114816751)) (node (node (lf 3959660571) (lf 94568200896536) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287656606) (lf 8265096213702441074752) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6241820749) (lf 1071957877390688292) (lf 6241820749) (lf 6241820749)) (lf 3326251))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532266470469812234) (lf 1008911876090232860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302231115) (lf 950356289807319082) (lf 5302231115) (lf 5302231115)) (lf 15638249672)) (node (node (lf 113810124955787) (lf 12214255651) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 810742498980167724) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 8781388844198808289288) (lf 53331750395977) (lf 53331750395977)) (lf 16443547829)) (node (node (lf 117110136283283) (lf 774698308798349328) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 123159127523406) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7674728317161321299980) (lf 1826967) (lf 1826967)) (lf 3318163)) (node (node (lf 10671579287) (lf 10201530392) (lf 10671579287) (lf 10671579287)) (node (lf 614467) (lf 116010825875464) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 6567833617236861780010) (lf 1826975) (lf 1826975)) (lf 3522881))))) (node (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 12819095695) (lf 7084369463003828371480) (lf 12819095695) (lf 12819095695)) (node (lf 46734412161093) (lf 1004417075240370184) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 8560081977201117233194) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053936882281627786) (lf 927853678659469340) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 950373881993625642) (lf 15772262603) (lf 15772262603)) (lf 7315742763)) (node (node (lf 927828394321764490) (lf 12885426211) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3557187621) (lf 9371783753541599313964) (lf 3557187621) (lf 3557187621)) (node (lf 5436448785) (lf 8781397851398063046664) (lf 5436448785) (lf 5436448785)) (lf 8121147507)) (node (node (lf 810731505810817156) (lf 105562780467216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855786745484361882) (lf 139652204838996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 8781587004781436207116) (lf 6510288981) (lf 6510288981)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 123158188458128) (lf 10603446300) (lf 123158188458128) (lf 123158188458128)) (node (lf 8412670170696942895236) (lf 1071972719321268238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 1071957878195994672) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 13087473688) (lf 13624270987) (lf 13624270987)) (node (lf 7315267629) (lf 102265185058846) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939107644646129676) (lf 1004407182454145074) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449927759)) (node (node (lf 10035389090457605750792) (lf 17047249022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 102266661453876) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229322190992) (lf 855785093397463048) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 13872496543863466164312)) (node (node (lf 12282175639) (lf 7527136352371890192400) (lf 12282175639) (lf 12282175639)) (node (lf 11658630516849915559964) (lf 9371954894725486215220) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 761939) (lf 828759098391920660) (lf 761939) (lf 761939)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 94566053412892) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 1098994317488193556) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1044939579503476798) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000834017453136196747268) (lf 107214866432028) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 401453) (lf 9371765731446508404766) (lf 401453) (lf 401453)) (node (lf 100948774286038799349235726) (lf 1044957721847988286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7315726417)) (node (node (lf 11879456905) (lf 918841539252813888) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669491) (lf 12214796342) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771093) (lf 7674485122781442850828) (lf 134704738771093) (lf 134704738771093)) (lf 16846315707)) (node (node (lf 10268876937) (lf 900803493189877784) (lf 10268876937) (lf 10268876937)) (node (lf 140200686117051) (lf 1008908579166224442) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 765702103854563364) (lf 1728715) (lf 1728715)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046750217) (lf 98964099989532) (lf 7046750217) (lf 7046750217)) (node (lf 119310502109321) (lf 950352991003951142) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 1071971067906326608) (lf 1908841) (lf 1908841))) (node (node (lf 43431850270727) (lf 810742494416699427) (lf 43431850270727) (lf 43431850270727)) (node (lf 92487031319406406334308386) (lf 102266124582956) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1712209) (lf 630578721870413832) (lf 1712209) (lf 1712209)) (lf 9224480056519836713138)) (node (node (lf 46731190509587) (lf 7822104113566684741648) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288703129) (lf 139650862661696) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038938879508502) (lf 828759097855049740) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 774702706844860440) (lf 12550627475) (lf 12550627475)) (node (lf 12953575609) (lf 1144026463994839116) (lf 12953575609) (lf 12953575609)) (node (lf 1843421) (lf 1044925280752042020) (lf 1843421) (lf 1843421)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 15100797081) (lf 837753101628162072) (lf 15100797081) (lf 15100797081)) (node (lf 97926681115943859833552900) (lf 950356287794053132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843409) (lf 101166479147050) (lf 1843409) (lf 1843409))) (node (node (lf 900803498022609028) (lf 3473791) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131685) (lf 1144027563506122780) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772246155) (lf 116010826203184) (lf 15772246155) (lf 15772246155)) (lf 16846282987)) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 3557072917) (lf 8265042159511796252716) (lf 3557072917) (lf 3557072917)) (node (lf 6510223377) (lf 7674611221371986198536) (lf 6510223377) (lf 6510223377)) (lf 8523800691)) (node (node (lf 954862087250813060) (lf 123154966773776) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126002723126591642) (lf 6863008549512073887796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 9003056020057410568204) (lf 6510288969) (lf 6510288969)) (lf 3293455))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 927828389891653660) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 950352989795991572) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 882802291236175920) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 918841536568459288) (lf 1155085) (lf 1155085)) (node (lf 7315234829) (lf 113260301500446) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 1071972721737187378) (lf 112713566560397) (lf 112713566560397)) (lf 140203773452495)) (node (node (lf 97316511015053) (lf 1144021519816441908) (lf 97316511015053) (lf 97316511015053)) (node (lf 1098977826827436180) (lf 113261777895476) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679955) (lf 101164197445640) (lf 679955) (lf 679955)) (lf 8523833459)) (node (node (lf 12282224791) (lf 7600959357463881646096) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 9371783759039157452854) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 1044936278552674324) (lf 1007691) (lf 1007691)) (lf 3375389))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 12885426204) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877828) (lf 1004399484933111844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 114361558204496) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 112163272884252) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477585) (lf 7527136360068471586846) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300559) (lf 1071972723750453328) (lf 114912858300559) (lf 114912858300559)) (lf 1657385143260479568)) (node (node (lf 7674638247921714299016) (lf 1144021520621748288) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105015642841255) (lf 112162668904506) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 7674512144379207122956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16779215068)) (node (node (lf 12416393353) (lf 83570937004056) (lf 12416393353) (lf 12416393353)) (node (lf 140200551866551) (lf 7600977398250670227520) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 8560081973902582349860) (lf 1663131) (lf 1663131)) (lf 3227943))) (node (node (node (lf 4899020805) (lf 3375481) (lf 4899020805) (lf 4899020805)) (node (lf 7046832137) (lf 1144014369366392860) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769540) (lf 1004407181648838694) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 991337)) (node (node (lf 81605370651179753903570950) (lf 927836086473162787) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 133602945179827) (lf 116559775957036) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 7674512142180183867400) (lf 44535523155985) (lf 44535523155985)) (lf 66528305913909)) (node (node (lf 46731190509573) (lf 837748699420655632) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565532897432) (lf 139651399532616) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023641) (lf 792710507479302156) (lf 2023641) (lf 2023641)) (lf 17047486656)) (node (node (lf 10478164980977407000588) (lf 102264782405656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581247) (lf 950349690455752712) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 8560081975002093977638) (lf 794719) (lf 794719)) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 12953264273) (lf 9371810764144247308312) (lf 12953264273) (lf 12953264273)) (node (lf 125908377215173) (lf 116007872856076) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 828760199782613040) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 107212047613968) (lf 5033271307) (lf 5033271307)) (node (lf 3020251173) (lf 94568603549726) (lf 3020251173) (lf 3020251173)) (node (lf 59928820162629) (lf 950373882396278832) (lf 59928820162629) (lf 59928820162629)) (lf 15772246187)) (node (node (lf 44531361898505) (lf 15033172003) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 8265060173910305767468) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573321) (lf 828759097586614280) (lf 123709085573321) (lf 123709085573321)) (lf 17114783975)) (node (node (lf 1677910023) (lf 7379517363785671557136) (lf 1677910023) (lf 1677910023)) (node (lf 4362559517) (lf 7527109350565335220276) (lf 4362559517) (lf 4362559517)) (node (lf 5973286937) (lf 936849887092932622) (lf 5973286937) (lf 5973286937)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 11543085084) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 122607895740436) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 9002947953457562779696) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 89620801110044) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 116012436881488) (lf 990906280989769924) (lf 990906280989769924)) (lf 139654017663182)) (node (node (lf 11879456911) (lf 954870335600754742) (lf 11879456911) (lf 11879456911)) (node (lf 11437260579116744491030) (lf 139650057355316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 7674728314962298044424) (lf 1728659) (lf 1728659)) (lf 13946306040905086091322)) (node (node (lf 10330573011789929414664) (lf 927820696129224720) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956087) (lf 9371810780636921724982) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 8781695095570539806740) (lf 1827037) (lf 1827037)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 126455045701766) (lf 14227767324) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 950363985986175012) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 130854232637548) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 13087211548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751766673) (lf 8265042151815214858270) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532717255) (lf 130856044576876) (lf 131405532717255) (lf 131405532717255)) (lf 1990771)) (node (node (lf 3422773267) (lf 112163273244748) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 12483231802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729159) (lf 6493992581253686394892) (lf 729159) (lf 729159)) (lf 14093884496544365527102)) (node (node (lf 1269787) (lf 6862900447727854010392) (lf 1269787) (lf 1269787)) (node (lf 1144019871287689398) (lf 7822347334334842257472) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510321749) (lf 855785095276511268) (lf 6510321749) (lf 6510321749)) (lf 3244331))) (node (node (node (lf 4899151881) (lf 3473785) (lf 4899151881) (lf 4899151881)) (node (lf 10994520700901422022666) (lf 918839882200645660) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769480) (lf 1071972720931880998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638249700)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619585683) (lf 6862999537914772619308) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223439) (lf 7674584199774221926408) (lf 6510223439) (lf 6510223439)) (lf 16443662517)) (node (node (lf 83418980840616371454885892) (lf 6641602564839673528336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341803) (lf 13691191372) (lf 4228341803) (lf 4228341803)) (node (lf 1728663) (lf 936849886958714892) (lf 1728663) (lf 1728663)) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581233) (lf 950356287525617672) (lf 1581233) (lf 1581233)) (node (lf 1843423) (lf 1071957877524906022) (lf 1843423) (lf 1843423)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 105563720712336) (lf 9371864807339775852568) (lf 105563720712336) (lf 105563720712336)) (node (lf 125907840311429) (lf 950350790370050062) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 855785096081817648) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 878304191582781456) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 8264916051025648255006) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 122607358541872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676)) (node (node (lf 44533509398541) (lf 983107) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 1008900882584829996) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 8781442887394336833544) (lf 114912724066449) (lf 114912724066449)) (lf 66528440393833)) (node (node (lf 3691241495) (lf 7600896307069098344464) (lf 3691241495) (lf 3691241495)) (node (lf 4362510381) (lf 9371783757939645825076) (lf 4362510381) (lf 4362510381)) (node (lf 14564368537) (lf 828752501322055700) (lf 14564368537) (lf 14564368537)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 918828887084204060) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 950373880517230612) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1071953475720282160) (lf 7852564549) (lf 7852564549))) (node (node (lf 80999653353768227677749252) (lf 107214463729692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119165653132) (lf 9371756724247253647390) (lf 95119165653132) (lf 95119165653132)) (node (lf 990906280989720716) (lf 130856045183086) (lf 990906280989720716) (lf 990906280989720716)) (lf 7449976881)) (node (node (lf 97316510998665) (lf 954870335869190202) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 8781587002582412951560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056379)) (node (node (lf 10268893333) (lf 10200776728) (lf 10268893333) (lf 10268893333)) (node (lf 69823216705567) (lf 7600923351756606799930) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 8560036937906308562980) (lf 1810587) (lf 1810587)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 2617548809) (lf 819754091852234780) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013061) (lf 1044957720103157796) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 8560226106682844512324) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12886352016) (lf 9371954882630858309662) (lf 12886352016) (lf 12886352016)) (node (lf 8191291231262545068174) (lf 6493884492663606050824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147)) (node (node (lf 12013723795) (lf 1144030866671910996) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 113262583201856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679959) (lf 6494019602851450667020) (lf 679959) (lf 679959)) (lf 17114816703)) (node (node (lf 3959676955) (lf 6715389545532692463640) (lf 3959676955) (lf 3959676955)) (node (lf 1581121) (lf 1144019866925072448) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1098979475154960420) (lf 6241820701) (lf 6241820701)) (lf 3162419))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 1144019866924613660) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181279307) (lf 950357389318963242) (lf 7181279307) (lf 7181279307)) (lf 15638233288)) (node (node (lf 113810124955783) (lf 12214362166) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 9371756731943835041836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 6494001586253917896712) (lf 5436448841) (lf 5436448841)) (lf 16443416757)) (node (node (lf 99516071190661) (lf 9371720687753653223440) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911211163) (lf 13825409102) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 8560172032700990390284) (lf 2023623) (lf 2023623)) (lf 3326211)) (node (node (lf 10671579279) (lf 139648178307096) (lf 10671579279) (lf 10671579279)) (node (lf 1614019) (lf 122607895642120) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 828759099868315690) (lf 1843297) (lf 1843297)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p26824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a061bb827904ee1844001824e896b1dc467b82290c820c1401a823d0f8a21b4429801d001e050475380d90d02343a17ac023001e00743b88cf70452190401a823d0f8a21b44298c05180e14e429e8d3705ea343c69e868702823bac34f42f585660bd475d86190d2a10a425a85d28d03124c69e840d8d0e1a7a0bbc0070ee233dc114831b1a821904182831919de00d411e87c9106e20143e3885b0f3e1f144368853046e30146038ce303da3c5468182611a761034181800f004605440af81770a7214f469b86810c8e109c23286570c611a0630c8681092610a2206c77119ee0c6c6a08641063233bc01a8c05180e0d141a3867d0886119420646818d021dc467b86411dfd0bd61598288800f215c182831919de0c6c6a082ef0ee233dc1148641006a08f43e2886d0f8e216c4348d1907e60dbc0d982f50dca1b5c317861b0f3e1e1c11b8c05180e1bcc29c853d1a6e3c640038ce29e33011c21384290b4a12d423b809d1e2f10e4012400783da05cc00380bf021a0b7a68cc6230c3619da206cd3707f214f420648579a321dc467b825d1a060d0c11b826b10ad0a3e114828f013209dc3eb886d0f8a08f278ac23706860c0c00b82529e2708dc310862904b6005c1814f11846e005400e825b0c460c0a787c093022202fa786c64706d60dc41a28347039a3c2e23285850cb219ea784c59d0b093c1e025854b03193c1618282330ee233dc4d783070622348c6a083430dc239aa781c1e903ce0092780c22d06ee0f8476d4eff8d3e34f277ec1ed146d3bee0f3838a8ee71dcc0044ef98dc2350277bc6950ba51f7e2ce85508f5b21f43ef47838f061eb277ac5cd097521ae37981770efb1df44354ee99dd21f7a779c1c906e13bc61ff84289ddf01942c246798caa19e2776c85b10d13ba643e87ea8ee33ba43b84eeb8926036269fc05f04ad215e12a865b1a751dc63b88d3e8f031e0442b4ee99a7a1dc468c86490d9234ea773c231009a193c1244d3f9a7a34643648d3f1a761f3e32a86768eef1ddc3e74ee58802018426d865f08813b8e318802504a218c4012871b03620d72761c01d04fe0c023b8c7711d8634aa770c00b001a095c31082869dbf196c33b4edd82a60b9276ac2311da93b6e0f6809505360e9c13b8ed99d721faa76bc231048d3b5602282469da73ae43c24ed187fe013432784249d971d8c3b747a187fe013432784268efb1df43d04ec78c4219da75cc87d0fa9090e1188242897f17b425f477184620adc1588d3d19c6343c7638eb91a6e193c3b882488f37122425d47719d7234dc3278d3d056e338c1588d0f1d8e1a1c14683051d9633bc3b88d23063e350431c8cef005e07b404a8687051a30143cd8ecf8d3e031c766c8550f1320dc3c4479b87fe124c21284290b3a17ac2a84771805e07b41ff8095045a0dec0a9827d0faa1dc43c2879b018e05dc249853908513b2e1918d2a9d730adc67182b11a1e025469e8687045a0a3431d849d1d723b2c691837b04fa1f543b888510d3d3b2e01983f9063a0c7c6778d4103da14f4063840f1d931e1c400c86d10013ae615b8ce3006634f424e863b07f20ac46878ec7012a1a1c116828d0462092430d864d1a821a7c42888530ee21ddc3ea880104fa103c1b9837b0a7a348c75c8cee9d8f0254343822d051a08c40078027009a08fc0248d3719de0fe431d849d03da031c3c287870ee21ddc3ea880104fa103c1b9837b0a7a348c6a08ec58dc20c02761c2311d8234dc761800d004e01140248ce319de3b141228305062e0c946918d41045e054c36d853d03da05dc3cd87710fbe0ba41b9837b0506343a762c04919de01146718027001a0fe411886190c66193469e8d41093a14f420788010eee1e1c1438d0f012a0a7c0f680c69d873b0469b82310486091c1828323062e0c9430c863319de348c6a081530a7a08bc36d86f310ce1dc43ef82e906e60dec1428d0e9d8308c4026864f048d3afe43687c49d7b18f401a823c9d771a5c05582889d73057418048498eee212430a4eb7814a3ad6349828697c31e44084c8890f6d041e0838015021126ce370831f0e0526be67b830f19dd26b64d7850d09fe26b24d7c9b3135a13b44d749b38a0e13ec5f049ad936613cc4d64eb38ce22c42758c0ab0ba53abe38487291d5b0f8c43988750ff1203e43b867f90c6203a33ec67f0c2e19f2755c26504ba33e2754c5f70a26121426f4e878bf23a1a753c09f0566035a232c46508b21612752c6930d693a8e34a82869ca73a8c36686cb1ca53a8e71186c71c493a862fd83dd18b13a7e74e86b088f339f410481e3004911ce23c856d08e53a76348868f0ba5122e24585d30d1e139274dc5a503a93a6641d8e97910a208a74ac1e3015920962ef854103de20943d9c8750f653a4e2ed81ef0c063a463d8888510753a3e23e84a09d1b123427247658bf616143b285d29d1717e421a84850a22137a744c5f70a2e3a1e21a84e29d0b1cfc3a746b98d260a2a35bc6b90c421ada741c7b711121e8a740c5f503be1ccc0fc8e7f8eaa0e263df884311210e1e1c485d1070d39f60d481e1041139ee16a85071cf302e40924e778bea07647394e758b321c92739c3b51cdd39c62f785870bae1812737c19f03ed34fe69f8d3d0d7e3462736c5ef0a1e164c30440a18b26180204ec09d0142174a735c15d05fd) (q (ReplayFast.packedGroup 6 0x6140be80249edb17f40d781e504113dae2c0857f06b13d162c885ef0bb61814420884310f21c947a28f269ed317ac3a74f67817207ba7b2c4850ba53d8e2e784bc9ec305ec01248058b2239c437788049ebf1edc44381f70b661d521abc1b90c221c921aac3550b060d5a7aecf330e4139fe73f81f69eb716f42df838a9eb307dc3f5c7eb07c5041e26a81069eaf0f3c69e4f559d2e21c203cc07f00f200927a9c8890fc93d466a0886e9e9f10b4415c8891056159a7a6c7130e2e18c27a5ceeb07c5343e2d98d0e8aa3167c2a847fd8ffe1ff27a4c88f103b218c40e4f4780e606ea7a2c1650dd20cb27a1c16b03713d062c885db0c093cfe2f7870d0e660ef43aa8ea70c093ade75b838c82ab0ce419f815505d13cf60c185509e77165479cc66d0e5118062c785090c013cde07d8e8a9e6b02740124f338ac2114a798c073036d3cbe32482449e5b163c28586029e57176c67741778a6205da794ccef032a21140fb87c18ffe1f023f3c8750fcd3c9e2ed859319de06e4792c83d1e4721d43d34ef38fea1fec44488430f6e21040fb85ad0c091f563ea88868e873bcc3db47418e861d043184f218086061c00e80dc9e3f17ec3a283d10ecd3c7607d84de9e3714c42f485509e3314c42a84f0d88221532785c5310a993c1642188409d071ec43d2408f9d0606e2046c08d0016023a77fc2eb070d3be6175838a90d317cc4344ef3911220e2434c605107222243db888710d12be62c6852d15f13bae42088430ff53a9e41c8d419112221a69ec2eb06b134de08781ee9a6b17cc38883b70ea9343e2f9871107821d52677c5930c09208e21a84769017208c442880a99c714b42c3854317333a647384af98a8606e44d7c823110a1e92434c1f70aca1d523dfc8430f7d215e1d681f68f6322143d848058e4a1fbe420884310f11fae3db87d591121fd23e6c1a70e320d623e2c5e90822153a3d5c5990375199604f8eb48cc7199433185848f3f1a4c359415184660dac1a685850cca054236bc6290c5a058418046818c5a188402c82568c6f010c06e461190f2152642187aa896b027c06b44298c8a19da013c647004d000e0018d2a81bf02a42e940db81b6003406f42fd846e0bf2207c68d05f50fce32d8d3e870b01742c2436990b61fba17ec15d06423b1217dc09904f505de2f1855082a3019412b402788ca19d2003c0a5050d000e42b83f3004e0d0c68183411a6a001c17c8347068a0bac19988570ee233dc001817705f6343c3b889af19de0dcc0a887c510da1fb457182b319c607b41d541518ee233dc6778035135e08a46028c0702a10bee3b88cf719de00d44d78229180a301c14b82fd10fa1f0c0a8c23d05f6190469d81511a810bf63e687d50d01000e3b88cf70452009c1998d3d0556103c3e1887d0faa0d0c68183411a6a1f343408d0f000e0e1417582f705fa338c01887c9106e20143e2886d0f0e214c31e8369096a10a469b849d018e000c34f8611049d10a6025818c86d31dc467b80311a7a18f429c83691a6e152c2a4874e881f1dc467b8027000e0bdc175840f00620bf4671440f8ee233dc155863d004e001c17c82eb04523014603823d05f60c4469d8d410c8a3c3438186770cfa151c32c847086d30fe424e840e85fb010c0e4818682a3191457c40278ee233dc69e82ab0ee233dc0138ce30062054431b8d410c82001c1b9823704520da411e87c50f8e21b442d87ed10d20eac0f684b519de14e418c8e6b0dae1bca013cd3d0ee233dc0a886371a821904003837310ae08a401382b31a1e0da417e8d3d10ae009c1598d0f0d0e05441b4877119ee001c1b98229000200d413e8cef0faa0c6443e87eb07520f7c1b5402782a218dc11b877119ee1e7c0138039006a34dc67783ff063239ac30d86e50e9e17b42f584288f3f05441b4877119ee054431b8d410c82001c1b98857045208f43e2886d0fda0ea41ef814105c10bf634382fd047918de11b831b0dc20bfa2a9c837100912d60f68cef063207240c54369846e1dc467b830506223be417f4315846e346417f42fd8f8621f43ea827885f71dc467b8637045208f47828f1482a312d40a88d3c85eb10dc23b415182ba1dc44d78cef001e0074003837310ae33dc114863d1d7a1f1443688530fda0eac0f68ce302823a9c06c8d0f09261032003c85707e6215c3b88cf7000e08dc2a982fd0dc2350417d815d19de0c5425a82290c8200d411e87c710b61e7c0b0815106d20db40f681b319c60bd40ba45538686340c1a38345000e215c11b8c05180e154c6a086e11d8a05747758b991a760fcc57c4b998ee2098467b4af986e21c0c2f58efe8aa70d0469a8347068a12d400388570ee233dc1888f0b1e3234ec524877119ee0c442a98b9515f20ddc68782b319c607b47798cee8aa71dc467b83110dd2301460383970cfa0dc423285a5039234dc2a98cef0a7a2e6278cc77119ee0d0c78ac2611a053c2e1f988569dff167c785854e9dd71dc467b864504c234ea1b4c4b5000e08dc3b88cf704520bf417d86e102a205746a08cef0c8200d418a823d0f8e216c3cf817303660da225ac77102ee33da003c77119ee001c0bbc2ab1a79001e3b88cf706363504320831919de00d41828857046e08a411e87c310fa1f343ea800702ee12d4181833306820d0c69a8d030d02343c159809f0505) (ReplayFast.packedGroup 6 0x39d63868e749ce717d473944178bd6105a207c22d081d001e11a80069a7f08cc69f4665846a19924d9c64d13653b1611b8ec49f5f19847524ea3846a3a8a746c5f91d191ae611a86b8849708c4125424984620922213c3ff084d1b9e29a86e682c714dc0b142458462091212dc23304b50a0e11a828284af08cc12b425584660952129c23304a5155629885548a9f14c42a7449188061242211c3ff084510961ff842489bf17e426f444188021102145c23505150a1611a8284851308d41444287846a0a1a270c5f909c113762fc84dc89c717e427144e58bf213923b3c5fb0ecd33de3b88cf69a47000c6914301846e0c02181c23706050bfe11b82fe9cd708dc7354f6d879a3db21f9c23307e53aee11a8eba9cfb17f473e4b138a022c4a7d6c041010d08262fe82089f5710dc2c240a18332164c2f781bb1e4a02827d4c48509753e9e01d8086882f14c437d84169f4b17e421a858499df0f340d783588a9b17bc2a6484185a61b4a405c80b089d1e9e2f78cef108220f4421887510f21e9c7c44f2b8bde3caa393cf550e4d3e262cc80770ce63e227d1c47308e2191432c86768c0b17bc3024fa18e1a1c927cfc1bb1f3b18443944f9b890a179428984b69f3317d40ca81f69e5f08c47974f978cde1eda3eac7d507c53e560b28f189f27156c3db4f918e7a1cec3184f8f8b7e17443a7480d90ea20327c6cf2503691ed63ff87b49f132c6c0dd415582aa3e245744f8b872e2c127c4c39715cd2c5e2748b169f0f1ca44378887911217cc44387548fc321b43f04f858fde1ca27c0c7330be60ef4388875490d3176c39981dd077e21a42ad85591cfd3d7e0a184b69be301d46f84f438b221ccc1df88689e3b17f421a85191e39349e3868728962719cc03a8b03880e1152123c59f048d150629685408c6b11f4252415596060554574863503b21da457a83b905a23d642ad81951e86279a588c16b15f12c0e31a85a302aa2ba42f385f703b21da458882d104320b844bf8b130c1e3d7c2ad8f59075a0ed46938b029eb317d47ac4f5f96460b4433781d90f6e0eb41da8b031626168c2f385f71a4f2c8c33782d10e7e0e8457f836305d6323c7b5874f0dfa3e023dbc5f507c61fd43fc888910ea1edc43981f7163715943944b13964619bc33e8f8516252c4631a815515d217d41dc82191a4e0b84588855b0ab23d7c44487e29623349c1dc81d90bea3e1c4be8b110fc622243db8f8903f2145c0748b1a9f1317d43db888703f207dc07080e90aca2c6c3ac86a11d0d2c4633e8b111d6614343078e309f0f349c1dc8f429f0b01d471181cf1a3537c66f88f83824e1e4e40688750f253d9e2f08f669f03069c2c2871b0cee388c0e784769eff0b441f14f7d84620caa7bdc407089d3de602481888c6b18d4578425987721c242fa81950b3209647af477b801220dc3bd484f879e213a31ac63515e53ca62ed81d91d6b17d479442478dfe091a31ac15515d207c43b78635044539be11a8eb49baf06540dc46359bae39bc42786348aa314c42f5855090af17d442b4f7783d212242e94e6f875a0b443f248578e0a159442b83589baf17d47a0883911121edc73b8ae49b2701c40dd4d078bea0f047374aeb8a5a05942a1415582aa2bac54b48dd8e521aa446e88768f2f1ffc3cb4cfd9a8633f41308d069033222440c4aed8caa1ac2575c20f03ca364c39f8ae90426375c7a283710bce17dc69382d912ea323c2e9860f1c4213ec2838aed090a2baa7a2c73f1df13d0e3378eae9baf0dbc69382d91c3e1da46eb4d9395d2083c2f3873f079a0dbc10982071a4e0b646c98d27191e17dc3078e2112ea044c08b8d671a2e02740dec03b01ad06d60de855b03693cf6296858b02e21bbc2ef85429e1b14c47864eb7817213bc09247c58a621f126f8c6730b2a01d421684f508a5375e57283b715e9349e167897491bb1b4c430c86310c115360cc8f2682ab05542a68a96909f0bac3e647e58bde3dea2a6c7e515e1105e20b854c8fcb1cfc1e881e5071608dc427838d15e60b8c46e85ef1e8220f443a87a71082210c43c883911121f942c88ae513ba1c347bb872891bb08dc2fd81e507a2068c10480a50bde3d04420884310f2164414386931e3e1c1446dc66f0e511f7e29885eb0dfe1f7a427c7191d6e3c7a0aac15515e51f8e3fa83e28cd716347a142478a6217ac79e415595ea2ba40aa8a970e7e07941c5823705c6091c175863587422b8a123c247076e2b92123c7090be618d41b78247160227942cc819906761f9412cc8890fea21bc3d183e30e5209bc0dd42478b223d0442088430ff621e41f1872904de09941358d271be2375c02c8259007e185c12346358e1217cc1058af10b223d0441c88411112210c3f287fb10f20f8c39482cf04ca0ce44bc415582aa0f3454b4155875a1c242f983731e8a236c46e8a9f153616447a088391082222442187e5110e1fec43c875507420f8c39287290e5e1cc431a866b04ca18540aa884f0fe61f8a7a2c3ad0be63de444487e51efa0dbc38483a115e22b944ee8ae303320cec1718f449efb0eb42f9820b12ea2bc41678f7b9e963d027bcc8391e822bc27bbc199067a099c0dd4f758bda1d3a3e6c3630f993ade3a283cf03ca3adc7b64f73877e39fe2f98e7e86af16641ab47b38bc202e43d387b303dd3dc67aa87249edf))) (q (q (ReplayFast.packedGroup 6 0x20ec74b854107f2150c57489790ed6277c10889e5042225f43b58b2311e239c441e8f2310761ec441c85ef079205ac43f81b50aca064c0cb806d15362c1439f81e51eda1d241c6838b15fa029417b818b07ee0c446d38d9f02363534590c04501ad27961b089e5163e2c8457d866f20be3cf4377872693cb05ac738887f107a159479181b500e225f4402897693bf28dc578816b1a1e277a04bc3f91a82177c29681dd0e6607bc3cc87530066025c24a89e49a1f39c441e866f1635277e550819510fd25e651b89df12f22772580c0a5004925e65748af1042239c441e8f2312f205ac54fc07103692a6e6a085df0a5a077439981ef0f321d4c05c80b113cb1aa4351902e92f340544bc49df95d208844ef89e5153e2c0480a87a302123504687876b1641277e73888391a8204245748a9b13a6277c687876b13d12a6e0868ae9153641fe0b5887e8e930f243a448138d46204a83ec09f050d41ee7f48838a0f3010477850778806174a83ac075024d41ce4228797024d41c62eb8602a0df1d0c738438987121d62836c485097941ae2c18208a0d301cc33681baa0cf19543228630a0cb1a5c05582869a7b15c42b783c31a79418e0f28f449ef30bac7a2832d0656056c7bc50618e121c9282fc709163d417640985530815416e17590598e8a0e2a82bc66f0e55407e074901f099141560f88220a01303a40fa4b1d83be402254dc199032a25e41088a9a93c741544f18593163941562c6858713c9028603880a08f9708f440387ca8d5b1abc35686309a0f0764683505383b207da828c4410b09409e81381f4a09f0c3c6ac4eb79d6e1afc252504d8a7a1152825c489097941263e0887a9d233a4430250478e8a1d9a822c519208710d426e50418b5e129281fc047084540f62e784baa07710b476d50398bae161c27e84071f8d3f267e48542a06f19cc6935035a00a1d3a23fc48108fe3d0a7aec0751eb940ce17c86e6a06315b42c081d4a05f120c004502d890a1392815c64f1de140a640e883ea04f158c263502589d63b6a811c3bb03be3eca810c6a9099613242b1901f8b6207d280ec4350a4d406e1d686a10ecd40663d881ee9d873c94761501781723fc280ac1990cd5404e25b90118b9a1d3a807c405094140360748846a0171a843a95009877e3e62803c4c51e921d4a796cf2d0a851de61b48778a00b173425e50038c1e089a800c71907a61d9a7fcc7091ff13ffe00b81869ffb3e442e94aeb8dd22baa7fdc1b90aca1c927fcc6a90ea53fde020803b097d3fd620284b69fe712dc02384269fe317843d887f303de16c42504f719e7a1bbc7b84fef890e12da177c71505de1b9a7f6c5af0ea53fae2d987549fd304246a08d0f9a1e341a7f3c6e91e311d260f282eb1eda0e2c1c38749000d18463848752888b111439041bb837618446934fe583ca08227e0c1ab1f813f8e0528e6e9fc31ccc7efc7090ea93e563748f949fbb10d426f4fdb8e721dba7ecc489097106ee0cc81ba9faf01042114f5d8cda3d72441c1b111053f560ca81d903e93f4e74c853e9fa3176c30281d910723f3e08481f49f9b3a9c3024fcb8a823f2674b883b0c093f1e2a08e971076180a405c5dd080e202c2a04fc59f8a1d9a0d4c1a900493f1635084ca9f87164c3044fc185da058a7dfc64b08493ef67aa853e9f77121426e4fb98352058a7dbc66104b53ec674e86b49ed7155476883309e871dec4094f4180061dc41954f3f8c8e109258dcf23102e166458d866a9e5b26bc0db4ee19ed611c276ec8171dba3b8420286e90aa93c9e026864f04953bce3f786089dc319b43954edd901a205c336844f0ac21ca276dc47d09893b0e2ed8fb09d7b0bac1aa4eab9e163a8602584249d27121426f4e818eea1e1a6f8c43508dd338e02a805b09bd2c4e01e80410a9d22260d8888580b61612441c1ab0049220627a8df090ff17bc793487d8bde3bca43ac22d1db511e62fe8478904b14b441248738bde3a4a436c1df1e85218e2c48b1290b7175c671484d8b223cfa245c5f90915212e2fe8ea0908f0efc74048438bde3cb241bc5ef1e810bee11582fa906b098c7554833803e3b0a418c22f1db91ffe11a8ee0845308a475e41f98bea07e2304c5ef0c110b9e11782e685d308bc17442e5845e0b92127c22b049d09ee116827a84ef08b413b427d845a09f213cc22d04f1102e1fc840a847b08a411e44c78be2131a2a1c52d0a8514fe296853e8c0f17bc30347558be61d520fac5f503e907ee2fa81fa8eaf17cc3ab47538be61d4a3adc5f30eb513362f884cc899717c426544c58be21312264c5f109911f4e3ff87d29013210c4044811908620423bac86d0ee91e76436879c8ee721fc3b9479590c61e523e8c8630fa1159e43a8566902f21d4439477f910a1dfa3f9c885102d1e66444879882b322240ac44838fe6120a403c7f3100d1e3e41b878e8e6f216c39b482d90fa20b23c5c87d0f151cde4418736905f220439b461590961852416c8470c29204e42686148b6b20cc2da4809906a16d23ccc82f0b691dfe41885b48acf20b42b344839026120a219c809086505663cc815880131dfc00447798ef200223bac77500113ed63848f738e66077c7b946018bde18027d9c19f03ef17d40fb4fb18b26180e2f7860282bf0c6c370815f068a0bfa786c59d0bd23c323acc5f30eb1) (ReplayFast.packedGroup 6 0x3be48958cb29097212c2bd857d06ba0d6c88b90f0909700d42e185b70fdb0c943a74319832a3e7a01ad13305860ce401a836121f500d689982c322320ce414685fb0bfa212c12e831907ba31bc1f08034863344cc88c884b04ba0b0c19c828d07be447401ac3050b8a170c63790f906e60e2c1d4831b06321fb463d8c2d1d7e190401a823c909744cc161833907ea17ec2fe83dd225a212a88ec2c307ce0ce288cd11904aa094c32d8059223a317c5f8c26f17e14476135826922394466161833906c20d2477c912b18b209ac1348cc72232300a89cc031047944ce89990faa26f198412a513387ea44ca89ac325189d44ce1fb8c908fe31e243f8513194ba1aa452a405f80be094a897c38b21f244c2892d12f224a302a898cc0304de331a897c26f197544ae893912aa25b0f84895c5fb0bfa2d9c8858ef922522aa41db8aa4a2530ee41e08b3aa24f17ec2fe912716b20ee455351278bf617f41d883b3156d43f61df8a26a1f317ec2fe90f9156e43f45a4512584de2ffa891c5f70bfa088a77cc5c50b863be2886c02f03da4432890c65b22210ce619c8c55192209741348c6d22322ffa88fc05904ad447612a82530cb60164605511b80b2094a88cc0590cb6095a88bc5fb0bfa0df41ed51159a6e02fa889c5f70bfa0892888c257003618c2887c5c30b6e1d3a886c789017d0946128835aa21717ec2fe910996962aa41df8b66a20f1864145510580b2198412b427b813209ea346c68d04f5440e08680d8a2030f7c3b750f18bf617f487883dca1ff016401250fd87762d6287dc5fb0bee1dba878d0f107b543e62fe8a08a1ef029435c50f583b2176c0f750f383aa088a878c5c50b8643c2838c58720e143c6175838ea1df198469f4339997632441358c54866f0ce42b28336a1db09ac1368d169d930cac2a58328818300cc2058ec9018143ae032805f09bd43a62318ed09b5743a46d5830f1ba543a618483071b3d439e21684f1098d439637082fe9ffb17b47fe50e388d2191c0208426a1c3056c0518024a1bf163c30450dd80be3e522abc5570ac6180c3a181f6a19f0a14145809f05812586020864708d210924aece4f1c421b247264957856a011406e49398cda233246bc16b0a9922ce49c88b312ba255c46b90cf12c1436e6ec8d2d04be37d2440c0e911014366430883e9b7317ac2f68ef099ff110c33a4cf199fe09ac132826f19e133fe6dc826d04c233fa6dccdb919e5435e32683250e0543566ba8e6b1aa13ace3378eb2a1a70cc40ae8302a1a3434414d82a91b8d43466b182971ab5433e28181991d854336006801d0311432e0058017031143260ff80a30201431e0e38086a18b006400d8f4ca1871e5c4224129817204a2860c5db217542fe3268244a17b011412148f191e21ca26dcc2671b7142ee2c8866f1f0a181285cc09d2122035a393c66f0e4d42de021818ca16b195c38e49e58ea223bc4f250b38b221812858c1650f8942be2ec8602a15b17642818602a15703fc07e8024a153027c06c50a7809201342a750a58c4a18ac35a507b8c321ad27cac25b0e2e19843b348e7833e1c342c883c111ce3ce683d86049de7205c7918f94867b16442848ef31e7108ae115822f067940663dc80b90bc24062851c599037141a62cc90689f2b16647ca8e74a14316bc2624f959f2a06e284dcf0b21363c6284fc1e50441427678c8f0b02ba426e0258186a13316f42df838c87130f041c48d06a12f39f484b820908f2173c21e84dea12f16040d684df091a009284ac5cf04111f162ce87c4a127188433a50918086011c2a7508f81360412761cec30cd542362c98604a117173425b506fa0de3eca844ce750fde3caa843c19520fd421631487029f93175c7e44fb983c23ee2841c195012d420601d80d8a0f313ac82fc47d099140be37483569ee3162c7b84f518d521d620d4c1ad03513d3e0cc819514513cb6386870914dd3a662f88f4e8e4f162c39385429623177c0cc8b109a9b07647cc4d379d7e1e1a57ecafd05420a5c1548d5e95fb2bf46ab829b1b852bf614882a51aa92bbe311870295370124125c64d049528265048aa5077e2ce2504c3bd07822a9a047c195011e3e624f2c7111411278e7a8872893c3196432b858493bf175c2a1497f9eaa150a3bdc77b0c0525f60cc81b892f3101c2a049778e4a23c63f7860291df1c243868a0a91db166440b8f230e5215940dc48eb801a0a1a474c09904ed239e2d685ab1cfd2266140863090db3d447c048218a1e181a409d07908dd201e0b481b88f6b0f0c1758f5a8ef7221c41c477990da27820c7ce991e79062e0c7800f0315076e28280b910e501b6574876d00d9064e0ca81d90b1a05ac2ef8f2d0a86208441481090f6a34dc0fa406d80da2bba058c3f71b4d025e0b4887e80db27745788ae9146e278c4bc876b13be084403685df02d639c441d8e970a86150431f86eb1ce220ec74b8f3d07f220f479187b1107235042f7816b0bbe2ba443f81b5163615940c9819700d200b4333866d0cd2025c1b9874912ee2bfc47380b0812f10141fc8d410bbe201c0ed81dd0e66025c0f78753113223ac05c86a908e623b428888ee83b725ec47480b183b607bc1d480b10ef1076e2d981db0ea61dec409480787f225fc4798b0703ba07bc05c80b10816201c004406d946e05ac4f185df1ce2)) (q (ReplayFast.packedGroup 6 0x46be3d591ad8ff20f8a7f5c5990e120ee47f54be18d3a12923bfcbe1024915762ae877e9f270b443378f928f57205c79187e708661eac133833e87bb0e3c1ee838ca3571bec78c51a9876a2d128d3c6fb0e9d455e0848d4122ad3a1e28c8e86904f2074413514f808a45f238ec30f1bbd18be312862f0e3a453a30ec61d0c4a19d26a1c625080218ac2018d42a34b187c3138676a347026c02a810092cf01d44b3502b809a40aa8d0c66f0e121ccc1df8f869d8f1864763519f864646760248248a3371a7436a4feb8e4a21bc0848d411fd63e6230ac6eb0c290c660388318a33305948bc50d3a1a60caa8cbc2d31c4546560ae8300a327456450049e38e123f7c33789e280c7094c12a80630cc5464612b806306b1394635f8e50a31f02ac14544a988723c22251c4a30b5212a28c6c6ff1ed5385e1848e16837701c433781ba9e7f118479f518b90c21ea272bc15d0715393e7128e570d8a393a8c4c56f0ae20d628c3c055010d3ba632682b71da90e9e77483a6a30b0d3c181518386aa0d740d58300a30315ac2e950af89d642ba8bfc27f071945f63268248a2f72e2c1df8b54a2f31c3440b87e71cea0cec37482e3065945de21e84e4a2b31c248ac51758bf210d47844fbd8ce617742038fbca2e708fc1605171877e3f828b7c5910c0a20f440b8f231ff5407623a901d08e545b60fa80e109c903d621a80f4a2d701640444fd389fa101c7e98602a2d3138427284350a55459e2fd87451d620e327b5cf190b3a3daa842c619210945961188328a2c71bbc2a151618bb242328afc64d0e9d4576792908ca2b71ba43a75159832a3dca411c5a10a2e208a443c3b9110e156c7574f9383be0ec47c981df07623d62820c5ab2081221e38483b907c63d643fa85b3110d455e7ef85b31f311f561d987d5225545563078e20a2a7166439443198b320c628a8cdd1052e382266bc70d0e122eda668cc9d19a21b0c66b514f880214cc2c2514d8d3a1b428a5c5d90c0145262fd85310bd61ce404e5147819603440124fbd8b163ef28a2c2f12281450e6b9853d1a9545060d081629b97372c1558e2ea27f11dc238913d8c8e3bc2612cc25184616124dac5070a0613b44da48dd8a5a17743bf48d191a2234c01248c191862304012472b8e122372391c7230ab21caa7decfbd0e5544ee19883290dc20c0a89cc5191fb944d638487330d52401a899c5dd12f144461199110a24308cc89050c78bb63ce2729c70d21752576729895c900f06644034d938b32364a82bc59920ad06ee2cc81ba90171624405505b8c8a1f3a297c03d218d120e1e7905a8867166469341598a5e05621fec3fd09050fee1fd84329937192c64d4957813e255a897c03f048544b605282829a7b0d8469e5063879a418a7e3c5870bae3f1a64fc59b193d2a6e1938a9a882f167420b512b8e660ecc7ef51278d5242843ab4f098a623c22262c4f1085a13127abc7191ead016e02d845b0881439e0f285fd0e7e17b42e94e6188fa439a708ce11052238ca6fdc6250c3a19da6e0c59b0bc63c2a6dfc4030c561004312851b1b7d33f61ff84010c4a18742d085230cee11ba678ccf119fa099c1368dc09bdf398471886bf1cc536fe35984dc9a871acc2724d058d52249a678cd431bf6097c6f4483599e237bc41a8dbf04d234123aac3bf0eaa44962b281f6a24708e415590d086ff0dfc2e9511da19e0aea88cc5fb0a66100488ac7192229445e39f85d29bdf33c468d8dcf04be37ba88ac1a70b09444e0d7835c9d6b256c4a9840712bd03d607a848d09bd327e2f1854e9937152c2134c6d8caa1a3c3184c639e563a9c7c04c5f8b5616cc75a486d8b3221b46934c4f8b6e0fd462f8338987730ec1508c9a9877318c62745b798be00d461d8ae90b6e31b46278c9b8556327a636c03518762ba42db8c6d18c70a9c6314c6d806a30ec1508ae88b6f31b401a8c3b15d2317c2db4c6d806a31b476b8049007e326a62fc3f718bd43c68788286a21f0c741c5510b85060a1400690f0a1f30a1c1c750f3846e08d41c74cbb8d3218c22dbc5c30b6e1d3c1928cba9f3f0a1c1c64bf980b2021a5f8cbf117f132ee7cf82a70542318a636c64d221d31566368cbb04c23152878c6191dad3e7e2e185b7193e1d3c15591349997027c1414cc38c923b52659c13d0449329e3248c7a993717dc2be85fd0ad643ca63dc03f1dad0f7617583dc97ff2ffc62a4c6f893628fa5ffcbff04da32ea62fc03505b530ee1ef90fa9817190489c4bf197e2302c1348c5e97e309ac5f84c2d8062024c609d11504792fe66278bf904da326a601cc9118da097462a484b8cb6016412d4079a24e442a01ac079006a17f42fd857b87de0f7201ad133006a01e42bd85c50b8616dc65990f910960e2a2bdc57b060a17142e185fb0bee17f42db856b062e0c941918f1918260e2c87c8c6f199630ec653826304ca1b6c0a98c03198e438c66180370a7a18fc5588b53170e2e0c434886a982717ec2fe8c128af717ec2fe825504a6196c02c9125062e15ec609c3e907b915ee2e285c3225d01e601a85c30af615f42db807906c20fbc1ac884b863e1d3a03cc035048208c489985c50bf615f42fe856b1096448c1b18c2d07b643c488b827f05020ad48898c1318f630dc0b181d503da22f403c4c7b86c608c42e18327038e0bbc8909124985b) (ReplayFast.packedGroup 6 0x16942f484110f8a147c027847102f6202c0668fd882eb054c29e86db02ea1df4379417382a605ca945c3211cd54a2600b801d02094a1e0ad81eaa50b034402482c0a5070aec3a78e850e7a0a2a478c59111e14a062ed90f50f6220ec303527f8b223f4275bceb724fb430c09247ef8e8a3d9424285750976135482346018b2219b430087ef0e4149ee01f92798c920922932c5370a6206328cec3272339356e0e780869aaf356c6ab50dd8ab6158c2294f959f2a43740d682089c8b2bc45728af324ca2a5a34ac6950511377e72283071bbd49de2c88608a4eb20646a085aca4030594900527389ba138421e8100a4e339bc937c01504ad49b601781ed017d49ae192917ca4d3024c06152679b9237641328dbaa03f07b451f4d5b85420aac1548d6e9aaf356c15382af1aad356e6e882a51ab53fb63319050867f1c4419f4f838d2a0a126f8c5111be13ade2ec85050c0d36c60ad8186903f1c643b345ad899613242b08fec899b20f43848199076e1eaa0fdc4f9203e20e42d68f8283f307ec0fc85630aca16c42d984cd1e921d6a0fac47d09de03a42f080b903b207d440f87b90f7a1fcc3ca8eb684b7003c00582ff0c46096a6cfcdb10622367a932c8e70ed62bd2931c16b011d49862ed925f8e1242ea92ec5db1099496e2ed8604a3230d543118715232149660d88358a2db06442c0916ca03f2064084901ea40b0b3c83a518f802a0a2a7c1c6070c1216a47c149df8b0e277a17bc1e705ed44ce2c39204a17316248994f138d2e463a788c34f06fa3c44789828aa01714c485c4f5d8b2a3d727fdc5991ff5397624386989cb70b4c338812708a603842158561201613923aac1df1a82042439987549cb3397472d86bb1cb14496330879e9f07156c40f45ad8b5a181a40fc0e9103e13226cacf8308a51d5e0848d410eae1d642d991248e871d0c3034d479a8e046c6ca52578a6e14d417f482d905a1bc2893c7590ac2449a8bbc48522ed492628780a0a11b3c143df908d0b5a3e6262fc593032a0f043888f3918be16b473f51dd8b0e49227a1c63b1e85458e2c89162a2af317c0ca85910e12455c8ee52558322075207ac51901e9494e2c88dd6a4a31224056524d8e9e1bdc926524f8a1e2632926c6310dfa1d3a83bc53320ed492e2878608a4931ba44ef49a58a12143c4d252478cbe1ad2922c66d0d9d450629a870285ef0bdc8a05165846e45927bfc07d1d3521f624284e0876b16440cf83b510fa3dfa8b1c5d722c5490e25f84bb0a964042902c5d70a7d0ec61d89204a3b312148ec84e49ecb17e47b25027903204242d985af204d478e20e854ea333466441e502d8d4210ac816502181d24082817c7c51e1a05948174edd8b2219b490c8509107a478c76e501f81d2407a8cdc2cd2335407e80f85630995490616980751a3548fe03a8452a47b12142889042a47711f40749026a473158c0fa52378cde48727aac6ef1e7a3d5439152359a76378c12f8df89d23176c74890f4a467159485d4fbd8dde3ef279ac577034a3cd221dc43b0b09063e0c78e70a463278433b497f8b22175c377897f236d48be3f791b6a45b2ca41cd8b4aa4570e745744d278cde349a914c6a914f1150e0b58542a44f176c729515ba2b61c827cec5990cde3e743355225813a0372911c1650fbd46362f581652319488624a88dca43f3c642aa859d1da145be2eb816d0dde45ba80dc70520352f2e284850317954876163919aa4370574024818c9937012c64d47fb8ff63c1486f52198a1218224e1c8e7138545760478dd70b5a457290bc5ff0edd48562a78fbf1e31484e1d08b36a4230e5c5ac4f878e123e1a8f2c5ed01a647928a2c1792289483e3ac86c30e5148362eb8e52a417067c1da81faa4131464238404f8b4a06040275119834e1c641e79207208e17ec39f85310bd6167c88c85851e06197c22084d70ba5481e11b823306bd48161da8b38910f0b443378886a4071bfc0bb52018dd205da8ffc1d902d2023a819c6f5206547f633782d10da5472e11b8235070d458641e91609ce739cc8e587ba9ed31bfc7b451fb8bd646328fcc6ff23ef17ac74251f58dfe17ac8f9c7390e9d47c63238676a3df19bc3868f84a3db010c0c4481f903e1f040fa4e938a2a3a4a807c47d201d47ae3868b3aa3d3223440b8720870b01841c246f98df20bba2eec4ff0bb9479e02a8024a06f165481b514583ce45127acc3b5033e3d62416c82d10cd43c6022809f056a43c23bfc77f03f1472e0ca91caa3cb121428a84baa3c7059447651e184fe0e3a8efc3b51495106684880d8809f10645899091214e013a81dc4e92075477641c91d51cfd476e3398722a3b315cc2e951d78d4e3d0a8eac5ad0c0925de2c88976a3a7205c39151d187420e4c52651cf85aa25928e6ca4902d627aa8e5c70d076a1eaa8e4c2cf07c5471e1d683e28953069425451c5996e323c08c8c229f571c6c7d551c3962607528e0c719079e411a8dfc4350a3244fa8dec6fd0dee18c28ddc6e91d0946e605782b8902710d428b85a1102611bc325874ea29b0b2c8a64f7b89fe3dea3f5c1df07621fac0fc51b78cde1c8a8dacead0e4946ce34b8490a36313bc7474f17901a113a4bcc66d08650d161a2858482ef166c0bb480b88023c5a2eec5dd0cda25e44058e970ac221c479d48138a2e10d42d088131045)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc27b8742a5b7149c6a752cf8042006c0828f6ca3df248445e92cf23de176c489859109ee180c41c8d411ff21dac49352d78b4a0ffc2008dfb08dd3fe63998ff8a59f4b3c48d4db58c1e36d2967c76d23dd4b2e49a901512a94b162ce920d8bd60ffc00980230a9e4834785527d81d2366292ec3ff0026008c64f8dc1241b1bfc0c351efa3de2432891c5330802167c572508f8bfe088a7e9c3d3211d38762c38fd29bbf0dec70e4d55a24635526e9cdd31bbd47be1cb88bca35f1cfc83bc5fd03ca41da852d0a523814666312801b04ad40660ec901920a5430693e86029fbf17ac7854ef38e321dba4f1c5db2176159443f43e9856231ea1e5d1ef0eda48342f58211078a0f241e583ad07d2091c4f18ea7a35e2d524f1c9e316722d6452687112181278e4f1925d0bb616442878603107235047f092ce93c716444f143e9875a3f7c1f4919913dd0fa61d68ef31d4e0fa2779c9851cda20f459c819920d23bcc5a64ea79fc23a9c9654fdf968a2d545c5898f13f61ccc0cc90691fbe2dac4468ef38b3a3bca906d1ef0eda08441e283c907962d5c5c48991168e2e347c088911e0a39b44fe8247258947be3b6821107920f2c9068b4913262e2c5c3850f0b0e2e348f79070a41b483496b8211078a0f2496e92db168d4b762878990a5b74b6c7c08b56a5b72244782907117094b5e906876d17113a9e7538e6ca41b1db496c83c507924b5c59c8b55241a2d4a96cc5910b162e0a96bc3ad1fc22244782876d04224b5c5c1924b13194b5e1d68fe1111a205c10883c925ae349c4c152d7875a3f844488f05111a205c3b683c925ae41c496c85df14b14b5e28792d6a5b30eb47f088911e0a223440b876d0792180c96bcd2716894b562c58d26a5a70e6c59a52d180e201d44f94f258332428c79290b2a59b1ccc96652cfa58e2972966cfdf1d4e42ca92ec39b130146664f6925d13fd0fa61d68b4914ba2e3496483e9233149764df925d13f94b2e4c1896b24ba2642964cb59258f0e6c59b519983323cac8cc887e93c7297439989e2a58b2cd41cd8a5aa5871db459952c187362cca8d7cb33073629624eec5ed1ec91f8e79589dc8b5b0b541db85ad0fc542860cc870d076e46ba3e0c42d09e61aa4850861080e701cc336850d1e7621dc43c867f0a921f02950c1690bbe4a82177c6f705dd20b62a192bd0c7e20b28c5c60f1c5144d68c58840a24f0dc4877835c91171c5417c835883f313ec0fc45ad9a82206435484fb224d07e61dc81f88abb44d42ae888a83f31aa42d680e903f14abe1dc8b169e6307649578f668b2f165c798528ba14e092a7f6c5ff04353bbe7778feca4c71b849454e839d0619aa8b1cdf504d637aa89bc349226d2c5e0ec858d24c507362c98806838307340e08584961f05b48b14b0983b2023a278cb0909e22c5a584cb0f09d62c22076c1f101d905d631d8174a57f167c78550dd851a3b027a3c01501ad224e14680da90d714f401b81530db60c3443547c1a1ba3d1a3dec1991de516b63e088930f7a207407486a90b5948162ce808ca187089c11281a31fc913d60d48584899710b427a84ca8ef7430c90245a98b221c242d785a90ef51fee3fd83e299ab1afc3648cd4898f11f426342ef8e760bba95ec16b0a814aee1dc8f28832f01440cb81b6a57306540ec83b91cfd150e2ef8542a56f177c0b581eea363178405c91b0a56b17ac2e952b380d23a6a8ecc5ed23b1405e2028165202d4ac693e8606a55f1df43d751ad9e4646b289fc527227d4a7694e8676a06b17b481a52ad89aa1ada411c76910461ada918c64924614676326919ca55708dc1198354a55307943a283d107194a9e9538dbd04ce48d2953c23904da48d2952c7090eb14a8e2f48411096d3e367c68604a5431bbc39348418cde210294fc10f036d491e0b281769eb307647ac5115846e08d41c84f358a6a0c02609c2d513212bce16989a695e30b441638ae895cf029c08243b187622a941d78aa695cb17ec88a40c1893a0302156c2ad0c7a304a54bcb4b15520eec59d49758b0a3a74923421d83423cd210dcaf1043a086c4ee43198a1a19b4718421b8436055451b421d95e228dc10e8a97042a2ba43b48af507422b8c579821d152e0854574821312ea1c2418c8ae503320edc3d587f923910c6610e8a97042a2ba451b839720c62b9a10ecaf30ed22bd4384825915d208744ba866f06314a7632b929b88ca19f28f4d15916a9367e38491e922e11f2e01c87cb08151c766cf83130e39374e1888dd2a5330c2c6ef529780fa020c8bfc0251e0645fa94ac5ed1d0907160e981c50b0905460a88062a5271c2430052918a06181a947c06504ad41ae8358766a51b2c4c90a523b819e0354012522b903e1c64877835ea0bb0fe482e50d1872e48aa65dc7630d6d286624786990ba202b24d8c5330a6a171c2e48cba92cf259c03b80711361259e4b38a1884f71a1c13d4dd5892e1124205415f8cfa19140af831b0dc219dc4f0859d0e0505461a581509b5b16947d542998d0e09f2114c2990451368600a800d011136766ce830f06220c1c6d64d9d9b3a0c241898dd49b3b36741858da0a173005400680869aab4344157829d1aa9423e0d7881f0ba208227a3c5971e8d209e2d2880b004a01f423844c7a172209c2634fd980aa423a3bec8190212076491d46f3810a) (ReplayFast.packedGroup 6 0x246c20180230802137c27384e50d4244e4487858f107e218446748cd872e2412453c8a70b2606547e888bc91371dec312862b0046100c200876b0d6622c409c84dc8ef71dec466891b1136243c2c7883d1e46205c490820d121e3e244534125859a0492466c77b0042006c080876b1161226e44d82d312421dec48d889b0a1e49dc4228797117a1dac011862b0c4a1acc458923d01c239e4488477b9236248445e85db0ef6243c46888a7258a343c48a477b9236226c287890d124249dc41f8861119a008c20184010cda1b4c35084e501c21dea468c8bd1242233444d80230026008496b8511122203646fd82df017219bc6b648cfa3fa2482466c90d05aa226a1d8c3b1152d0ab601882ac899b161c26648cb8b3225f2435c63f10d5231e2c692bc918718ec6ea48c18bb2387214ac29504f522fe09591a28a8716342a148558e8e2152458cd43004522be6df8022915b00fc93548ab856e330a055c0ab2365001e69f8621000d22a62f6924c914b06648bc48a3a5563b8a409c5e7102522862f59242913f13ec81045dd8b16177244ec5072335225e2c9915c912b07a48b3458f8b1e486242ac7152065132e3a98f490995210e2828eb68ef71dec4214849940605ac534482f8d0e206e2a988550d3d1e2e024832304851d5e3b192ac84cf37641338dba8be317a48f141fb83f617c46e682651bc517c6130825d1c6107ee6fc8ded04d636f20f9c1f31a0237ac1378df483e707cc13182651a5907ce68b82671c4505be0f9816f24cd07ce8b18dba82df09741308e22820709141218619001a0a2205ac78b0f0902862ef80b502de07ba011c1fb00461da448d40238c561894358882f03f607cc3ab80a11242244c2f886a912c6183c489892101421d5c0f981fb105e18ac31286b10be21aa44b188d903e2004c011881b0c3a254c279866d0206086492e88b50312257c0b58db2820702840f889130042006c081927d114517c60f8884912c6183c2f8881b12a5212638483b903f23d4444887bf03e21dbc30791170be2075c7cc881b115a0864450482f83f607cc05081f11242244c3158625129a1da44a786b10d52183c2f88945103733f496b821e8be3110c279866d0c3a398a0fdc1f30eae02840f88921122617fc2c8908f0ede13dc304883b1d2e07ec46585db0be2394c4984743909220ba2f8c84f224624a479e894a83f72484050875703e617fc3b780130046008400d83b503f6429446041fb814207cc2ff89130ede176c3a190a50ead049605b812483e71db448d862b0c4a1d5c3b586b101422484489859103e6229c10b84f70c1220e408488190be2228c68281fa8be313dc810889a83e716443b581b3032a07cc90692c50be2496c04b8839107a20646a08817103624bc4a9866d1a7a10cc49d481b91ce1f044998d3d125517c630e85f11272236446686a90e1210b41ff8cd30acd07ce45e81b30b22496c41c89271a0a13dc0f940a1912a47bc40d88a9118e02844a0925d127e05ac00980230312244c4708769128618ac31286b10d52084c6da84fb113d206e40d88e103ca445a44ac8e1041e206e050891a87ff206c44687c0814323841ff820d0141201678583270a9d18be18e831f0aa902861088757093e244c27b87570c5e004c0118021003620144688897259e175c05088c2900b1d5c967862f1e5620f47918805131a405444e48059e5620f479185ff259e100c29990e72596004c01080d90172149c1fa8d768c5f18bc3ab85ff1226004c20185330046008444a84f9093e22c4838883b21ce1fcc45780d9031222948d880b90a7a4b6a317c757093e1d5c49088a704222014967862e900b24842c884cd1ce220f496788171cea230a317c9372112234a266c16b1f910ffe470875707fe127e2f591ae87ff46bc48684030a66439c31785d507fe2484489849f1222248438485911226004c0118021003642bc41c8819099a24047b680e11cc222ac40288d09157418c45588a7122a4a8447d48ab8b4a243a266c91312421644857883d102e133445385a5206e243a24fc4030a66439c2c8895f12b6236423e84eb215e20e441d883d10321fcc74b88171e463cf4497906312761c3480a8729116a169475a8953093e1aec81d462f87fe24842c885fd122624d4455895f12b642bc41d883d1d2e3c8c46c8f3d125e418c317893b0346405445a48ab926a0ffc49089130e1216442fe80130046008400d88ab128e233c46890af100a18bc46181a3099a2292402d063100a22fa4a3c915106e20ec74b8f3d107a3c8c4a3906311f5251e2fe862f0322068c4a888a6915716442fe89471196252c857883b107a3a5c7918f3d1252418c3178191034625444554935880614cc873492d9072180a1ffc74520ee24842c884030a66439c2f583ff119e255441b883b107a3a5c40b8f3d125a418c693893487ff1d141e881e50c5618941ff86b520d525460b590a287ff244c4908591215e21143cb883d1e4620e440c84eb0e8a41dc2f584030a66439c2ff80e11cc2417c3508f1f200215bc1ff894512a2233449990151cf622b410588a087ff0ffc20092df027204cc23852df8a4e4b5c11351178bee100c29985e7222d4b760b2854ca05313ac2ec85590ac2180c8148eda9d87021474d4757a3de24120f9c75724ea07cc48a8ec3114d1d0e48688bd1202)) (q (ReplayFast.packedGroup 6 0xdcc474427798520c5c61a4229820e00140298293012a0c14018828f045230d418d82d3188e190411e87c30f923ae43c48277017d08a60188293012a0c1414a831b05a649b43c38ebf045208f43208cd8852b02541828f0103da32c43ab8c2302220ab465e428f847209d416191b884ef001414980950a6a14dc13b8373060607b486883611869046e018802f1851041e0838c3f0d96310a083c1ed052602bc2dc827505860af42e384bb147e00142e4810706361d3a083ccbd093632da002c005052609d41618c3303da041c65480af0b8e16e465682bd097631ba083c005060a30cc0298f01194a0a4c04a810724da1e1475c8cad052a1d5c6104107821a04446108207020d014e08d8053000a0a4c04a828f195e30cc634868d005e07b43ed878904c649b47878bfb021a308402a83a719450a3e08d8293012a14c418b831f07ce32fc660802f03da1a343ed8789018e124c25c902b19690936660853d1969046e1498275058602bc15c811b1dfa30a208dc2c3015e09d40298005049a0ae4149853102360c6c1f3825d04d609a463c8c7317e607b48718a430a7a31c2126cc6904ba314208dc25d18d5014e0028293012a014c1ef83e107ce00bc0f6824d195e3294651868d0fb61e249368f0f023630845fd81cf05c909360f6802f07c209341498275058602bc18285251992154c65f834f06e60c5c18d82b918ca336c51d8641066e0a3c3f48c270f7e081c9058a248a4b07b40178293012a09d416180af0a621a343ed8789018e124c2928317063e40ac66084b91969149615c8a3687cf00141498095060a30cc6228c350d1a0c5c18d87d71852311c75f8c0a85cf190411e4053800a014c32d82e707ce3112173c3051e0214941b9855305ce1b0c65545538a6a14dc2a94525860a21d2029c005060a014c292837310e9154e657918519911496149809505ce32bc34687db0f1249b408d911f17f50b9e1828f010a6a14dc1818343069e32c2029c053000a30cc175825480a7001461985350a6e0c0c1a18c34800b0dec0298c35015e09d414982c30a6200141738367057a01b2173c2bd15d10016173837b00a6001461583e1226e30e2173c37b00a60b9a1f3c6c318810b9e62286bf1885014e1828293012a09dc43a87db059e4432002c37b0526025418282770fb61e240028875059e49b2002c30505260dec04a82770fae1f843bb8005066a0ccc3ed878f0b92172c13a82e3071e30e41318bed07ce073c172805318350b961038524800b0b9417380050c26093a292c133043d0f56103822281db099462e405387aa044402980ec897314f429881ed14ad0fc6221867c874f00fc6ad4039874e20c2015cc81005600e462583e58b9216e43f640d98266461a015c5370a6a17242e5802b071e0bfc1c68341190100ae1f28c0d01b22fd401c8c4b008a00ac63e927904de32221f2c0af0a6a14dc1808c7f005600e462583f119020f9415e878a87cb00ac63e82a5015e30bc0f682bd147100ae01c8c4b0b96172429a8537190200ac18b830105fe0d041c6402b990200e462585c90b721fb401c8c4b005631fc1f885c90b960e3c6408c8b056e30342e385b91dce321425e849d172e12e41ba8ba107ca320a25cc5b90b8e3b9c25e839714c90fc601c8c4b06120c2c617919d191900ae01c8c4b005642fc1928c8080573234015803918961e2c640402b8072312c6178c811d8232140158c8919863cbc606831718fe07b4435402b985e00e46258c811d82321429e80d917ea00ac2b985690cce112c23a852503660fc425c8c0d008a090c6458305062e05d463f44b98a622c342e385b9015e154c5f184b9029a0b822a9c0bd150514962b9856901b2199c23a8bf5190a112c2e385310b72259c0a0814d181a321c25c849917c5036606c8c80831349ac3a740d98072312c01f926b013717242dc874e807324146408039028e0fc416f4039807232241358c7c8073026c01c8c2e8137241401e8188807324344828c810072321c23581cf011900e6273884b051a241429890e3190a00e4321830f047a1f242a9890d0b8e16e4292809b181a12e40f6849912e21434205409b8b8e16e401d809b096e0362292c4e7190a171c2b985b909be322c25b84970816110c292490d921a08e44258905028e0ae2486c13d120b24144868c7d19020fc44868c7d05be24340a68c7c921b09a45fa490597ea15cc2b4826d04be3224633867d0cb647c423849018c8e11c2425c90105b6212a480c84b07e23202425cc7d109609ac644484b90960974633484b854232042e585c904d22fd442583490686320c1c68c7f07c20c1c1ba8ae906c22bda47dc03b0a6614dc04d91e68a4b14944d68c86831314c429b81c7031123862b4918091b32364157829d1abd23666b7829b1c110b6614682d891a7090419548d18c2e1864359401b8036008408048cf8bf215cc26c85d2919b171c26e48bda532374a457c60f0a550e06322870286ff0e041bf48a782ba062244dc2cf131d1dee8a18d688c17079482c458f8c161da42c7460b8b1e182c3b6890c8c17163c45780230802100c31586250d66137400d80211162040445e860b235e23322c7c91b0ef6008c2c780e101f6238445380230ef6163c07d88e101c2246c45e8921106e49fc09c883d0aca4b5c40b8f3b121d163e3bd889b121a) (ReplayFast.packedGroup 6 0x2e5c5f08a97144a2e0c51f876f168626341d08b310a064704350855b075a17848e582ef05d63d6c74286e90dfa25dc814858f0d5a2dea51fcb83144a2f8451f8b431eda038407d8be30d42470458a4be39e5620e440c907916f528fe54b8b83144a140c5f08a3f172e1cfc3ab4be196a62e5a2aec7330be615725d0c2650ced2d4e1cb8b52972f2a5c5b04b69862646da58cd0a905752c565c386a916f52a5e3b68a96961b189c31686b4961702e44214b03a2d2149a57fc5cd0b9e0e2a1e3c3c706c22252573c0bd17c12a5e5c1876b170a2a5c5b985d924be2e1a265c6a909952a5e3b68a9690db19bc4364a97892628965c18967944a295a2adc59112cd15663aa88392496156c2ac8f729507005c12b48218bb62082512ca2515061dac2ed8b8724be2e12541c39716c1289652b8b53144a2dcc54b8ae715052bee16692b095ef03548b94a8395ee2a0c8318ab095ef176c5588b43170a082c386924f147625da573ca97144a2b9c5b085ff1532213c3b74ae796c22d0c73b8109107220dc5c24a97944a2a5c3b58b86952f176c10b898d0a1e181c41e8817170a164438488da944b295c5128b5294e70bac3a2922a947f29cc5c34a25947e289454b8a3f211d2a661d08b30952f418c541cb3107422d82539cb6125762ac2532d2331b25290e27b9274947f27e45128b73147e2d4c8318b311e5620f4791881702d22e1451d8ffa947f2d4c795883d102e0f0c51f83611ef21ba482b8b84947f2ac48418b3094771ba494a4a3983523f92512cb4314ae27e4795883d102e164c6938b84935b12c41604967a4963bac8e4426184c234024b1cccb1aad15767fc847d0ab9257e2f28f6492b701842b985d3119e2b9a4aac04524f1254e2c98f8c92a3167c0e5928c929f167c4a6c5312122489206ec00b002a03724a5c73f071d251e200840309ba008a4a2c945128e0a441538dc6928f374414e8dc2928b0a8415591509287250c6b382a71af5250e15782a51c4925061788efa927f1cfc7c1493b813e0a2249cc8eb1dad24de2cc91fe89e313c458c8b1509fa2c2a49ac1d9032a3a0c95b4933a2f62aca498ce171b4d236646c8291054e0a946b1492f803a003c06e492b8a624ad2163cafb15fe28e457b8869153108ee11d82c71b91249e2cf8926894713fc20384a29253473459849278bd63c9c9458fde8aab17ac2aa4921a10627ba48dc16103d519ee4f0867a922b198c489c9e102dd035e00e800f01ad24462bb857506b1243e3b58a5c921b0b0c09081151a8d241619290be920301a409448a78ce22c0a452c50f20e639b23f2c7e506a9225675e91c105d61f9633087e490eb143c36a484b8cc6447a40dc0fd1d191fa62e781e71e0e12f23f2c25504ae1c6492c47c38b3a3eaa3dfc1a51efd09a671182691bb11ece2f4904a8f1f0e8459a478582d61ecc3354757906e20fc43085db05a242ec8fe901b0fc9190e1d08b268c8307540d182248c27059492a460b9e4622940b288ca8aa719b428686d28a6718ec40d82ce8a4b14941d0839314e514965338397173912e60c588a706550a161439065050a07a42e943f39c460f8472343e7850a225414343e58bd646aa1d3c7050ac23f1219bc3d10c150b9618f917c859f18ec019840a8547029408242958bda12ea149c5e91ec90a3e324867684ef09dc2848b6884ef13f4282898884cb240433e425d80163ffa126c1a71dde0d7a117cfab0c6105460a8835e8237191c3228f0a820f0b3c4c040ed8a6e3cd2061c513090a3fcc7d4403986c60752017c20702720892002c2a5000a098c12e82c3015e171c29885b9005e30a40768bef18c2438c25e8c5b093a0b0480f402f800a099405785c70b720f9461a8cbd197207b411484bd049a32d2002c00518ea041c35f8c76800b00bc0618305054a001432d81ed0236446c199822f18a60d0c1a48c510072315a117c33304d632e41a183491956331401cc37507c200e208dc11b04d609a4604411b97de09bc62e4005805e030c002802b223e09540f6822f02360d247888328845f0f841178a4f06c2314a117c26917fa0d84527411b98ae09a4600402f800a00ac08d80c3046a00bc04d832524de08bc5fe424d893a294a117c5330a6e00fc87f402f84de026c0f682a5005e02bc18f8325194632e4117815307e608a46118cb50126014478783f91d0108a62e385310b7240ac3d084610975046e32d81070586334432d810719a9030e18280c30b9216e43f68c34818714c408d8c29054609ac1348c4117da0fcc8718c1b187a024c0888643047a1f243c4824d0185041e0838229185209741348c2b220a2fb2114c0050056041c1148fe3058602bc16040ed84ba03b2114c10703da08a413b8c1d183e09a4330911f17d509de083800500560b0c057830501260444160827718920ab463a4229820e00140158693046a097407685c90b7208a43a742778cc249c2083c3e5000a00ac11a869304ee32e461a85350a660a940f68a370482041c31842778a6a14cc32a86490c610936621849d187908a629a853320cd001613a82c3015e0af400241078cc2014e1328c6a800b0a4c002822904ee041c02983050a620a3c6298f0103da0c7c6588a430eae0934611902b0f42044428f8968851f0a4c04a83050a6a14dc18b82d324da3c043c28c571d720d043ab8303183a))) (q (q (ReplayFast.packedGroup 6 0x3c0c74e4389a51239f20fcc6d71d39055e03084db0545036626f802281871e3c30e815707120d8c17586f101b22c44539852511a61cfc31f83b903b214e40fc80c316fe165c05c85070efe1b6c0708b6d1d121f3c409459794e62c440ab80d90de214941c481f90a722ddc061c36305d6234c0f880c316fd0e265a386f1162229cc1dc81d90e220e247f4819f0f221ebc40a8e7f01421cbc39885af0d420ee406c85df0a7207e43528b7f123a247c2cb8b770172141c73d90190942410407280e302ce3d0a061d295090a144c2cb80c3052a416c74588bf10451bc655a80d9041e055a31fc10d1825165e94a923d0dfa030a0abc30502ae27f453983b903b22c442ef816b032606546a690190f721eec3d88e971e46028446385970c7e102c4018eed0de21b6438792b882af18745a9830502ad2d4e5a3906315692c464c880d904322c444fe92af14e5055e539815713f92c4606c821315692bae2898ff481b30364880468b8d160caa541c2eb1dfe0d548c489110502198c8884251850209fc31880250e360942469c6fd11a5055e1cb815694e703645c6490182fe08fc19444e985d20d72263c42d09d2131a19fc505120108ae2c7802482af17cc2c6852d1622066480a8711076e06b43d187a51e4620ac1fc863f1ea6350474b833f0456055c19d4a39872e2c9a4d7cf39167122ce1ef83b722522a9243fc5bb20210e26388838890cf0e84551482d85d20d6a321c3970c851eb61d089ea8f27034c81a46538cbe3a7a0abc65302ad1d6e8638b8e8187179406146db8a0e162403a8671080e04a43c984548d172bac19445b58a263eea174c5850cc64a3a0abc6db0b1a17cc2ef852d105a1bc439888670eb61eb434582e902ae16d2424c4b906611fb61db91ad20291f960b88848883f0edc4f641b18362220c78191e081b30e8406c43158bda107c25b40d9966a036418a8397109e2d5a18ac769062919ae3388454894f14f4253452587463fb218ac3150bbe2e242c38605107204245a38e7715690c5630e8b8901b2068c10583d11fca038460985870bbe1814422879710763a5c4c8850f1cf64ac45bb81ed23ba4a5206cc76901b10bce2f285131f51036606c89fd156a421c5c440d987be14e4179831501b2149416f81370cd5036618a83df05be0c5409b83df05e60f4c0d78209062a0b6c5f080d903c61ae40a082be86bf1ba4266431585e62f840d783d30e3214e418a85250cd643bc1af8317178d19ae0d783d3041216fc2e887ed035e0f4c38c835913661d3a292c0d90a490c561798be101b20c5487b8b82862b0bcc0d783d3041203641798be103c61ae45bd42f381b22eb20d6c5df0cd626bc46340d987be036416f80d907a204dc7f2819113fa05ac43f8b8881b30f441ef80d9035e3db4539837103ca0f443a283df01b2089c7b680fb23822f1c7d7838c81b30bcc0d6853925520f7c1b683d103ca1d147ca816f222a0f7c19b89b30e9e17b445989571286055413f81f3007e036451c42f383ca0f443a281ad07be3e541b782f3170e089c09981f285e70f7c11383df25521a4c18a81e507a21d1488a8539066e0bc417987e50c2e189449c823f04fe00940d480f71fc91f963498ea501f63f942c08a251166255c31889430482055218ac3d103ca1d141ef81ad1f2a0dbc0b741ad87be2d4c39c81ad175a0f4c800865506e234643f28bc715060c020d6c1ad07be0c545f58f6c862b0f7c0d68b5325520c5419b4ba18caa0a3a18ac3d1044e04dc5c386551d4a03ec73e8314835b2d4c29283df035a2e1c5d08226835b19540f283d116a61ce488a853917c64aa475280fb1fca15c42c08a25035a49ec324902b241219d20d6c6551d4a1a4c0d64be387be089a5a9c3df16a62f8c5f08bad170e2fae09b822697c72d4c1ef8be3175a0f4c0d7867d05be2c7c07d90951e392f8e32a83df0cfa0b7c58f84291e3a16ec7424b5387be2d4c1134bc78e320f4c8894b5396a619243e7867717c21c5c78f8bad872e2eb450788d7178d2d4e33e8b5301f63a1c78e85bb0caa10a47428f1317052d4e58f8b5317c31c641e9866496a72f8c5a98b1f17420f7c1b78be097c72d4c58f8ba1225a2e0a5d0cf1f0ade15fc38b813302722e825a9c3df163e3f4c1b78b8716a62f8668c911d21a618842144b87970e3c7a58fc65520f61f3a332c7390ecd18761cb8b56835b03ec73e8539219e3f942b881910b0206b45128665058203448a3813d237e1872332c665163d2e1e1e885831fc92e0e9548b7a87230f440f2839096f7251415d8f8a96a70e5c1d18b04963f355c1608b1f20fe279a5a1c4ad0966174a4aac2bb12aa0af2598c0170342414258ac2bb229e0af254cc62315312ac63318d3e953318a435a4a3f872e27ba512c0fb1d2527e61cb8b54912b0f3c44a4967872e2a9a12ccb8504b2259c5cb89f9041e2ac24fcc769110e2e1a4b3c9671706176c7298b4292cf2e5c4fc8a25131a0b545c189670172210c0708b531eda2ac2512c9f904b2082c55849f9972e09640ec8b531706176c41b883902122a640d382eb06c6215c85d497787a2430a12cc9f9170a09645cb8977144a1da45c390a105aa084c4c64a2595620764739425993f22e145cb8be104b22d0c8318a9884b32e5c4bb8769170e09645584977970a25dc51285e11ca62e0a4bbc9f9170a) (ReplayFast.packedGroup 6 0x36c2f4900a820f023c1f9810702ae0e5c1c4820b13090e261cb8643021a068c1ef838907a61c641b187cd06ba1ce45f0866105be05548778257041200542df83b78d721d3c18f82ba871316bc59c4157a422041e1f9808f07120f34083884f04160eda083c107238243bc7b6410787be47044278f6d01c2082c411883b1d2e030c2ed8bc70392074c16f92a902ae2b9429882591e7a041c61881ed0a1e4ac21e6cf6d079a068c2fe921305d60d8c8c4891115623af21c4c3f3011e130c10583890b5e260a1c4c3df041601cc4bb8389048e09640708823108a1e5c06185db0b2216bc16a850f1cf643040f6885b0dd2177694a8b3e8b5f489c061438987be082c0398977104620f440b883b1d2e030c2c883890b5e096479e89808b5f1d1410581e5034617f4298859f0bd6256c2c283370e0a1c4c3928e6b1fcd0e261ef820b00e625dc0708823108a1e5c41e8817018616441c48fa10dd20e8473d863e87130f7c039897701c20f440f28823108a1e5c06185db0b220b542878e7b074243045c880af0bda4a543f78389066d0fce1f985ad8b5e16b208dc11b0ced16be0f283cd1e8a14fa1f9c3f30b5b01cc4fc43f3811e082c1f94389871243921f9c073168a0e841f985248a7f0e840398b3287e70f7c039897701c20f448e592a9066e1d140f2808f1136030c16f8b330b1e086c4c782810cde091c12c858b1a4e21dc3ca8e7b16ea4a542f686fd06363d3464783f31e3e3d9458f452580e62e2a261c0732201129e4f984998b3a4272047c08f083f01cc3a89100835b1aa4521408f947e27fc03983df04460f7c1e8808f20c606bc7b68719224e4702047c0c3011e176c0c9ce5313d9023e4fd80738186023c03985f503b2064c12c852d0b16177c20f8195072e2f8c58b87ed126a4abc0d687a30f520f8437486eb0a4a101408488610ed21e4c7ea8b79093a125424c87990da21b5434487370cd21c7c42c882b09861aaa20fc0c300e6221c3b48193043227fa0c9c1930186221c03943b7874226020c9c76924221d641db852517060bbc175876905aa030c04782590b1601cc0ec85f7032627fc0d3836311a62a0c33783ad0f6d0ede3b4807305aa3d645a4419380e624d40c980b90dd24a545bc4073894e01cc4b385ad043214942d785ad0a7e451425380c30e7e023c12c85df00e60f7c4b982d50b1e2aac46f841f155a141c1db8aa506c60b7c8aa441f8bce147420f45af8a7e16b4253807301861c242fb8f3b074621ec7f687fd12e647241d688b3034e0bac1b182ef11a62a0a2d6c4a700e6259c253807313aa179c047825923761fb229fc4a700e6219a20fc58b1eea1ba483088711d2e14fc20284b7097e122406a882680e7083c10985ad011e0964061841f0fda1ba41cb816b00e61d442f385f7169a26142d087ab167206bc2d785170fea1d3a2d7cb510d5213ec5c745ad811e096420f87ed0dd2179c742441f842628fc8e7873f00e6030c04782590b160e844f989eb12ca418c4f6841f0b5a16bc75789f70dd2199c94a881280e7084c047825901861c242f387ad02d60e5c3f686e900e61fdc3368f3b0bba2c6c438899d07fe3a5c7ba899f118e173457547f780e61eb4047825901861fb4374816b252a17744c5407381861eb438480728f8319b43e047ad947e1eb4831808f04b2030c2c591cf083e19b475747ad8f5a030c38483a116f5129e3b484a724211fd62e485cd0e7a3eac35990428fdb177c5c280c2894f129c1078a388b5f1c348da44a796fe177c2f380c3162205ac8dd8af8876f02e41db85df0186162c38491b51d5e0f8c3fa87f71a821ec43f98d35254a16cc2d786bb094e3d9a3d5c0c30b161c241db87ed202a1eac3c1888d10f6483a5f1c0c30b1605ac6eb4bada06211c25c7d135153d2e160b58af995f215943934b7f811e09623acc7691325023e061808f110e1d625b6c60f1aed1f0635486d310ba20646a087c094731da455b408f811e091c5c14759811e091c3ac886692fb403c64f4759841e023e5bf8b85072e023c5b68aa716da030c2f1859b1472480c0b28b7f170a1d641cb925d0a6217dc4be8417167206bc7d5890316a73e447b4497d96da030c5bf8b85072e1c241098b528eb31c242cc90a1076e1ef44be888d0f061d6443d86c322a52e163b48b6d24212dfe51f8b6d94721bfc2f18e8494730e845c283a116fe49743d68a390186084c20b859b0a6217dc0f2873f16da260416a90a10a4a43cc59281af079a21547d5889907192dfe5bf83a1170b1eb45c1808f15452dfe1d08b7f0f592e0e1d08b6c96ff030c5b6870904262cac0618b7b80e626025b6c769166d2d4e4c2807316992c463b489fe94f713bc7984a7398262d9248fc5ed09791df6277877c87231d141c842cf893a0b3a463c5df118d230e01688c2923b2a5c53d45f18b3e17c2411c83701851eae0cc87aa8afb472c94b421d8afa0872401c069254d1d1e2fc91d88df31d1c37c408f818616640ec8feb07721ba4923808e8073069c01c44518cda165422847b985e23ee233ac11b0ce91e3e0bd82f68eff257c21e8f028187030c5c2839707422d5c8fc8b34887717e438d843a883718c437d841b257d1cc61cd8ba882a305441ac472f9ed20962387c6fb1d091bc69698b568c7f4a54596461d8d3239742dd8eab1e3117c60c085f08b2f)) (q (ReplayFast.packedGroup 6 0x8444f844318a1219b447843a193ee27f427b81ad0b2224b2083c107024f0e844ad91f904b2235c1d0895b0e7e418c093872f02d6266a1d0c12700e60e845a5441f86de0cb21d0c4310e72256c795883d1e46107c093847f15ba096437f8f750996232c0b283a0899710c4093841f12b62b7412c86ff0e723dd41b7918d133511fe218873912b6107c093847f0dfe3dd40398bb506de4b748fd447f80e62ed446b82588863107c093847f1e5620f4791881700e610c45db8bdf12f240544658bcd2446096223fc127083e176c0398a15140e213450b441f824e132c58e81270bfe47d4113895b1e5620ec3d88b1d07120f4c0d787190e7207744938259256e02bc7c7841e886301cc6318b3a883f08243b380f3026e107a217c5db2072101c27e88c1085e10c40b384a10dd61bb423f4b1d824e485a493c927024e256c39f906303ca17f490b92a920ca24ac12c8add82d615344cdc07313c62ed24adc1270185249e039812715d20e745a5462f8b1e3dba2c4cec10c5d04a62828128824f1dac093430d8b123dea0abc30d02ad036606c90968e6f01cc8ef402980521cda210c6fb084120be54b899a8eff091c4934251846a094230ec6190c391006200877e8fd316fc3f446db85a61b6a3efc53716610a7e14f882e83f303b40fc45338af2256a266c49d0a650d7e37486ff0999064e1af8bc8824f064c09343cb82ca1f7c5dc435f9ca62eba0c9cf2b107a3c8c2ed82110326264c5328b8c832749842ed8991032606bc1e582d300e2229407082090ba23da47c7835f152d064e9248b46824f049c1088adc824f27fc4fe85db032627f4384821112ca208441c8d410796418c0d789ef0e663fe43a989f70d4220844228797107a205c2878591024e19bc070872104121ba47c74add85a62592093cb0b024e27d491e92d09563035456e44cd899a2a5a2aac5a5156110862108554963713dc2c3866d085a113c29e860096232c442848bba962313dc2818bbf1e6e2ef257ccfcd1f012b5651a807315a92bbe2df8f6295d72a844348a46927b36a4717853d1c810e4611b8235072224f256ec235160211e23a0c58f0e811f4e3e9887a938f3c344e34adb83e2088a2a1c543152d2b4e3868f709587185c5774ab186c6069c0bf808303a928765f38a1d15ba2c745e2498780e6261a535ce1f1c921b247234a5180e62932518c0731491266e5698073146125be4cd807312dd290e30c90928a4b14945b34a3f877e0f045354a39a092349a4fcc6a9139503be03980ee93e701cc529495f92be042a08fc119023e33724cfc11d1a89262e0398a5a87730ee4513498980e629421a6c503134d0d2e1a5834c880705f43ef412b82563f6206cc401080603624b3c07317b124e621d80aa926b192476f492980163d1a475c28d050d237e09e90809167027c15a8b209137110c2954885930e01cc4b5486780ae221242cc03f22f9209e77386ff2055209612282430c3223aa411c5bd1de9204e2de90048fef16fc81e47f583460822348cb6300e6296233cc6550d6e1acc46886911fba19e212ac48521d5094e12a82530c2e002c76b44f996e2262c27c8b7483a307440e185848fdb0054006808a89eb17f427a47c1835208223dbc03f17f10326022804d09790316062800101911eb6221842482030434080427b9da609ea3d5c2b10d2624e23acc693056641f2060c63b01811d5e2308ed0869b0d342c247378126043c05f472589aa3a9238fd22914fd0ebe5278a4d075e292a1d9ca4f01df29341d98a5c816b02d4077471580ee262235cc76d14b11aae7898ef68c870a34742874f0d2a25120c3c1871b62395a31fc33905d117d60ae90b68bbb0c3419d45af80e62d7a2d6c07316b5165e0578405104915761ff866d1e2d14fe2f084ed0ab914963548b5e899701cc5a544c38e2a0be467741158cda1654286870909960ffc21687c1101a045422943f380e62ca21efc07316c9048e0708122820f27ac1cd89ee818701cc4f8408f82ca1f7c56d407380e6023c0d983df0446130c29280c3020e1ce40478f6907e5041e2d681068a4b041c26183df17c2023c0d98643035e0f4c38c8396883f1ae415e4397a24e3db2083c397020d0e2637486ff099a0962083c08f0186041c261838923ea0fce687825887430dbc8fd4389820e130c04780c300e62d14386819923ea3e7412c4107811e06cc03980c307422ccc5928b270a9a422449486e923ed023e261808f07120e5c39c8823107a205c06191b70eae1ba42818f75169d023e047841f020e0d8c0d3807307be3d5c3b741078712208c41c8109020e39dc41e881701860e5c59c873f236e221c3748b4907e61772083c397020e2a9c1c480c30bb6497c20f8107011e14941c480c30bb6041c55b8e530e8a0e24411883d102e041c06191b70eae1ba42819295158514964278ab6883f190c1d0841f0a4a0e24411883f10c220f440b80c3110e2cdc8e086a123fa46dc28186e90c7d14961d08389104620e4084841f1cee2c9220fc3a1020e2a8a1f9c5030ead0e261ef83890ea201cc3b743898a4a0e5c0478073071214fc4278b5487130e241d0808f00e62ccc1238073018646a40ec82590b160b447cb43cd8b2e1ad21d1c6bb0e510e260398ab3020f107c08342ed82f20bb47dc41758cde3d520abc03702e9041e1d1810681b7) (ReplayFast.packedGroup 6 0x44947bc8f4506be22d437481e9144619bc8998721080a215c8b68883144208fc02284f700da12f490e8a1e8307060c0618159244e2a920c1ca9706c2085c061889503050c6e07e834d042e0c6c54b8587218e2d1c68789ec869b085c54b80fd0636030c4ea88d7032d0c6e54b858707860d8410b8e71107a205c7bc86e906be41844fe42a3846e08c4345419781862a9207ec76b01f904960618aa281fb03f45ac80fd24c22d5a07eca97024a03f443492c681fb065c07e886907361f9450189e31751049609282a3042e21a44c942a3824a065e10b80c312e505660618ab4824b04944348993024a2a5c1518e71107a3c8c41d8e970f6220e4084886903ba161c29685db0bde05ac79481951faa4adc463835f06f20dd40ac839d032e00cc04983f9080a1e6424a92690f0e1dd44ac879311e50bb620486ed22650a8e43489fe824b2a5c061812503072b8468789da824b030c2ed925f156903f6061839b1545030e06181250b3e041c21985ff069a082c4bb81a301fa01cc1c881828413143c57d41838e8a07942fe892b0bd614c429992a90b0a1a5c38b8713074104960928073020e082428782590b0e176c301883b1d2e060c5b2412580e6041c21985ff01860d34105897701c2068c104850f04b2161c2ed8603108a1e5c0928ae9228a213c95482ed05460f7c18d847f09310c6e1048107086617fc061834d041625dc070807314e62c2c5e942a38b4a0cdc9548745228a082c1e88023054615f4005843906364a5489f431b86420c6c3df42ed88660d3403981070bfe030c105897701c2068c104850f04b2161c2ed8603108a1e5c0928ae92552451441e880d074e0bb425383df81fe0f440f285ed235e2ac43f743a7869a01cc08384330bfe030c105897701c2082428785870bb6180c3a2883d101a20e440c83d116ca16bc1d385ad1636180451d83de894f041c0398b6116ca218c5ae449f8c4a18ac3598946885f01d433543df96be2d6c2638b5c869b01cc08380fd16950cf628184f712921bcc5e7418380e6060a149c42f061903f6039810701fa0a4a176c073020e2d6a0c1cf3d165103f606180fd02ca0f7c1238259093e060c2218107041216440ee8073073a208428781db10b621cc7e3883f0dd202bc2028861206a2bcc337833c8413127c1a640fd87be127c08385db00e603f4104866f104220f440b8591020e01cc8f587288413394c4ca40fd87be19bc03980c3020e0f7c0c1849f05da15541b187bf22ca03f441b883f10c20dcc2ff82090edd0ede1698128869b041c4c340fd89ce143c27b834d25ae26a401280fd1d150cf619e8840869b143c1a64183876e0f7c061818304b2176c0398107093e17fc3b787390cde19f40b28591134a180c41d8e9713be1ba42ff8f750a56072472644999ca62ec21dbc5db07be16440398107093e2694301883d102e10cc06185ff0cfa19bc123873904b212647ba852b1b66399429e81ed1cbe40fc6c1420983460f4c38c8be106c61f341ae90ef041216fc0f186a10e721b4c16183b715e1127e10580c289331ba43914433820e485a1efc10707bd0f1603a904c867b1b5434184cc85270e6c5944287846e3df213bcb19058106b633e85a52461049e35d8e34820f0834061c5ff0186089c3b581071e5620f4791859304ee201c0b4849f078a079439f838b035a030c09382870bd62a7c791881713323fec476866d0dd212644cb42879e5620f47918593100e2a5c8b78b4684ef041c795883d102e049c13b8b350cde10ca13bc1ad024e2c920d6c33d020e3cac0b481ad107a3c8c54f41ad820e127c19e816901860a1c25383c903ca1cfc1c68281020e3cac41c838b05f23db48e581af018617f42ed84c9152e17ac49583a10a661c6c784808d01c206b414984cf04ee1c5400144c99e5620ec74b8b0f13210a1e24f83c903ca1cfc1c68f6d014a0cf409385fd050d129e4f189b8835b06b492f89b6850f41941438825125642140c583f50e39127e0618107067a176c1cd849f1e5620f47918169153d127e4d0925f13450e8624f85eb0e1e18c219ec33d020e049c2ed8f2b107a3c8c5328b34872f01c416988a4867b030c0938980852714c414941078ed6041c1e281e5024e1cfc1c583a1072e280c5058a2315a616444778837152e20f42f588171f421ba484e859d067a286a1cbc3970742041c1e281e50e7e0e2c09389e5104220ec41e8e97102e27f44f58f3d152e17ac2c889ed1f420cf437484a6874327fc1cb810703ca3db407089fd099220dc41d8e971e7a2a5c2f5873f0a62176c1d08f6513ea11fe1698b0a872f2594061c9270e5e049c23f87390bb601cc1cb836d018605a4795839b012e15344a9883d03222eac5da806903ca0f444768f951fca199c09b81f2872f1cbc093847f0e7206bc1e9871920020e5c23f873920021a8438c81af124e1cbc03980c302d23cac1cd8839107620f45e188191d2e205c7918097161e3fec2b18bc10dd214c42f58b111dba2eec786859d1f4a2ef476d8bbe81871cbc0614927824e0fcc397c76b08fd132609389ea88ff132423f8f2b107a3c8c2c98211024e01cc594880716751bae2f68a250ae63d92264c21108fe3cac41c881900e61bac7b680e1027203ec35b85250b5e13dc82f81ad0992333c5ea847b21cd1bae0938211099701cc916447f80e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e22302c6e9236d180e4c1898f1322239c4c946018cfa0234038866f1a5916be40180028b5b1aac14545678662057419545598ab229322aac20d13f515361fb8d16877f0efc52642ed992a324c17441b787ea0f0c176817d05d606dc3458a9689cb2e2c1e08ab28933143424c4125941a283c4eb8591024910be3b58b8a87f710bc1fd839b23250f2e2ed886914161e9c1e589e2899b16448d044c78b223c142a490ad24a642c454544a7a11a225c43c8b6883bf077c62f886d1465077e51a8a9503be0eec51c8f9888ff164c2cc8a9288671c241e3433f867e2842217c39b174d0fee1cd8abc87bf1c244b583c78b2219bc7c2924a878b1f443d443bd877e0ef451443b7949629341de8a5c870334641c043a78bb6254a1c8c03517110e26191921e86cf0b4c4c7423f9dce453c25e403d807a061a010c021002a003400e823e86ab175c85d433f82d2278a190c59d05f3427477d909a8037006c45842ed85f24642151c2ff11790a4e3378671174508fe8e5917e8413419473784e483d3019c11541db916204e424f417d85d60d548cc8eff050209fc17586f9036e0ca4195818502fa1c0445141b79dfe09fc77c91cb047e09044418a82832f030c50441598bd23b72074c59d0f8a1044786851f02ca03a2094c16513c504962198a1081d306dc19080691dc101b64348b56806b1dac54b85870bb6181441d8e97006a056479e8b3700da2a5c2c385db0c0a20ec3d8803502b204940ec80a11d2e3cf441c83c7074e03a439f88450f2e20f440687f310320424384889f11ea27ac47c8b2f034e0d940cb8b2d0172076c1498165165604a474d41978b0e176c302883b1d2e3cf441e88171eea1ba4300872122662cac33384050b4a37c2092c5870bb6181441d8e971e7a04920acca9700da00d4074873f0b0e05640ec8b3502e2216c0ed86e91eea2dda074c5870bb6181441d8e9701861bc479e80b7899a2a8a01ac0b7152e161c03685db0c0a065c2ff80c3021a00d43b5883b1d2e0e4441e881706e60d7c0748d27169201b42878a970b0e176c302883b107e218441e88171d2e0c14039870911fe23f459f82ed07520da4420866f0d4a1a8c30a872081d32a5c2c385ff0bb6030c036810d006a1dac302883b1d2e0e440cb883906be076408480e91e72067c3868fd120124a540708b810dd23a2c3008b6e81d32a5c2c385ff0bb6030c036810d006a1dac302883b1d2e0e440cb835f107a205c94a86e920c207a205bc06d152e161c2ed86051076065c2ff80c3021a00d43b58e970722161c05b8e9102ce176c10480e301ca03a407086050a1e076441d87b1014220fc43087f3107a14b42f7835f05460cfc79c819f0e1a248c4928b790ace1dcc44e869d0946131a19fd237167d0a8e302883d102e1cfc2f785ed05463ce40cf870d124624942b3915b0ee619a433683fa854717b45a48b4105463a2c59e4197818600d454b85870bb601b430285ff021a20ec74b8391032d0a8e8dd9292832f20f440b8ab51a4e065a01ac06d152e161c2ed860510763a5c1ef81d9006a216c748854103b61ba40578405054602bc81a8b4e854721a43b5903516f100d654b806d07be00d43b5838906ce2d642c385db0c0a20e440c81090ea2227c23f8b5716a2069c28781650b0e176c302883f10c221143cb883d101a205c169884105461a845a6923d1d360cfc5a742a38b0e142c7ae8673078900d61ef838900da2a5c2c385db0c0a20e4084902310761ec41ce886903b202843b58034825301a41db403582ca2a5c2c385db00da181441f8861108a1e5c41e880d102e20ec74b83671692069c01a8b7905a61b6c09492b316dd00d657a8b8d0b0e0d9c15184931246143c2c382d3108219bc43a8683006a44cc7ae87210c761c2c383905c806b069c01a858f02ca1ba429e83311eea10bc12085c91f2236b45b743df81862a9c3b5815901860f7c2538ab6852719b414944a780da077454b85870bb6181441c8d41021a14b406185ff0bde1ccc7fc8aad0f32184455780b908f61a848b480e105a6210a1efc76b02b201b40ee8a970b0e176c29680c3156e143c30288450f2e20f440688391a8217bc3998ff90f321844557847b0d4248f42538aaa871301b454b85870bb61dac3028839107620f408487b11d2e3c8c1ef816b07120e9c46384050186176c2a681dd03de076c057903514ca28722a6ca6515990f7e3b583de8a67279c3bc89e887bf030c1ef89d4899f2aec55c8af9157d13365938869166d13263508840898f19a41fd44a780ea396a24cc2d320e911fe4d78b588867176c4348f3914090f7e4ff886913dd0e9e41e8f2310761ec441c810903b205ac0ca8fd5253e4ada036ca97074e01b40c7899080db0e9c0368980874f2a5c1d383df031e421c10b89fc87bf085c03689eb074e421c54b43c7966e431c59243a780da049454b81710186216c3778ab486bf2e3407ed0c7168d01b61d3922701fa01b454b835f13050e9e036899086bf0c6c2c385db17320d7a1c8c22106bf0d9c17583c31a7a3af477c87b5034e24443458663069b447c742832700710c6e06185ff044101b618d80fd0306176c729806d03d31dac5a441838ed62e32036c183042e0f0c1b08ebd1dfe2a5c2c38e7110763a5c2ed82eb0d162bfc3da92ab107e218441e8817107204240ec8073078e) (q (ReplayFast.packedGroup 6 0x6ac0478b4509ca24dc4fd408f8d7201b6047800904222ad407e808f012e01b40c1409794b6023e0be92610012025c07e876b042205f401a83bd016e023c074817d0ed60ef41e440e982fa0024108876b077a025c07e8035016e03a4047c9db0bb6278c3d3808e81d305f4004812504221dac1de809701fa02dc4ff883700120fd441e8f23006a1dac074812923f503a60ca83ad0b2203a40ac8b6e82fb05f44878709077a002410880fd032628ac4dd8fe1111a065e40b86a4832705f448783bd0012164407e9157138a45c43aa888f1072207485689c923ca272c33784f70d52367c2d490710dd213144e38a9682fb243c004821101fa0efc87e8a2a824b0fd407e817d077a1dac0db80350326065c2ed80c30bfe42cc966883d024a182c7948ac08327030c19f8837107a205c2ed85910326349c1e541b78ed60ef40be80fd00120fd410881b7039a28fc8ab8358839b16445148a2b03be26ea0dbc9d1146a29bc53a83a1042905f62c880fd012e05f42f583bd0ed608bc06185db099e20dc0db81cd107908be04b876b077a03f45348a6114be21b44e041b790d21d6a0bec035045d03f604b83f5036e00d412880fd078605f459a40fd835606dc1de82510ed60c844fe859301fa2ad2190cae11446164c1af4251836e00d41fa8251078605f404b876b036e00d41288837107a205c1e185db077a497c2f5873f14061e9c82b8ba50dd20c82128c1b724c21dac1de81b7006a17ac04b83f5106e20f40e686ff252a3dac0b28250867f176c7298ac684a320dc41e8f2313fe232c5a441cd94062e4c76e87bd0b3a2e920dbca5b07ea06dc0e683c302fa08ba0dbc5910ed6002454b85d7039a39c441d8e97045e076c0db422f812e29220e6c90f03560ef412841ab8422002204bc0970356073406183c6839b0cfc04b83bd035621a449040978e7e06ac01a83bd0a62030c182800905ae0fd41fe842f13b2238c47281691e5620f479181cd158a0f0c42a8097074e064403b8ad9082e16741dd81bb162a30dc140822e885f0ff40d583bd210627f219fc42f077a06ac182876b067e1cc45e4433f87360cfa217c76b171a0ff60d580350bd63a1441b883d07bf205c30243c99e5227fa0d5c1ab14b50eee2f5873f07de0be21acc9c3137506ae2c881ab0e12002416b83f50cde1ca443788791a823c1485d86090b56139c30886a10d7a393a0d5c3bd00120fd41dd876b0422274454a8a3522de2a5c2f58edd150a1674263887922de2a5c18284a720ae1a941d686e90e0a426c84e81ab06b10eee00482110ed60ef400489d1152a29bc1dd916f1e9e3cb454b902f0bd6167454587bd22c10ef610b8008877729bc51a8a95150a067c796859108623cec2d385d910de2a2c74c91e5151d0e861de8a6f077628d21c8ce970f624adc91088c6851f01dc2294251937e289c62f8a4a842b164430587bb107a47547d941bba50a061a058cd21060e33d2004c76d001202c4342419d939a28341cd8a00816302c412881bb001208544c783f5035e08342fe819d07ee1c241b38c8f00e219bc352854d1c4621e4046846d0a923eac54f816501c5067610a842e816302c410a8ea681631cfc0dd8009079207941c6828107ea130c8318251042a263c955820d06ce18040ce8a97031629640b580b0833b06bc2fe819c84a300242aa82158012083433486151cda20f440b866b0e121a920cec5310f860e82071c429051e0cc2050c59f1dce429c8be92be803719bc8cb4009803608540048b890ed62e340368ab48013085400d822104a20e444c7822115661c242f981d91232245c5aa875522e23ed43998847201a1ebc42e88910abe066c0ce80e101c62df49608247152e177c0508809001211ec1ef8b7522d2141c26443df96fa124c74583fd0c062daa1c8c76b0036088410a8b8b04a31dac128843307210f1e1cd8aa6872320dc41c862b12e5094601a82472591085600d876b14b229744b58559144d006e0dd82210ed6006c10a8a5b07220fdc1e3421587ee06ec110876b07ea0f0c00d825107be1a8c10a8709034e2ccc1b3866f1ee2323c6488e23152e19f42f5859f1f56046a351c251037608843b58b8b0ed6006c1efc3f7006a0f1e3c7859f0bd60fd41e18215034e222c39f802123ee1bec1e088a305022c521e0d0a721220b02128ca5907be243a10ac1a711160bac77f914511a6240412841bb878e06ec1e0821515490f060dd83c1168a041c52543c1878208822a1c6e90dfe150a0ddc76d078208840dd868597121a0e0838a5a83771a140dd86828d0b0f041108669131d1a0e1e0822113f6185608389be878f0f043b6905487830f041e3820d0d05180e34286a30a1a49121e3c3c10eda2d141e381d90ed608341e0876d09ca067c0fb87bb0fce205c1fa83f707de263c30a8603048e1c34599833b06161c8c3338a6a8c071db41e0876b041a13944c78615078e07643b5820d07821db4272819f03ee2a5c3dd881725a90f1e35c83c1841a1dac1e089730a1e2ad45138aa5156e164441b80350bb6213441d883d0bd6167c55388171f421ba494a8f19257e405c55643c18ed61db430183c1078e1c243868b488d4b166446d46838eda2aca335c107121d19a6083896a8c571d544c24615833e296c30a905287832d1c52d862b07822e32315c1d91f66185608488391042) (ReplayFast.packedGroup 6 0x29c2008c17b048e17ac050871b034e167c29881070026086406990fb0b0a03a432f854b0f660042009c00b0c2e091c2f580a10e36189c31281a70b3e14c421292bf0e9643ec0098585057e10fc8a3410785b601e2074cfdb0e9d0336066808f89120a5203cc1a70b3e14c4047877f00f203a448981a70a62167c60180e98e3618fa03cc08f0efe1c6c0d3859f0a620d9407486630cb60d241a185c30b8a0e2c03c8c5905da09ac66340e986ca43ec1b2808f0efe1c6c0d3859f0bd614c47d589e10b0a10ac07486e9020e355c0aa883500d2072c2a78405148e28f48ed880f08a1041e04785310b3e069c4f080e90e96002c04783650a62167c0d389e10e36161421f877f0876189c31286210bd602744a780250f1e05ec144854f128a12c40aa8fed148207ec27b8a4481d31dfc2a881cb1069023e00490fb001614c42cf81a70e36161421f86270c4a188404782c10576027c012878f219d023e12385eb0141013e0278e311c721af471d404f809e1b1c3608e3e809f049c719403d9bde1b143658e68806b1b0c3668e66803743ec7d540138b3e14c40d3843b01561c6c31386251f5616142e99215087e02a47b0400b8b3e17ac01e83c1034e17ac047836505be002c0d385310b3e00d438d85850cbe17ac0479091214e0d9401e800d0432004631082bf051647043b7400b81d214c42cf81a7001a004400985f10bd6424485381810842154437a803d003600d400586311f22174c1e082bf0d26013c27081372191013e01e85eb0b3e0f040d3808f06ca013c005853108822b943b7821905bd03a601e85eb009e17c42cf83c1029a22ba06dc803246a3c5467b401b803618c434b82be807b060421085eb009e14c40d3859f011e00d433d8365214e4244589803d016f14c477982e900db0b6c41a403d9fda08641708d56806b17ac0d3808f06ca43ea00dc62108761242003c01b06ca0d8400380090bfe1dac01a803d0186176c16380e921060e6c54e403d80da00d6003801b06c21dac01e80351499006e3b580b70036041c52e40b7816e1a0c00d40b7803608340838615042202dc736896a816f1c240cb883c806b0e64524401b8036001c52d8a4d0036289c00d876b099a297200dc3ef003600d42f585db0ed6001c00485ff02b21f8c07480b710760e6c06d8e97058e150c0be81290661056601a85eb0ed6001c00483f7007a1bfc0be8567128a05646ab403d8bb60e9401e41599d76027c0f58695187624aa074c53313a5036e5758b22816f2c1492f8b06807b0e745cf925f1739006e10b83ef006a17ac2cf824700121dac00385ff07ee00f400d8183058d00f668c811b0e36196c8c1401b800e0e6c1fb8009074a25ec00d8b04800f1dac1e18007001200f405b8361042e34f477f8ebd0f6a03a47bc86fd0ffe3b5a05bc03d0786002485f8e85104a426201ec03d06c20bac194832b02ca1ba437f885b152d00f61fa80db007a00d454b818b0bae02dc738883d102e1c74374885b02da46dc4e7403d81b60f0c004815915c60fdc01e86e9146e1f8c9178186807b002439f803c82b317ac29880db0e7e001c1e1800907ee25148328191032641942f5873f1aae30ec04f892b0706462484881591b55064e33e8293067205bc13482850d02346c1508cf883230fdc2f5873f001216746ab8c3b02864a8c4a6403d87761c742ce803d0cfa3acc1348d2c81b7085c003c76b001217fc003874904420f0c1b082eb12221ed477c8ebd1a7a091c0d38a970cc6161c2eb8e7110763a5c1a6868a800f064406d80090bfe08847b680e1000e25a41cb89bc800f036c0c885ff04423db4070819d00121cfc1e1909f071a0b740038193225e3cbc1fa81f2833b25b41cb89c083270fd411d419180120d940c9819104860fdc02289428327036c036419180120b741b280db047629220c3c0c313ce420c55040db863600d42ff8187012e0d9400483c3034e17ac3bf873f0b3e14c419c80db122a046c0b782570c7e34fc425801500ca0d4c0ea8aff070e0e2c3cf82091d0a152c3f4901d160613c475982691a75023e2cf808e830f00d400482dd030700243bf83650b3e069c0c181d5030204920c1c5eb0efe167c589812482fb03a42c4918882b33a8c0c341259aae12d44a240fd92c62512074cec1100902de533925f14d1025e00482dc811f06048e1406d946e00263b6806d171201b43b6876b077a023c0048b8b012e08445594097a3d227ea047c09700120b5c1fa876b0e7e023c17783c305d600844a08eff03b6234c14088a301a245ca047c76d00da2e241de8097016e0fd40d5876b011e1db403685eb0dfe4a547b5816501d227ec5598599161102de036876d011e06ac1de8a97016e06ac3b5876d00da03a62728b44816f2acc58b89fa812f1db40368b89077a0024108876b011e1db403683fb012e06745658b9b126624da04bc76d00da2ccc05b85eb0a62002416b83f5012e0f0c39f83bd04221dac047876d00da03a42cc816901fa2b7c38486a50cde21e42a481b9036a064403b8ad7082e16740dd854f186e4a746d740fd877a02dc074808f02d216646eb878310f617ac8dd905681d31db403689fa816f0ef43b6806d152e2ccc047876d00da05c479e86ef10523a5c3c188711ff627ea04bc76d00da2e24036876d03562acc036876d077a2ccc036876b0eda))) (q (q (ReplayFast.packedGroup 6 0x39ba163c28d225d0b061468a9a857f0a3479042bd851a18da15cc83300490ade1468ea2856b0ad401242b3856e009206ac0d500490ac6158802485270acc012428185020092067c0cf00490a0e1468ed684ff0a3416d4253851a0b72122c28d050509061608024841b090401241b985720092065c0cb004903460688024820709fc01240d7835e3eaa069c0d3004901b62f3874e801f0a941538d8a801b002401283f5001a193476a83f7128500361fb8009001e040c6618045001a0fd40dc800700da094c0f9406d827a24a406b852f00d906e60048025001e3b5430c8617020624ec1f78cc30eda1dac1fa8ec1037204f44948fa7041a0d9c4998e25053a38020dcc009004a07cc12181b908e6050c49482568487090c1498e3884870a441538e1282071cfc7428f7512ae0fbc84c400f9f1e00340048ec1004a0fdc1f7800f0e7e3da488782bb152d003e00483f72216028a006c009217a003408183f7014500360048243001e0034122861b0c323e3c39f82bd05fe0f0c7cf42bb85760a941538d811b2214f46a942bd8e7e002487c42bb927a0abc3bd42a99c4a0a746ff4293853a381a144c693039901e62c78078850b163c91d426b8b1e42aa128c58f09e909362c787c08477163c5a941b18b1e06c2117c58f237906a62c781a88443163c2be421d8b1e087210dc58f115108562c791468423163c44142098b1e31b2101c58f1ff907ee2c78f0283f3163c35641eb8b1e3e420efc58f1e99076e2c78478839b163c31841bb8522383a0dcc6710cde2f920c1c18305560abc6ac41b78c8e05620dac1b505420aac71c41b59bce0a9c6e741ab9c720abc6b6419d853a380a0cbce11053a0a9c70240fd801203f401241939cde00d20c8cacf00e628b20c3c58f0b0a13d41018e94830737941548d8482fb0024665417b936a13e205bc0b702db01cc45c40b7816e2422093c2bb024d02de05b83ed0012009411a8231128902de05b8235046e0e1c48140b7816e23da0b1c61720f505662de908a82ab163c11a8b0082530fcc5244127928a009206dc2fd232a1b943a740b780120e64012406da2763b5c30d86fd00d9029e1fb89448147236415e802480db0c0c196405b856a0e1a01ac2bf1aaa009651b8025146e00d47f680731c8a2ba201aca3700e62ba4003821a804b030c10d4023858600d401e400b8e32069c3b5800b240e0f3c1e9802311aa23244628f93116d008e039890880171dac00882470bd614c42cf8ae50e3217ec0d38769004645d401283cf07a6002c03692870a9e1f14232805b08ae02841748225024e036a036c00b004a1d8c38c81a7004645d489180110ed21dac8a480a3015204a478680b70a62167c57280230bd6448c008800b015200943b180a3229204a495f84570e32069c8ba805b0bf611942a881c9105a091c2f5834f02a9002e012876307a60f3c38c81a7004645d420b859f224600443b487390ed6002c12385eb0a622b942fd892b1e2601b440591490912029c24781290c624afc373846500b6115c1a78225024e055605085ae824f049c0a884ed12ce2a320a8cbd100e62a22093c4f7067a140c0398a86816f1a4404bc4f70a062dc2036c0110bd6069c2cf817b02c6153c1a0805b03a9009638c85fb004612a40d391752246004439c800b0bd614c440f83cd0e32008c0d391750e72207c00882470bd617ec35a81f9024d008e2cf91230e72002c12385eb0a622b942fd81a7004610f488c8097004a1d8c26884d70ba6049c05b816100d902de2fd85310e7217ac2e9824702f64a1c8a48ec5232a4afc30d80b71d41049e3b582470e3217ec0d3859f0a62054205bc5eb097500962f591230022008c0d385310b3e2b94005843d012e049c05b817b004a45242fd8739091a174c054874f02531bec37a8a190c6102de01181a7224614c42cf8ae500161dac0088769087a025c09385eb0cea091c2fd854f242a028443e85150962022416f82c1016d049e00585310b3e2b9421e91190e7200442f5912309b6134c26c88cf21c2028c939855107ca485437a91e50c620a0c34c409797c20f4c77284788047004412385310b3e2b9438c85fb034e1f7c2208eef00c2008c7b683d3178e09340e4806d9d8a1542011c7190b3e17ec2988ae50022110444481a71dde17ac33a876b048e025c0948023014201b204bc5310b3e2b940088441002a17ec38c87df22461ce42f581eb12563c4c7d880970922106c39c8126812f17ec39c87190b3e14c45728011088222240d38eef0fbe17ac33a87690ed6002c1238629060218741ad926b012e02da094c719034e17ec2cf8531079e13a2093c5eb0dea1d3a083c5eb234d025e12385eb01420d9415d8097057d008e12385eb0142008c15d88550e7e00442f5858f234e01e2011c8550e7e0d9400885eb020e08d4140874f05be1bec31880232246127c28d876e820f17ac12380a1057e0d9404bc14105bd01e611a889880370e341a0894a802301e40088217012d0046298859f034e006c00840cd95aa3e4c54a4011819a004416f807881d3030c52440cd80f20fac1b282470bd60284008859f0a62069c38d800b06ba198c32d916b17fd004610b82470bd60284313862500f2167c298800b002248540a080e9087e05340668295004a1e3c16d8f13057d03a610c8ae50edd004e1d28399073e) (ReplayFast.packedGroup 6 0x36941488da883770aa415381ba88db11b47204479854e0a4470a446d853a3832235c31d243505f61fb8241001205f41fb8127013e224c23582379d8e23aa0bec23707ee00240938c3b023e027c0be8383040623aa235c00907ee0fd409e8269079905f61fb817d024d03f61fb80fc88cb36146c186bb1b0d114e69690ed19e911065ae8fa916bd10f635d8d70881714c48a043c596c6030c527425f84be34c21d8c6d705150eae0ad90b68743077c3b3435f806618ec24e8ece853f13bc14f434f81523ac2008c6fb0dea00440e6433d878a09ca19cc3ad103e0ec206dce8501b50c9e1188235024d0b3e1d582a705423792151c4fb145d0a7e2f080b914f61df40b2881512f90a6e6d58329000d08a6008870282e70dac0ae82a3000d04c600390e51b55039e670829b1a15039603a8770813701141d04091812230cc1878c5081230c241838c2880cf0fb4029c693024d00ae76c83a88003024402980670002118429890e301ce193c118809b01ca416c4d8865b0055014e04880e7000214c481582310b8e14dc2b98569026211dc03380e5052a0a1402c8053191d04c6048800108c6039c2bb8131064e3a6c00085312056147428f800d044d04c600080e70a6e3c1c0008339001214c4815851d0a3e118c2bb8e9b044d039e298853521ad0396298902b0b8e16e415984ba81370ad411440918a62000481585c91ee9019e86e8000805704c4647400188160004193809a800b001460b82a7181d001615280668003026c326800506be0014000802b181e019e1578c9c805715a42b9802b08e2001401bc14d04a500ae04d864d067a0016000840b01360c94002802b0562323a002c40b0136000419280051dd2323a002c443182232d465e863b093a0a7c16740018816026c192831f060a08c42e585c90a6e0b0c033844100560e3c00288fb069e10f401b846b081600ac192831f00020dec651400188160b0c2e485cb063e0e3c1928001196a32dc8e28cbd092e267201bc2c3069e30d401b805380a632e201bc23111f600fc29b80590f6e08ac0d98cb9006e1b246564037801215cc2ba85770ad20dec4b78cb5184a0fe401b81530122002411688e90fae1f843ce8775106205cc07280e7066601cc5648bbf1f6e206a002c40b013600141928c108883019c2058005013619342208c170a6a15cc2b4845308de0a2435f8c1888a711ac3648c1480cf102c002809b064a019c2208c1080cf102c04d8325000a019c608413197fa098c63540678816026c2b4857308ea11c419285771d3600ac1488067052200248014067846214dc2b98577042a04c449a8066888300044ab443d80f60852205c40b10b2026a205c5690ae611d432485350a621c0c04d43a78446148c10f427d85a2293a0c4c00905bd00062e385b9097a10f4000851f031243c41e04189801a0b62000c5c70b7212f424984430462172429b85770b720114142844100fa00040c48e9a80030ad401585310a6e42dc18e81c9197a32d431d8687074e21444298eb91002102c000802d04fa0dec5fd4441801210f428e851f044d10fe2e385b9097910f62e385b9096d10ee281850f12e1057620d856702ba22f4003443393f22742217cd9d000d10860038ec51b55106e198871d000d0cae1958006881b11342248d7e88031a745ba43fd90ce021a0f4c5770ae614dc0f4437f8ada15c4033430380920a0a094c2ed06fe037e176830301be0912074ca3114c5001e09492c3000e03a45514007966a1dac59b88e7000e2c921fdc5d92521080e30c820280371cfc00d43f38772293a1f6d0cf024d0a2611a828883732bf40dc4287850e02da1f5c2370dc20732177c64305dd0f9e2b984008483355c12043e5821a02321e0c02b069f0a4414e8c9c852f02741a7426f84de37141558e0e84df0a5c14e8dda823f047c62682a718c1047e15082ab193904661378771023e046467443b980e60ee452e43ab875638ca137c3c104dd0f5e1b882eb06dd0f361e682a7055633ca1e6cd1d054233ea1d5c2ab1b990e766c282a71ad50e560fd838e823f047c4868770823f243408f42898caa0a22009c01307560e741ca8a628117110c04540d78bfa035a1e5cb73131a14142778be8823304640898cde8783045c1e0426f9a8e04844cf426984d209bc1368dc887930724111426f84de09a21e3c5030a0e26aa1e1c07313a10eae530807317290ea61d5807307510f064868d47021e35aa1dfcecd0d3d0ef67208e370d8e38f21ddc7690d210e9e31d840c807b003401e43a58daa4364304404f8f723f041eb403d84261dba011c04f00461b2401e42038c42121c10143a18bda4374141815922bd0e7e19183171f710e662028397973244ca1c5c1eb0e9d0a36146890483270a340c94367851a24fa02dc28d2179009602d802480f301e40124125851a0492142c28500490d9657b802484ef09dc0124361935a0092010c021004900260048024837b0a340de435f851a3b521aec28d0efd06c60d8802486b725540124359962a00921a9c28d125d037614680dc869f0a34590434d851a0f9a1a4c28d15e10cfe146878a867b0a3463d4339851a3c9a190c28d1e5d0c6e14690be844308840124303851a3e0a177d28300490bb6146906484970a341254215842a0092170c28d194d0b761468cc285b70a347f142d7851a)) (q (ReplayFast.packedGroup 6 0x55c6a5411f8bda047c44985e705960f4416482271ade17542df85bb02f6100495880e1044a45a430187f48597094c08fc11f0282047c0da82cb0bda255c0a1848f891e3842268d0391182059437484d0823f179c2f682cb023e1004232cd6f029a361208fc3a50b0e01cc2f6811f14a50e962f385eb030605941d285eb14ad0e96039855901864a04417411f8baa181c41f88610d3a0b2c8a6811f0749060e2f585ed03062dcc2f385d509ea2a4448e8607107e218434e82cb229a1b5408fc6a10cce11940a6811e89eb17ac12c41838e9a13440a68d891a9e14f40c190dd1af913462f585ed048240ac15d44c78af60bac1ed44758a2e0fda10cc21907a11136332817c86730ce4077440d8b4a0fda1fcc50709f62a1a11bc6590caa138a0dac4e9024e090404f866f046e06d2094c6650e9a04a2150cdcb054e372c1508de0871311342238d39053a34321a6c5d71f950d0e52a807309e90bee33784e885cf44c4039852485cb11d41fb4097812e131a14cc55f00e62a32098c36d026109e616d84d084b70c941c4422d82520d320cec61509fa079a0a9c67309d104d60ce8e2e807f0c44173402d898a0acc1588d611b161a1c13c8ee71afe04d46a482df005a339401f814b0492360c30b8497223e357431182fa805b0ac41598d61026a352404c82791dce35fc1fc822d1b160144016825b1aea0dec14c87d70fb21dd41b481531aa246746c7830b0751096e15981351a920b7c1588d6104f23b9c6bf8d8b0d0e0b8c172825b1aba0bec3eb8801118605346c142e584f2001a09ac2791dce0acc16f813b026a360c2398ce5081a0fda015c37b00560a6213cc2b10566358413c837b1aea0c5c6bc427985620acc6b08d8b0d0e189413c425b9aea0c1412d8d8f062635e46a88343233e186c86a425b860a0b9412d83431af118963ec8369060a0ea2311c687007e1f743c08623049218cc34f4623860a1f641b487dd0f021a1c34f83a90c720dec6c7831f1ae918762e485ac8b433d2c7e1458f886a0fda21ec43d0e4116262d083f6878f0f1c2c7850f0b1118564f98532827f049c09f803487cb110c1f2426986e60fb2004c00904d10046004801081df0024077403d801200f2220c0090881184600486408673002419c44cb8012132a1d3c009074d05ce004817281d3002407443d780120f5a009c0090025013e004804e879300241e44191801206421e3c009078d0d26004834882a300240a840cd801203321f9c00907e5107e004841e8c17002438f460580122b6a292c0090a490f5600483d4875f00241d743b380120eca301c0091d9500be004802e8c03002477943dd80120f722f8c00919ad16de00485b68bc3002487d436b80120daa112c009044916be004890a8b57002448345a980122422111c0090445087e004821e86db00241b645a780122f522c9c009179d163e0048bd08b1300244d3457d801229e22bbc00917b515ce0048a128adb0024568456780122eca2afc00917b115660048bdc8aab002450b454d801229f22a1c00914ed14d60048a7e86e300241b843db80120f6a299c00916b914be0048b628a4f00244f8450580122aa21b7c00906dd0f6600483d889f300245b342338466018c10882e889eb00245af40018a6200043d044f1810a0fda277c6df0dca0cb2276c47307ed13ae004800b0edd13a64c584c889cb1bfc6e044e1890a410c1fb43bb80120eea264c00916c911e60048a51169509f6004827c87a30024442431580120f440f287450dd6277424289770aea14dc29a866504d607e426a8314887b1ba403643f7931200245ad42278012089a1fac6710a1a48fa1e2c009078900ee01d803f04810fbe00484fb14f10e760048cb287333c4c05143298dd20e6216cc00916750afe0d381a105fd0af60048a770186054214dc1a102f2075210bc0091796140c28484c883cf0024348417d80121dba092c0a3048243742f682ed0979047e0d5843d1add03f60048a4e80873a9401a400d9b220a9c6b94009801a0fdc1f780430482050c004811f024e049404f80fd189e010c10b800907ea05f47ad8aff06520af425b8ec903ce47b2092c3ef01fa001c021821700120fd40be8f5b15fe22f46d582410316152c7af82be808700340be800907ea0fdc14d824100860492146d0dd067e0a3415d417b8a4e05ea148c2d90522347216cc29d054e3422154c479055109fe2488d1c82f705ec137c26f055e0e72137ce33054a361207ec00d01f9029e053827e83130624270826f014e0b6410c837085b3049c05382d889c3029c270876e814f029c0c444e18ed609fe093827f03110b6616c818881df03bc8844011848e00441b542298c2e188c1144189806a034c0c4812689b711a433e44d98b3e481226bc3d10499134e14581df1e3d1346176904285bf0fdc16f44cf8886326a266c64507d513260398a80898f2df42768b74865722f419544c587ee09fa229c59f21220872134cbdd17ae13ac5b9426784d2114a130d0db04ce098467a426784da099a261cd2f1a52127467043b181520ec201ec223007a089a15bc1eb1ee9079e00e82ed01be0adc0f385d2896b121c0644335866a340a254c2f1045510f6157843c894f1bd437d81cc893f0a946734491854e0abc66f448f853a381223cc2a7053a368a236c47908d90a461488d128553) (ReplayFast.packedGroup 6 0xea009cda1008200740048013031a072c2f5801781b60caa009c0050082007400485511de2186c003871d1b3a0c0417f83410e7e0882004c041000a002400980171de2186c32580372172062c09f82b9085d00de01b88df007500de8408035044e3e3c2fb85e700da3a1430e4017802e04f4004803b002f17ac29880130012258400290b9011a13647d68419082e005c02b805904ba00d484d86f506e2315421080791f5604c2009c0090082004c2128fd7020e1cfc02084250c321fb4046828b027d004e2db80090082119c22d80130b7217ac2f38db90c3e1bf4424836f008a0cbc86682110c021612009c0090082004c778803706de0104004846708b6004c77880370dfa1d3c2e485b7008a0cbc02d90cb1f59016e0a3813d048101161a38344806f1bf4424401388ce16dc00489610a62105c7b486ff0e7e1cec01b82871d92434c0f580d71f560d44009821e806f3da420184170a62119c2db8009000a00dc03d813f046a085401dc147048100de020803707fa0dbc38d81ea806f00647d64013828e05ba004c0091da2116c81580410c9e36e48748961104e09243a7825b0b9a13a40a383d1230e137c337800d1c99002681580410c9e36e487489610492096c4ae4005800a1314004824100760a0c26280090482193426280f50013002404f8005002606f2004c4c50782001400980090bc2011439c8036808b1314093800502fa011445682c7062e43741a4833f08da05dc09a82a90a7a09644358e1b053a37f2022c4c5037500de04e81bc800b00dc002805b0089001602d801307a213140518151000a0b6c052826f023a04846b786bd1ae10296307817d00b613140518005014a1da4055400580b6004c26283d10232183c05180050b9e02a416b8b02800b016c00983d1098a0464307852b02f610d42fc800501460024245822d00b6004c1e884c502320376307817c80b7004c449805b0b6e037400984c500120f0406f874b052d037e00983d1059a00243a7873901be0fdc86e81590a3a05f206fc0dd098a004c1e880df0962143424740df81ba1314148813508960b7412140dd802622ca055c4c50482002405183670e9e0b04176801311d60914314822706ba435c308822503ca238204dc1fd0321004e262801301360bec007409b823e131400980dd04820b8404d85230c1a43747d1409b823e1314009824106361314009824105c2047c00480dd0e960b0404d80a3000a16dc19286ff2056037c0a782790156174c0ff82230b4a2eb206fc4c50026028c120811f0c9a1bdc14483250b6e002406e82c1000a04e40be80df02522e1c2c18ec3074d037e2db80de81bb131400982410136028c00283f71da2012406e800f05c205fc13780090c1e17840be8a430459047e262801301eb03d405140dd888e112c137814902a1026e0098045898a0492009c0130286026c01bc4c50369004e2628157001213140938045027a03740c180130286047c16e80370376096c8154183898a049c19380090e7e3a140c18394832307fc10081da83070c7c12540f580120d9c3a740bd89e60d0a04bc231046a029a006c4fb0a0e0fe40398592801313142f585ed017a40ac00680090306025c1fb800f088e0122007c00f0355025e2f6800d017a17ac8158009006e03d42dd85e70266025a0c1c5ed001a02f42f5902b001200dc09e80f4806f139c23983f702fe255c1c48242801317b400685e7001200da0bfc0490892054613f8491093d01260bf82a5055e38ba004c0bd05c2192407a85eb0bda40ac00684e70bce0b7414180a3029e01243a68279057606440048b7302fe0b1424b8d6e81eb17ac2f680bd2056003427385e707a2224c07a83f704a6089c3a685a502a20b843248471086a0f2c18182ba82a30f4407a83f71126139c8158253044e1694237843507960a344a140f58a1614040a840bd801a179c2f680bd07a20f1c28380730876054205ec00d0bce17b42dd80bd04820c9c093835301ba04b409e809f04560f3402382a108920fdc04bd139012d02f62738097006e410c89c80f5025e064a01bc3f7042e13fc0a8400d801a02bc0c180bd006e090205ec183006e00343a685eb0bda40ac05e8191854a0abc7208e2f015e36a40f6831310d603a470d8317128502f62f685e7001a02bc0c88073017a0af41e4894283230034057874d054a0abc72085eb08d6386c18580e90646250a0c1c00d015e1314137400d8bda003444981830282047a0c1c5ed0286224a0abc9570369047e1678957032d00360068253001a0b0c08f85e70bd617b42ea85bb02ae24742a1854d20e21a7441d883f0fe6218425284a30da211f41fb86a1208a15f20abc00d058611942f385eb0bda100434e8b730bda17542c382c902ca060a006c11f0bce17ac2f682410e9a40ac006817f02ae35bc200869d057a06442a18b730a7a4a020abc1570bd617b4137811f0bce175415382cb123a150c2a684d120e20fdc41d85190fe618d42be42cb82ae0e942f685eb0bce047c120902b02fe1d3400685d50a7614f429782c9818641c47488873107606442d887f315cd05fe6b482a71b01055e1e885e70bd617b43a6824104de089c006902b036614ac16582a71ad2055c16482c682af0a9c6b485a503664074190864902ae0a0c0bf861085970b346b742c99ace055e18b83231aca)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2406180cb172e480c0c2866f0d4a3e1c4378879075a35042a48ff9153e0d0c05980fb01b1032e0ee807309f21c2439985f30bbe1c9c37486a510e21ec474b8391019614ca061c00300e605940b580bba4062e5a059c1dd000601cc11a82210a6614fc1a1407f841e000a037c1a504c5000e039852f000603745cb400380e60f140018533016614e40618527017608940a48147048601fc0e0806f048102ee03983c5073a02ce03983c5044a01cc1e2852f1ce220f440b88390b0e14b400185330bde030c2938505016615c420684c9031e001c0be808d072e101406f82d9017603ae00280d281bf067c3868445105502ee1b18f570bda070425e814d073102ce039852f0186149c0018533016639c441e8817000a034c109816502e2001c01c82d9206e13a2059c187000a17b40e080d310460ca43a7406f8c9e072a020c4f70685000e039852f0a060104001806900e614bc2ed83c50c0e20ec74b87b10a0a07642f780c30a4e16ac08c80dd172e161c037840d016607bc2a08495093a237439680bb01be00e407582d8817701cc06e8b97039206fc05d80df800e25fc27440bb80e603745cb84e90bb6181c41f886110720424039850503b2394c33782d90d9e1a841aa856510ae414c1758338816701cc06e8b9702ca05c4003803901dd01be2c385db0c0e20f4406883b0fe601bc0359039080e07b40b38e8f094212043ba878d01e219c47e885630619010603983c50449000e03983c5044a01cc29785db078a181c41d8e970a0a07640618527016603745cb85870082348c0018c070ee233dc6028307000e1a2c1b181d305b2018c19a906e808301cc29783c50186149c06e8b970926090c1ce80412072101c13b40b380e614bc2ed83c50c0e20f4406883b0f62030c293850501ba02cc5cb90f50b0e05c40b2800701be0b6405d88a7081903ae72984e88177052401c40b3816602ec2ed8607107e218441d8e971072206408481d90bde01cc2d5811903da052406e8b970a5a161c42d8541207210242028495093a10340c1879906861b6481380eb033607dc36790250cce10ac17241f78d121aa4353874283370de439a81f70aae066c8eb8eda818706cc0f380c304450a961cd847884bb139c286825d09f60d0a150c1310379027e04f910281c72784071408b90ce022a14ec2d30ce20fd40f5902d0da500260dd800903790a5e10882628523121408641c1800a034c25f40418082070204ec09d22050a364338585011205ea143c58f0306138a141c42d09e616542ae427f846a3cfa13cc00501a60a5213bc1ed1af909be079822a84c704d42c2421390b6084c37484052069097e2c781b484bb163c271425b827e06442a74253837a44f40da410d8b1e137a044c10d0111092e086889a83d704340f54087821a021a082c10d020908960868224848b043416f4227821a089a10fc10d043d061e0c383d08307060c1e8408181020f4203dc07b07a1090e27883d081a7034c1e842358a420f42116c51507a1088628d83d0827304e41e8414382860f420a6c14d07a105060a083d0825b04b41e8413b82760f420a2c14507a104be09783d0826f04dc1e84147828e0f420a4c14907a1052e0a583d081ef03dc1e840f981f20f4207dc0fb07a103ce07983d081a303441e8413d827a0f42105c20b07a101fe03f83d0826704cc1e8421b846a134a10bc5790ca507860f284d6809f07840274215812e086a109c5870699080e316820281bb030c06e41fd87060ec2044c443011107ae22185288397110c21341c18886108a0dec47707ed06ee23783f6836b11c41fb41ab8a220fda0cbc46107ed064e23183f6832310441fb418d882a0fda0c3c51f07ed060e28c83f6810302041fb417f88ba0fda0bdc45b07ed05ce22c83f682df115c1fb416d88260fda0aec46907ed055e22f83f6829f119c1fb407b80f60fda03ec07d07ed020e04183f6827f16741fb413588720fda098c43707ed04a62b98073139504962b3807314d904862d380731515047e1e18554823b05b42d441198b5e01cc45d40cd819a14d207ac1c106e1037606e807301df0b6406fd22709d1037606d80dd0bfe05f206ec5ff0016181206dc0730a09035e10983d08197231c20281dd256e02bc81a40ab8e1210b4336859507fe401c40b872d087902a66fb825f1bb9029627480a11cea480446540a180e640545cb408d8dd202162f691f280b7191c3e7403b8a3a0fda01bc04d0c9e40ac6dc803704b63b9a01bc8271dce01343278db90e9e00ec3ab80370c9e08c400487390e7607ac104865b02fa393c02d806d8d961af4713405b9e8237cc13191548077209c815804d0c9e36e476880090075016608c8045829e0f4201dc2310b3a1d3c39c81eb01ba0bd201bc00505620acc8158ed10b3a01343278db9000208c4004882704921d3c74285b70b9a1ce40f58437006e2e843ab86572086061c17380ef07b6392a01bc2f502fa148c16f401d949a0e4c07e40178bf61c5c2c240138bc224aa004c0410012004c327902b1b72091c0504013801201040098fbf000a021413b808505bd004e0048013039e071c1984013816e00240208013002e021403e9081045600d429b801d0e9e36e430d910702e605740e582f6803b3e3c2de85c30e7e16b200bc0091fae17ac4a880170aa1004e00280130196) (ReplayFast.packedGroup 6 0x1b4c3bb806b0ca2093a039cdaf0612390a02dc08502f9006e05380130bda006c94a894b0b9e08fa00dc4790356061c009801b010a3dd443f873d000603a42f680a7019200141248ee705a6185c48f86b105660e4c3058ddf1c15006e0c380050036035400ec2450145006e8be80a68027016c0d5801b0dc2183c2f68005002615a42b5856f02fa04fc0ab87031366062415c8073097a173c2d68163003901ce00d805b002604fc4d981890ad615a43a581fd1685004e00d874b00b606ac3078005013a062405c84ad00e6004c2f08b4324ae03b430086e106fa05f438181630ecd02e604e824100b609140c340ab8b9e17042e3837d12ea411a04ec0b9013a02ac00d864d00b61b8430785ed016e12ac2438489039a04c40be89b3002e429c2a7821124c502e600d85ed047d02ae2f685c7000212f204ec01b0e96016c3078005095a01cc00989b280e7035406780b70b9617140b090e5050a180414b405b803617b402d85cf02c23b141c1823f0311016e00d874b00b612ac009807280f33b9c12040738036192c370870280b7016c00d860f09ce17b403c854f24c613ac039407980b6006c370860f0bda01e40c582fd24c617d423582bf0c0212f40c485c70b8212141be89750ece05f203cc00301d2006c30785e109d2421456189b30cda133403c89dd168607ac03fc14d048101e6620830f18b9016e00d86e10c1e139c02d87030b3e01ce27486e90cda1c8c43c8f05000626fc7e181e680b7006c307874b0ade15ac2b486e1000a185c30c864d03120ae402d816107063b1202dc5ed13ba05f42d686b5003b0df4332401b8006003607492950039000e02d807900061d2c30784e9001a006c00185e5096e11ec0e08f9b0ed2001403984f90d6e0b9c1a184fb0156059c1698e34801b000c03c86e90036003405b876909d214c42f28493000a01cc2028191083a19b42ca807f09f21c241418721068611044378877090a3d941f380d3021219fc87381d709be1434227850501c248e203fc00d099501e6006801b252a132a00dc0730a660034003800300fe006c06b87690006016c00684e90bc6166c039839b08f21cfc293850509f205a40ca89370e120d5c1d686e905f1006e00d809d0e7e0a9200dc507017201fc10f800300b600342cd8531000a17dc265873f03ca041c4958b6d06da006c42a81af127201e203fc003043201fc001805b09d219bc2cd85310bee02e4283839b08f21cfc083809d0196183c6c180c30a9606fc0e389e119fe097a061cc9f1a9e00dc827407f80b6000c061820f00fd0276001805b0bc6166c29885f721220272065c05b000605dc0c081c9073611e439f8b6d0006016c2f185310bee0272061c219000501fe001807306860a7c282405b801a001c274817504b1003600280c300fe03c408c800d043e0d9406c80cb012e000c3b4803b0bca16242fb8ec71a320b4c85a805b15da0484037802703420496142879b0455009e4f080270852404a02dc58f0b6a016c7cd40cb81b20034001876901e200ec061807f043e04642c485f7034e3b1c06582d3026219547dd8aed01962784090cc97193a1af465040d9800603c4006803b09d2030c03f811905a619bc71884fb068602ce01d85890b1e0a4417988bf0379020e04180d8814b16040e181bc801b000c30780730186000c2fb80f10b12046400682d3016604840e381c309d219bc05280e3992e038c71841218166003400180f10b12048400180f10b12163c0de81b50c8e19dc00180f10b12163c0de80b3018601fc2fb86570caa08dc26e85c7091a01bc0804121818601fc03985050a660d0c53d861303e90036061807f001a087a052c5070a6500362748363000603c42c485f7048e09643b4800d08ea163c00481cf04ca346485a87cf119a0712006c0c3000600342c5866f05a601cc3b485f10e5221bc08481250e560294090412580fe01cc2b681251a0e15da052c0c30efa02920b5c1ad0379059e01d84bf05260acc05340f1818603c403f8247043d046612280c281e301fc0398505016603c427480030cda030c28685a30b2a07642fb807507e2046407081670a263aa47cd8d3b199a3fdc2c0857f0519059e06182d311020d0a08cc2d300ea143424c8d950f22158c7e740f18186185436d825881bb034c11a88a12405036e35b80228187000c10c80b380e6149c03f807301e202cc282807309d213e48ac91f908f102ee2c4858f04a502ce0788073172e01cc03f8505032a13e427487091f39029603f80da8143121413c407f8006035c06180730a660284001807300fe059405d407f816601fc2838003014a101427280a104b1029605c8ff110e21e9400180730a4e029416c40a1818618542ef8539016601cc28380b901ba163416c819901e213e43c287110b6216cc27480a10f461e943c18d410fe621ec3a983a3094903c63b4800281df09ac14840df8322370206ec07f00e6149a061c07f0166000c039876909d217c406e80df04b2177c07792950a4e030c07840ef800613a403f80dd01be096401d80b300e611e429381dd0bbe01cc00187690be216640b580ef10fe03c6374872681df000c2f284b70b2e12ea06fc19109c90376274807f016601cc293906905b1036603e822a819719dc0db8214816713a403f80730a4e166408e80030ed2418c27c84790e66)) (q (ReplayFast.packedGroup 6 0x439f804d046202541ca80bf863e4a5204ac10302aa0bc44a0833712be0f5201fc1330e7e00fc0698149012a136c026864f046202fc06083e90206008c1158763128103061ca9251095102fe026864f00f602c67b481ca812b034c3fb403f8292136c1188001009a1cfc01f85e9012a051c06d40998b9e09e204ac22d1eca121467181fa807f1cfc026864f000208c40e590e3030e01ec0fd814713ba036a019c50f09f60a62018c40d0b12088a015c3cf08f1004e0158245002500ae68b82d3002734bc00980311a2d004e009814d1a55004e0158d0b000a34bc15886bd0d8e34c40098d2c80631afc3648d31018234b2015c005006200ac68b80c11a5a1b24697402b806200ac696905b005634b4697803104ea00cc0a080348067195434388ab0c92338467f809501e234a402681971b7200fa015cd2f0d0e09d43638d2b027605146758ce1006a026401980f11a523b9c182831d00563482019cd2f0d8e34ac09d8ceb013205146708ced04f649b2018cd31006234ac35e8d2e806334c401881431a2e09d467081b9012a1a343ed8789017e02e401984931a521d5c3618d2c806334c413a813b028a33ac0808ce101321f6c3c480bf017200c4019849319ea34a43ab8d2f0d7634b2009ccf51a5e0aac31e80c10caa1d643498ce1006202c411e87c706d2004c67590f706e60ea2009c0c10eb233840188d2f0c7a0aac11e87c90f1219540708093018a044c00980c30986065c3238cfe816333d418880b1099a34ca060c1070182050c1698d168183345c6708d2f0146090406086cb1a55030632486550e4a33ac088809301ce1d5c6948cff0181039e0888cff030d00fe1228d331a5634bc31c803f19ea192445587ab19c2039c685849b0d0e0efc05c403f9a5634cc69782ab0212338424d8031017234dc01f4109825e19e43ae874e820f345c69586cb1a5d04066758d0b081e34c207ec0c71c560b9c2c78fbb0c29007e00f81048007000c61640f580060fba078c00306bd03be001827c81db000c21940e980060a8a066c0030199037e00183f281b3000c23f40c180060302014c0030051032e00183ae8193000c1db40c780060eca062c003055902fe00180be8187000c06340b98006031205bc003149502ae00189be814f000c52e409d8006295a048c003144d01b602e810080cf16242cd81ca804b3ee4077400d8006003400280b701d213a400882d300da024401183190156027401280a70482019c752879f019e0a443b48315117e040412a88348157000c2749295010a0ef423c817d0dde0e4c06f891c813b003403680910046197c274801105a60c642f68ac30322096c2a381ba804b003403680910046004416985ed000a02dc057864d013a17fc28786031c5202ac3708a991c323ea41ba802508f102ae05b800d00da024401180af09d2004416983190bda07340558702815f17b404288d10715027600684e9002201b41698091063217b405b809d094e02ae0c88fee813b000c006806d0122008c07485ed000a42144d986b50d663ea43b48763056a15341c391d08123091400840798e4621ec3fe91c900d501b6008800d0bda001412283f106b601b406790f105de19141c084290bc2416c205825b0cb2195c07a801a80db003403c84be8037393c036801a80e7000c28783ef0b6a153200dce511c41004600681c104f221fc2f6800501a63ea4008817d05ce1adc10c84e906e219bc72a838107e20642008c003001a070413c887f0c961ba420284870bda00140698fa909d21da4008806900e60b0c77380fd0cde46dc0c4801b10ee2b0c33f819108a2165421684550a120a62039c8590481004605b800d038209e443f864b090e077c3b484890bda00140698fa90022028c12080451e2601340398545005a26cc1ea8afe80e73c4c2e085c7070a042c19b81a90155004600180b7001a070413c887f0c96121c0ef84890b82171c1618ee701fa062400d8ac30322151420e83f1046609840088370803713a437491b710f61ff478983eb238e2bfa009cd2b021e365a006c60f001a001400d86e9012213a48db887710c217b48be84b5233a1934158801309ce02dc0be81df013a01cc0c3409d800613a407482d3108224c4350836b0cca0f4c11240918172024412282408123006c04880b909d21ba48db88770cfe1e54430809d0bc21d2c00680130bda001405b80cf01aa12b414980c30ba60eac0ad8db108a6151c142860f016e07ac0be84eb010604d400b836b0852099a04ec2d309ce144c0d58075013a16540578123053902e600280d300fd024600180e90036003400985ed012236ac05c8235045a1d2c0be837106d617840058229069e421475291c1051502e600d86e90026139c06482d3017213a2064c00301d236ac374822702fa13a41b591b7001621dc842886110821a848e0824507d9030e00180e924ca024205cc7690076144c0a982e70aa6474c42f409d8bda07ac267906c80e721e478285950c12079a016c40d0b3e072a00dc05b00063dd4396929508f2021411a803b0a2613a4074839300590036001801b001901ae00180fc805b000c29a81150af9006e00d80a70026139c2f680050926453c7738359097a121430781eb000619c407482c3233a1ba411c84e907e2476c016807310ee03141b587d110c21e1c199827304e2) (ReplayFast.packedGroup 6 0x1984150857100620dfc65d81da80b3058c54c828900b212fa033c0eb031a12fa032c40d048606d2031c5890369017e25c841a809b013425f4059802600d202bc6570ced013600982408097001413c80131e2600d2023c0570346021a01cc039000d00fe27487d5019900f639b8090805b06a40364003805a000c0cb8193002600fc01682450026000c0c9819717e2099c016816f02ae0b4c01e8c99189a09b45fb403f848a20d201ec34b00c500b600980248007004c0018025828601fa001c013000609141b040038006092a00bd0df03cd005612581eb01fe45da001c01300060d8400a81430481000e12280030ed2179c0098235044205140a5827f0f5a1adc173803519e2185c30c864b04ae3a148c740038ed2004c023804b048a08d4110813b0d6e0b9c33883f10c2a39a46cd8d8d1bd236dc34d830f000500561208127008e027a009cee7006e0006026864f0002005423c8013002e019c016919f012a072c01d805906de00ec18b926b08f216dc1188239043e13a41698025035e19bc01e92310a4e04a43ea84fb023e0234732402d802e005423c802d007600fc02cc0d700ab13a4337876904f2033443f86e90e4621bc6a087552256141201fc017005a193c0268067002616dc0008231007e0acc067821f09d20b4c0d4866f2462388a01fc03b0ed208c411c829505e6121c244887f045e04c410f84e904a219bc01e86570cba03b472a403d80e20b4c3378599007a159402c403d80e20b4c337833d1b2500b61f8864f009a072c37f864f009a072c00b8013002a11e40bb831d0ce200b416983e500ea349468d837b05623442016c0170c9e013406e81ca802f004c026864f0462005c1118055039600f4099813703fe03dc079862f04560e7c0168fc11e36017c01f81f2807b193c02680550396004c01e80650a8a021201fc5710ade16dc01f40658c9e013402a81cb002600f411880650e2e08ea032c64f009a01540e580950026088c00b80d3002a16dc000808b00ca12240f180ad056203bc03981af040a032c70f407380020ba403d4065809a000400985b700aa022c32781cb012a088c00b80d3046206a412880730136019403d814d0fed01ee01f81f280e7013400085b700aa193c0e585e9002e034c00a85ad0146013402a864f0396005c069814d10463da202ac017030e004c111803d009a08c4274805500e603dc079822b005a0212039c18701a601340008231008a053c03d817b013601cc244827880e708c4128876104990156069823105860ac409b806b0fee494412683ad07c61fe440b808d236d00fe000929a805b467418f8fb8802f089c009c04d002600fc1218191002e01a4327802d0b6e000411c805503460a3438282d309d24b64337805984e61f4c3944055802600fc1218225002f193c02680c30432004c2f6864f009a00b400a85b7000208c40c9817b02ba083c05281cf03a2071c00b805509de0734411868f0566008a00bc2d308f21c6c00b865d01920f6406684e90b6a39643ea80f480ab11e42db823100aa0cb437181cd090e174c25d80cf1235015616985b704621b740e684e9090e1da433784bb019a0acc3ea80e3016603d2009c5ed0c9e01340168055043201cc0478013007606f409a805904620a6c09240138c9e01340168012811f0fc402685b7000208c401d81ad034a08740d0808f045501ce02a82190bda193c026802d002a16dc0008231017e0ad415984b1041e030406d8073037e06b2039c64f08f2086416980c501820134016803900e638141bb918b0ebe0f62039c219022e01ca06dc5d1054206f401187410b1e085a039c21905a6193c11881731a32082403985b50fd603a2062c2310ee2347468486c70d7a0dec68d8d1f1a2a1b9410440c18a1a039205fc0550432193c026802d017e004e0e58075012a004a05fc5cd00760a5202ac0550b9a00fc327804d005a08c402d8325233a0a6c0ea81a503460a14112818705290156327804d005a08c402a80d3056612c402c829b01820a1202ac03f0bda193c026802d0002016402a81a503aa46747ba4059a4d63dd202ac5b704620a6c11584890ba6078c11281870fed00fe327804d0185005602a8015046201348a280010b6e016411581a50c9e00b401f80bf01460a04062805d00de04d40ef81ad037a00ec0be40c58462013432780830187091c0e540bf85a64514118804d045612c405f80c1834a193c026802d0b6e000402e813502d502fe04184db01631434030c6711c61016606781030145005602a8015007e1cfc2db804d0c9e0004118805d0132089c2f280671eee087c0f281a91eca174c2578059020a018491881bc813300ec113405d85a601d433883f11a350156122803e802b00fc122803f07ca064c026808700aa0a4400a823105a6087c0f082e70d6e097471a403f80ba1cfc026864f007e02c40c34095a4d6467c78d403f81a6025401f8044812b034c39f82b10fee02fa02ec0950272026439f8139026e4514327804d005a034c2db80010462028c140815500ba077c1c240958272026439f804d000208c404a805d01820e341ca82f104de131a060c10302aa250401e820712bd01762db864f000203dc02e80f907ba0ac494e80da812b1cfc2db804d0c9e0004118809501ee017403080bf0502077c11180670b0902fe05f838e812b))) (q (q (ReplayFast.packedGroup 6 0x2dc077866f002a00ac00d4009802202ac0be80090ade13a439c800109ce007c0c180ef0016004c3508767075a00a40f3400b8002139c00f818310ca3c1400b400989d2007c000818303ce0014007803100160274004801902ca00e2018c02d016d004600f82190155003e008800e805f1684035402d876a01aa014c7fb00d50096443806a80333ef400740159f2601aa009d1fd00d5003676d800e801340e400740058bb2003a001c3e100d500060358013001e0004002840709d2000c10580d703ce02ac04e85eb1db9001600084e90006035c00785950ce613fc0f385d9229610c441e85611e2d00060018009021a035c24685cf050e0004002804501020032002c0030012043406b848d0b9e0a1c00280d1001b180c08e824c8007000c0484009800603ec0484001826e001400184c1028e050400c858f050e0434274866f004a000400480150ae200c4301800c804b08dc214887e8033003c0a08147000a000c26084ff02a60fc400acd831a7636640288029012602d2001c00f00060b0c00f801509fe054c00c84e9004a46dc79d8709005a1da410c8147023e01dc69d402d80d600140f884e91c9a3e4c0a3813702820f2469d8d991b0636cc014831300850096007887910f63c143fe914b077601ac0f883b907c500661f880158b1e07c401880010b1e000c00f8147026e09940124003803e000c00280d1005e00642f38589001204f40968015046e046a00cc02f0b1e000c00f81f10446103403280010c8e04b401240038482006400f8033005e163c031802d000500ce00f81f1044600bc2c78064805f0fc4007806b09fe0b44030402d82661924012c7cf050d008e1fd800e8043054c147400d89ce003401380fb212a0432001c58f08ea000a00fc01300d5005623a80148027003c28380210026083c00f80210bce13a416a91c90ff2205c8db86e90ed200fc01240098b1211d4004401385f6008400980ab0ed213a40118709014d008e27482d522a621ec3fe83e3003f008c016837106de087c01087690076007a016c0210ed2083c06f402380420b54122915480430b540f3850f09d219bc2ad801d875a006e93b883f10c220f440b85910da61ca43508705089900262c78000800f0b8c20f8006800300040044019800200da00ac0010175004e283800e802316440348243229613f441e8673101a3ccc478400f80021852006c19d0003004c00040038b1206ea000c001001a000c00283650022005432b865509d200643a5862104d21ba400782d30242199c2db849307e2006c0af8079075a1d9c01a802101bd0066935801a80030014001804d019e17b400682ef0e9e00040ac401580220014001804d019e17b404b801505de192415b4015885200462f68097001a00140018023002202bc117848700a6000425b40118006008c002804d001e0b4c067800d06ca16dc04b865d0cbe00443b484e90d6e0c647548589005a0a8447d85848023000c011800f05a600540588010802b1abc0be40118cbe19740028003009a003c16980cf001a0d9404b8033044a325c113840d04a1000e307817d003a06ac006860f0022004c193800501aa003c04283f10dee006400181f9073a0054044401d801a16dc307800f002200140098327003a12b425980d5019e07ac206803d0006016c58f8d191d8e0064214912100ae05f439c8767043a278401781e8807b10341ce812b00fa05fc041804703b6026c29b81790eca013a00ec00f048a003c01e83e5003a089a01ec099001d00ee1b980c6804b3a1423c4021a1ce11e200fd06308f1000e00682fb001e0b4c182800500220074113832701aa033c0018493248238b471c840d05ca18ec09a87cb0456373c14d839f04490076007805d007500460028011001e0914120820d0019006637e800c8027091400740118c1e05f430780110026003c1138225000a000c0f5840d034617f404b800d0bda40d457784bd0fea171c24387610b0a04c411740138022003c307822500261d8c3af82010e8d004e0078227044a00140018aef0fe90046307800f044a00bc0ff801109aa1ce43b3857513b90046307802f001e089c11285fd000a000c0f580130e8a0084954810500220a048624013801e004c00c801e8027183c007822503fe00bc2fe80050006004c4098767074215d41014013a1ee00740074011881a003c082843f00dd003e009818702a603bc0078025002600f40a1814d000640d400883251c4500960128012801f004c0a681430482004c0a1814d029200f40c3800f02a2112c86e8048807b004c1f881868027028401e801301d6124c25f8041098a19c4008804b060a0dcc05e8d830172010e3f883a880830fc4009403d81d60014026401381d60014009804c806b1d9c57f80fc8027051c00940278082079a009c0eb097e00d402184e1004e0b9c274800500d6086406b80eb00260b0c0c8818d00aa11e48e0803d06de0f8c02f83df0ff1009e01a85e501ae162410c85f7008603ac002801300b246947638d19097e05b40c6805500ae448423c80a907ae0dbc13c88230b8e06c40134013802612fa02cc1bd054233c409a8256806b05f4002804301d612fc0b6806b01d6004c01a87f7058609e4008887f0096122424384830dd213a410d803d1d5a46da021c00501d60284586806700b213b400981370086) (ReplayFast.packedGroup 2 0x66419d85dd000d00060078009000213a406c873901de088c337800b2001003627480090cde00040f3801d005d00062738001004d002e35086d310ba219442f88191e0a204440b86090e521584010800d00160a62007c1b3001302ac0048091003e082a005c18300010026008800903ce009c274802d02fa)) (q (ReplayFast.packedGroup 1 0xe00f80d7000305f400f81e70012000427480d9004620f440b80b71f42002401188391ea60014006800109d23c940018009001e059437484e90e1a) (ReplayFast.packedGroup 0 0x2029c0018091004a13a2000c7690001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26824 : (runProg 6 (evenMask 217) (s26824,get4 s26824 0) p26824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h23 h28 h30 h56 h64 h78 h80 h84 h87 h118 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z753 80),Z4986,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5998,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z7570,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z180,Z3869,Z180,Z180⟩,⟨Z1077,(R Z5157 u78 78),Z1077,Z1077⟩,⟨(R u45 Z1899 45),(R Z6410 u28 28),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2681⟩,⟨⟨(R Z347 u87 87),(R (R Z4376 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1305,Z5449,Z1305,Z1305⟩,⟨Z2062,(R Z6796 u28 28),Z2062,Z2062⟩,Z2992⟩,⟨⟨Z500,(R (R Z4813 u23 23) u87 87),Z500,Z500⟩,⟨Z1507,(R (R Z5571 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2239 107),(R Z7018 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 (R Z825 u78 78) 80),Z5041,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1777,Z6126,Z1777,Z1777⟩,⟨(R u113 Z2511 113),(R Z7646 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1106 30),(R Z5219 u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1965,Z6482,Z1965,Z1965⟩,Z2787⟩,⟨⟨Z372,(R (R (R Z4412 u23 23) u87 87) u124 124),Z372,Z372⟩,⟨Z1343,Z5502,Z1343,Z1343⟩,⟨Z2090,(R Z6829 u28 28),Z2090,Z2090⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z542 107),(R Z4856 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1531 30),Z5609,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2273 107),Z7200,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z5095 u78 78),Z927,Z927⟩,⟨Z1833,Z6214,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z7683 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z269,(R Z4142 u78 78),Z269,Z269⟩,⟨(R (R Z1147 u94 94) u118 118),Z5247,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1996,(R Z6562 u28 28),Z1996,Z1996⟩,(R u56 Z2846 56)⟩,⟨⟨(R u80 Z393 80),Z4536,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1387,(R (R Z5525 u23 23) u87 87),Z1387,Z1387⟩,⟨Z2177,Z6872,Z2177,Z2177⟩,(R u109 Z3143 109)⟩,⟨⟨Z594,(R Z4908 u78 78),Z594,Z594⟩,⟨Z1591,Z5711,Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z7408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z993 20),(R Z5116 u78 78),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1875,(R Z6334 u118 118),Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z7833 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R (R Z4200 u23 23) u87 87),Z300,Z300⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5311 u124 124),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2046,(R Z6721 u28 28),Z2046,Z2046⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z449 65),(R Z4700 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1440,(R (R Z5545 u23 23) u87 87),Z1440,Z1440⟩,⟨(R u43 Z2222 43),Z6966,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u109 Z657 109),Z4955,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1627 30),Z5789,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2338 45),(R Z7470 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R Z4999 u124 124),Z776,Z776⟩,⟨Z1748,Z6010,Z1748,Z1748⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7574 u118 118),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1093,(R Z5167 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1925 109),Z6430,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2692 49)⟩,⟨⟨(R Z351 u87 87),(R (R Z4382 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1313 30),Z5473,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u56 Z2066 56),Z6806,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z507 u78 78),(R (R Z4817 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1514 u94 94),(R (R (R Z5578 u23 23) u87 87) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),Z7025,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,Z6174,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z7661,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4080,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1112 30),(R (R Z5225 u23 23) u87 87),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1969,Z6510,Z1969,Z1969⟩,(R u56 Z2795 56)⟩,⟨⟨(R Z379 u16 16),Z4432,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z5511 u23 23) u87 87),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2100 u120 120),(R Z6841 u28 28),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4861,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5651 u124 124),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2299 45),(R Z7234 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5102 u23 23) u78 78) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z6294,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z7744 u28 28) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z273,(R Z4150 u78 78),Z273,Z273⟩,⟨Z1215,Z5258,Z1215,Z1215⟩,⟨Z2020,Z6618,Z2020,Z2020⟩,(R u56 Z2853 56)⟩,⟨⟨(R u80 Z397 80),Z4562,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1391,(R (R Z5531 u23 23) u87 87),Z1391,Z1391⟩,⟨Z2199,Z6896,Z2199,Z2199⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z603 80),(R Z4913 u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1604,(R Z5751 u124 124),Z1604,Z1604⟩,⟨(R u109 Z2323 109),(R Z7424 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3847,Z141,Z141⟩,⟨(R u20 Z1001 20),(R Z5126 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨(R u56 Z2633 56),(R Z7843 u118 118),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z309,Z4325,Z309,Z309⟩,⟨Z1279,(R (R Z5421 u23 23) u87 87),Z1279,Z1279⟩,⟨Z2050,Z6736,Z2050,Z2050⟩,Z2946⟩,⟨⟨Z471,(R Z4753 u78 78),Z471,Z471⟩,⟨(R Z1460 u84 84),(R (R Z5551 u23 23) u87 87),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2226 107),Z6975,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u109 Z664 109),Z4965,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 Z1658 128),Z5838,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2360 109),Z7480,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z811 80),Z5011,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1768,(R Z6062 u28 28),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R Z7619 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R u30 Z1097 30),(R Z5178 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1939,(R Z6456 u28 28),Z1939,Z1939⟩,(R u113 Z2719 113)⟩,⟨⟨Z356,(R (R Z4392 u23 23) u87 87),Z356,Z356⟩,⟨(R u30 Z1325 30),(R Z5478 u124 124),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2076,Z6813,Z2076,Z2076⟩,(R u43 Z3018 43)⟩,⟨⟨Z512,(R (R (R Z4823 u23 23) u87 87) u124 124),Z512,Z512⟩,⟨Z1518,Z5590,Z1518,Z1518⟩,⟨(R u43 Z2248 43),(R Z7032 u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1793 43),Z6186,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2521 113),Z7673,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z4100,Z249,Z249⟩,⟨Z1122,(R (R Z5229 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1982,(R Z6538 u28 28),Z1982,Z1982⟩,(R Z2834 u120 120)⟩,⟨⟨Z383,Z4476,Z383,Z383⟩,⟨(R Z1359 u94 94),(R (R Z5515 u23 23) u87 87),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6845 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u107 Z558 107),Z4870,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1575,Z5664,Z1575,Z1575⟩,⟨(R u45 Z2310 45),(R Z7255 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3810,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z982,(R (R (R Z5106 u23 23) u78 78) u87 87),Z982,Z982⟩,⟨Z1861,Z6306,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z7756 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,(R Z4166 u78 78),Z285,Z285⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5270,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2028,(R Z6674 u118 118),Z2028,Z2028⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨Z1400,(R (R Z5535 u23 23) u87 87),Z1400,Z1400⟩,⟨Z2204,Z6912,Z2204,Z2204⟩,Z3211⟩,⟨⟨(R u80 Z609 80),(R Z4920 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1614,Z5763,Z1614,Z1614⟩,⟨(R u109 Z2327 109),(R Z7430 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3512⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3859,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u20 Z1011 20) u28 28),(R Z5138 u78 78),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1885,Z6374,Z1885,Z1885⟩,(R u56 (R u20 Z2647 20) 56)⟩,⟨⟨(R Z323 u23 23),(R Z4357 u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1286,(R (R Z5426 u23 23) u87 87),Z1286,Z1286⟩,⟨Z2054,Z6779,Z2054,Z2054⟩,(R Z2968 u62 62)⟩,⟨⟨Z478,(R Z4760 u78 78),Z478,Z478⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5559 u23 23) u87 87),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2230 107),Z6979,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3318⟩,⟨⟨Z724,(R (R Z4969 u23 23) u87 87),Z724,Z724⟩,⟨(R u80 Z1668 80),Z5972,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7523 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z821 80),Z5023,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1772,Z6090,Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z7637,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3989,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1102,Z5209,Z1102,Z1102⟩,⟨Z1956,Z6474,Z1956,Z1956⟩,(R Z2731 u118 118)⟩,⟨⟨Z363,(R (R Z4403 u23 23) u87 87),Z363,Z363⟩,⟨Z1336,Z5489,Z1336,Z1336⟩,⟨Z2082,Z6823,Z2082,Z2082⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z522 43),(R Z4846 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1524 30),Z5602,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u43 Z2252 43),Z7158,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z883,(R Z5089 u78 78),Z883,Z883⟩,⟨(R u107 Z1819 107),Z6202,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z7678 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z262,(R (R (R Z4134 u23 23) u78 78) u87 87),Z262,Z262⟩,⟨(R Z1142 u94 94),Z5235,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1991,(R Z6550 u28 28),Z1991,Z1991⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u80 Z388 80),(R Z4504 u124 124),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1382 u28 28),(R (R Z5521 u23 23) u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R Z6865 u118 118),Z2155,Z2155⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4902 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1582,Z5679,Z1582,Z1582⟩,⟨(R u109 Z2314 109),Z7399,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3822,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1866,Z6320,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7803,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4188 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5282 u124 124),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2035,(R Z6694 u118 118),Z2035,Z2035⟩,(R u49 Z2898 49)⟩,⟨⟨Z429,Z4645,Z429,Z429⟩,⟨Z1409,(R (R Z5541 u23 23) u87 87),Z1409,Z1409⟩,⟨(R u43 Z2213 43),Z6940,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u45 Z622 45),(R Z4934 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1621,Z5769,Z1621,Z1621⟩,⟨(R u45 Z2331 45),(R Z7448 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3522⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,⟨(R Z1064 u23 23),(R Z5150 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1889,Z6394,Z1889,Z1889⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z333,(R (R Z4371 u23 23) u87 87),Z333,Z333⟩,⟨Z1293,Z5433,Z1293,Z1293⟩,⟨Z2058,Z6788,Z2058,Z2058⟩,Z2982⟩,⟨⟨Z488,Z4801,Z488,Z488⟩,⟨(R u30 Z1470 30),(R (R Z5565 u23 23) u87 87),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2235 107),(R Z6996 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3323⟩,⟨⟨(R Z748 u16 16),(R (R Z4973 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5984,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7552,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z755 80),Z4990,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6000,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z7571,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z182,Z3870,Z182,Z182⟩,⟨(R Z1089 u87 87),(R Z5159 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1913,Z6418,Z1913,Z1913⟩,(R u49 Z2682 49)⟩,⟨⟨Z348,(R (R Z4378 u23 23) u87 87),Z348,Z348⟩,⟨Z1306,Z5453,Z1306,Z1306⟩,⟨(R u56 Z2063 56),Z6800,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R Z2996 u124 124)⟩,⟨⟨Z501,(R (R Z4814 u23 23) u87 87),Z501,Z501⟩,⟨Z1509,(R (R Z5572 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u107 Z2240 107),Z7022,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 (R Z826 u78 78) 80),(R Z5055 u124 124),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1779,(R Z6130 u28 28),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7647 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,(R (R Z5222 u23 23) u87 87),Z1107,Z1107⟩,⟨Z1966,(R Z6494 u28 28),Z1966,Z1966⟩,(R u56 Z2789 56)⟩,⟨⟨Z376,(R (R Z4417 u23 23) u87 87),Z376,Z376⟩,⟨Z1347,(R Z5507 u124 124),Z1347,Z1347⟩,⟨Z2093,Z6833,Z2093,Z2093⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4858,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1533 30),(R Z5622 u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u107 Z2275 107),Z7215,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),(R Z5096 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,(R Z6218 u118 118),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7692 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,(R Z4144 u78 78),Z270,Z270⟩,⟨Z1201,Z5250,Z1201,Z1201⟩,⟨Z2015,Z6604,Z2015,Z2015⟩,(R u56 Z2847 56)⟩,⟨⟨(R u80 Z394 80),Z4552,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1388,(R (R Z5526 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2178,Z6875,Z2178,Z2178⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z596 80),(R Z4909 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1599,(R Z5714 u124 124),Z1599,Z1599⟩,⟨(R u109 Z2320 109),Z7411,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z995 20),(R Z5117 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1876,(R Z6336 u118 118),Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z7834,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,(R Z4242 u124 124),Z302,Z302⟩,⟨Z1254,(R (R Z5418 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2047,Z6725,Z2047,Z2047⟩,(R u113 Z2934 113)⟩,⟨⟨Z455,Z4708,Z455,Z455⟩,⟨Z1442,(R (R Z5546 u23 23) u87 87),Z1442,Z1442⟩,⟨(R u43 Z2223 43),(R Z6967 u118 118),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u109 Z659 109),Z4960,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5790,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2356 109),Z7474,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z808 80),Z5001,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1754,Z6012,Z1754,Z1754⟩,⟨(R u128 Z2475 128),Z7575,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3882,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1094 u87 87),(R Z5171 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),(R Z6434 u118 118),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z352 u87 87),(R (R Z4383 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1314 30),Z5474,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2067,(R Z6808 u28 28),Z2067,Z2067⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z508 u78 78),(R (R Z4818 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1515 u94 94),(R (R Z5580 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2245 43),(R Z7027 u118 118),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z6178,Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z7664,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4084,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1113 30),(R (R Z5226 u23 23) u87 87),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1970,Z6514,Z1970,Z1970⟩,(R Z2813 u23 23)⟩,⟨⟨Z380,Z4436,Z380,Z380⟩,⟨(R Z1355 u94 94),(R (R Z5512 u23 23) u87 87),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2101 u120 120),(R Z6842 u28 28),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4863,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u30 Z1544 30) u62 62),Z5653,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2300 45),(R Z7238 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R (R (R Z5103 u23 23) u78 78) u87 87),Z934,Z934⟩,⟨Z1853,Z6298,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7745 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,(R Z4152 u78 78),Z276,Z276⟩,⟨(R u56 Z1216 56),Z5263,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2021,Z6624,Z2021,Z2021⟩,(R u56 Z2856 56)⟩,⟨⟨Z398,Z4568,Z398,Z398⟩,⟨Z1394,(R (R Z5532 u23 23) u87 87),Z1394,Z1394⟩,⟨Z2201,Z6905,Z2201,Z2201⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨Z605,(R Z4914 u78 78),Z605,Z605⟩,⟨Z1608,Z5753,Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z7427,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3848,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u20 Z1002 20),(R Z5127 u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1882,(R Z6362 u28 28),Z1882,Z1882⟩,(R u20 Z2637 20)⟩,⟨⟨Z318,Z4333,Z318,Z318⟩,⟨Z1281,(R (R Z5423 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2051,(R Z6738 u28 28),Z2051,Z2051⟩,Z2949⟩,⟨⟨Z472,(R (R (R Z4754 u23 23) u78 78) u87 87),Z472,Z472⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5554 u23 23) u87 87),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2227 107),Z6976,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z665 u78 78),(R (R Z4966 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u80 Z1659 80),Z5958,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7502 u28 28),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z812 80),Z5014,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1769,(R Z6064 u28 28),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R Z7623 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,(R (R Z5184 u78 78) u124 124),Z1098,Z1098⟩,⟨Z1943,Z6462,Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨Z357,(R (R Z4396 u23 23) u87 87),Z357,Z357⟩,⟨(R u30 Z1326 30),Z5480,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2077,(R Z6814 u118 118),Z2077,Z2077⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z516 43),(R (R Z4825 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1520 30),Z5597,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2249 43),(R Z7108 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5070 u78 78) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1807,Z6190,Z1807,Z1807⟩,⟨Z2522,(R Z7674 u118 118),Z2522,Z2522⟩⟩,⟨⟨Z256,(R Z4112 u124 124),Z256,Z256⟩,⟨Z1124,(R (R Z5230 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1984,(R Z6540 u28 28),Z1984,Z1984⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u80 Z384 80),Z4480,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1360,(R (R Z5516 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6846 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z565,Z4876,Z565,Z565⟩,⟨Z1576,Z5665,Z1576,Z1576⟩,⟨(R u45 Z2311 45),Z7278,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1862,(R Z6310 u28 28),Z1862,Z1862⟩,⟨(R u49 Z2591 49),(R (R Z7759 u28 28) u118 118),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,(R Z4168 u78 78),Z289,Z289⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5271,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2029,Z6677,Z2029,Z2029⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4620,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,(R (R Z5536 u23 23) u87 87),Z1401,Z1401⟩,⟨Z2205,(R Z6913 u118 118),Z2205,Z2205⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z610 80),Z4922,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1617,(R Z5765 u124 124),Z1617,Z1617⟩,⟨(R u109 Z2328 109),(R Z7434 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3515⟩⟩,⟨⟨⟨Z159,Z3860,Z159,Z159⟩,⟨(R (R u20 Z1015 20) u28 28),(R (R Z5145 u78 78) u124 124),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1886,Z6382,Z1886,Z1886⟩,(R u20 Z2648 20)⟩,⟨⟨Z328,Z4365,Z328,Z328⟩,⟨Z1287,(R (R (R Z5428 u23 23) u87 87) u124 124),Z1287,Z1287⟩,⟨(R u56 Z2055 56),Z6781,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R Z2971 u62 62)⟩,⟨⟨Z480,(R (R Z4770 u23 23) u87 87),Z480,Z480⟩,⟨Z1466,(R (R Z5560 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z6980,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3319⟩,⟨⟨Z741,(R (R Z4970 u23 23) u87 87),Z741,Z741⟩,⟨(R u128 Z1669 128),Z5974,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7525 u28 28),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z822 80),Z5028,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1774,Z6102,Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z7639 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3996 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1103 30),Z5210,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1959,Z6476,Z1959,Z1959⟩,(R u56 Z2746 56)⟩,⟨⟨Z365,(R (R Z4404 u23 23) u87 87),Z365,Z365⟩,⟨Z1337,(R Z5491 u124 124),Z1337,Z1337⟩,⟨Z2084,Z6824,Z2084,Z2084⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z525 43),Z4849,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1525 30),Z5603,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2269 107),Z7164,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z894 20),(R Z5090 u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u107 Z1827 107),Z6204,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z7679,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,(R (R (R Z4135 u23 23) u78 78) u87 87),Z265,Z265⟩,⟨(R (R Z1143 u94 94) u118 118),Z5236,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R Z1993 u118 118),(R Z6552 u28 28),(R Z1993 u118 118),(R Z1993 u118 118)⟩,(R u56 Z2841 56)⟩,⟨⟨Z389,Z4512,Z389,Z389⟩,⟨(R Z1383 u28 28),(R (R Z5522 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2169,Z6869,Z2169,Z2169⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4904 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1584,Z5708,Z1584,Z1584⟩,⟨(R u109 Z2315 109),(R Z7401 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u87 87),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1867,Z6322,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z7804 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4193,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5284,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2041,Z6702,Z2041,Z2041⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z437 65),Z4648,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,(R (R Z5542 u23 23) u87 87),Z1410,Z1410⟩,⟨(R u43 Z2214 43),(R Z6942 u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3237⟩,⟨⟨(R u45 Z627 45),Z4936,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1622 u87 87),Z5773,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2333 45),(R (R Z7449 u28 28) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3524⟩⟩,⟨⟨⟨Z174,Z3864,Z174,Z174⟩,⟨(R Z1065 u23 23),(R Z5151 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1890,Z6396,Z1890,Z1890⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨Z335,(R (R Z4372 u23 23) u87 87),Z335,Z335⟩,⟨Z1301,Z5438,Z1301,Z1301⟩,⟨(R u56 Z2059 56),(R Z6789 u118 118),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u126 Z2989 126)⟩,⟨⟨Z489,Z4802,Z489,Z489⟩,⟨(R u30 Z1471 30),(R (R Z5566 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2236 107),(R (R Z6997 u28 28) u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3325⟩,⟨⟨(R Z749 u16 16),(R (R Z4974 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5986,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7558,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z756 80),Z4991,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1731,Z6006,Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),Z7572,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨(R Z1090 u87 87),(R Z5164 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),Z6422,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z349 u87 87),(R (R Z4380 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1307,(R Z5461 u124 124),Z1307,Z1307⟩,⟨Z2064,Z6801,Z2064,Z2064⟩,Z2999⟩,⟨⟨Z505,(R (R Z4815 u23 23) u87 87),Z505,Z505⟩,⟨Z1510,(R (R (R Z5574 u23 23) u87 87) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2241 107),(R Z7023 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 (R Z827 u78 78) 80),(R Z5058 u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1780,(R Z6132 u28 28),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R (R Z7648 u28 28) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1109 30),(R (R Z5223 u23 23) u87 87),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1967,Z6502,Z1967,Z1967⟩,(R u56 Z2792 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z4419 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1348,(R (R Z5509 u23 23) u87 87),Z1348,Z1348⟩,⟨(R Z2098 u120 120),Z6834,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u107 Z547 107),Z4859,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1536 30),Z5624,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u107 Z2277 107),(R Z7223 u118 118),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R Z5097 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1840,Z6222,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z7695 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z271,(R Z4146 u78 78),Z271,Z271⟩,⟨(R u20 Z1212 20),(R Z5255 u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2017,Z6610,Z2017,Z2017⟩,(R u56 Z2850 56)⟩,⟨⟨Z395,Z4556,Z395,Z395⟩,⟨Z1389,(R (R Z5527 u23 23) u87 87),Z1389,Z1389⟩,⟨Z2195,Z6889,Z2195,Z2195⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 Z597 80),(R Z4910 u78 78),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1601,(R Z5729 u124 124),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z7413 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z996 20),(R Z5119 u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1877,Z6338,Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z7835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,(R Z4244 u124 124),Z305,Z305⟩,⟨Z1275,(R (R Z5419 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2048,Z6726,Z2048,Z2048⟩,(R u113 Z2937 113)⟩,⟨⟨Z459,(R (R Z4737 u23 23) u87 87),Z459,Z459⟩,⟨Z1445,(R (R (R Z5548 u23 23) u87 87) u124 124),Z1445,Z1445⟩,⟨(R u43 Z2224 43),Z6971,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3250⟩,⟨⟨(R u109 Z660 109),Z4961,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1656,(R Z5808 u124 124),Z1656,Z1656⟩,⟨(R u109 Z2357 109),(R Z7475 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z809 80),Z5007,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1755,Z6050,Z1755,Z1755⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7576,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z192 u84 84),Z3883,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,(R Z5173 u78 78),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z6442,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z353,(R (R Z4384 u23 23) u87 87),Z353,Z353⟩,⟨Z1317,Z5475,Z1317,Z1317⟩,⟨(R u56 Z2068 56),Z6811,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z510 u78 78),(R (R Z4820 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1516 u94 94),(R (R (R Z5585 u23 23) u87 87) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),Z7028,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z6180,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z7668,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z4088,Z244,Z244⟩,⟨Z1114,(R (R Z5227 u23 23) u87 87),Z1114,Z1114⟩,⟨Z1973,(R Z6518 u118 118),Z1973,Z1973⟩,Z2827⟩,⟨⟨(R u80 Z381 80),Z4440,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1356 u94 94),(R (R Z5513 u23 23) u87 87),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6843 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R u107 Z556 107),Z4868,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R Z5660 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z7246,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R (R (R Z5104 u23 23) u78 78) u87 87),Z936,Z936⟩,⟨Z1856,Z6302,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7754 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,(R Z4156 u78 78),Z277,Z277⟩,⟨(R u56 Z1217 56),(R Z5265 u124 124),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2022,Z6654,Z2022,Z2022⟩,(R u56 Z2859 56)⟩,⟨⟨(R u80 Z399 80),Z4572,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1395,(R (R Z5533 u23 23) u87 87),Z1395,Z1395⟩,⟨Z2202,(R Z6907 u28 28),Z2202,Z2202⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨Z607,(R Z4916 u78 78),Z607,Z607⟩,⟨Z1610,Z5760,Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z7428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,⟨(R u20 Z1005 20),(R Z5131 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1883,(R Z6364 u28 28),Z1883,Z1883⟩,(R u56 Z2645 56)⟩,⟨⟨(R Z321 u23 23),Z4337,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1283,(R (R Z5424 u23 23) u87 87),Z1283,Z1283⟩,⟨(R u56 Z2052 56),(R Z6754 u28 28),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2960⟩,⟨⟨Z475,(R Z4755 u78 78),Z475,Z475⟩,⟨(R Z1462 u124 124),(R (R (R Z5556 u23 23) u87 87) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2228 107),Z6977,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u30 Z688 30),(R (R Z4967 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u128 Z1660 128),Z5962,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7506,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z813 80),(R Z5018 u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1770,Z6082,Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7628 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3976,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,(R (R Z5191 u78 78) u124 124),Z1099,Z1099⟩,⟨Z1950,Z6464,Z1950,Z1950⟩,(R u113 Z2725 113)⟩,⟨⟨Z359,(R (R Z4400 u23 23) u87 87),Z359,Z359⟩,⟨Z1327,Z5481,Z1327,Z1327⟩,⟨Z2079,Z6818,Z2079,Z2079⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z519 43),Z4839,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1521 30),Z5598,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u43 Z2250 43),Z7112,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6194 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),Z7675,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z4120,Z258,Z258⟩,⟨Z1127,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1127,Z1127⟩,⟨Z1987,(R Z6542 u28 28),Z1987,Z1987⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z385,Z4484,Z385,Z385⟩,⟨Z1371,(R (R (R Z5518 u23 23) u87 87) u124 124),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6857,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4884,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1578,(R Z5669 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z7280,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5108 u23 23) u78 78) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1863,(R Z6312 u28 28),Z1863,Z1863⟩,⟨(R u113 Z2602 113),(R Z7760 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,(R (R Z4178 u78 78) u124 124),Z292,Z292⟩,⟨(R u56 Z1221 56),Z5276,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2032,Z6678,Z2032,Z2032⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4628,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R (R Z5537 u23 23) u87 87),Z1407,Z1407⟩,⟨Z2206,Z6933,Z2206,Z2206⟩,(R Z3234 u64 64)⟩,⟨⟨Z615,(R (R Z4923 u23 23) u87 87),Z615,Z615⟩,⟨(R Z1619 u87 87),Z5767,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2329,Z7442,Z2329,Z2329⟩,Z3517⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3861,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1042,(R Z5147 u78 78),Z1042,Z1042⟩,⟨Z1887,(R Z6386 u118 118),Z1887,Z1887⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z330,(R (R Z4369 u23 23) u87 87),Z330,Z330⟩,⟨Z1290,(R (R Z5430 u23 23) u87 87),Z1290,Z1290⟩,⟨Z2056,(R Z6783 u28 28),Z2056,Z2056⟩,(R u126 Z2978 126)⟩,⟨⟨Z483,(R (R Z4799 u23 23) u87 87),Z483,Z483⟩,⟨(R u30 Z1467 30),(R (R Z5561 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2233 107),Z6987,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R (R Z4971 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u80 Z1670 80) 128),Z5978,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7526 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z823 80),(R Z5033 u124 124),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1775,Z6110,Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z7640,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4004,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1104 30),Z5211,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1962,(R Z6478 u118 118),Z1962,Z1962⟩,(R u56 Z2750 56)⟩,⟨⟨Z366,(R (R (R Z4409 u23 23) u87 87) u124 124),Z366,Z366⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2086,(R Z6825 u118 118),Z2086,Z2086⟩,(R Z3047 u124 124)⟩,⟨⟨(R u43 Z530 43),Z4851,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1527 30),(R Z5605 u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u107 Z2270 107),Z7191,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5093 u78 78),Z908,Z908⟩,⟨(R u107 Z1828 107),Z6206,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z7680,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,(R (R (R Z4136 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨(R (R Z1145 u94 94) u118 118),Z5242,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R Z1994 u118 118),(R (R Z6554 u28 28) u118 118),(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u56 Z2843 56)⟩,⟨⟨(R u80 Z390 80),Z4514,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1384 u28 28),(R (R Z5523 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2175,(R Z6870 u118 118),Z2175,Z2175⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4906 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1585,Z5709,Z1585,Z1585⟩,⟨(R u109 Z2316 109),Z7405,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1870,Z6330,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z7805,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4195,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5289 u124 124),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2043,Z6713,Z2043,Z2043⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R Z4684 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1411,(R (R Z5543 u23 23) u87 87),Z1411,Z1411⟩,⟨(R u43 Z2216 43),Z6954,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u45 Z628 45),(R (R Z4952 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1623 u87 87),Z5774,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2334 45),(R Z7450 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3525⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,⟨Z1067,(R Z5152 u78 78),Z1067,Z1067⟩,⟨(R u45 Z1892 45),Z6402,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124)⟩,⟨⟨Z341,(R (R Z4373 u23 23) u87 87),Z341,Z341⟩,⟨Z1302,(R Z5440 u124 124),Z1302,Z1302⟩,⟨Z2060,Z6790,Z2060,Z2060⟩,(R u126 Z2990 126)⟩,⟨⟨Z495,(R Z4810 u124 124),Z495,Z495⟩,⟨Z1503,(R (R Z5567 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z7016,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3326⟩,⟨⟨(R u80 Z751 80),(R (R (R Z4976 u23 23) u87 87) u124 124),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5990 u28 28),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7567,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z758 80),Z4992,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1742,Z6008,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z7573,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3880,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1091 u87 87),(R Z5165 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z6426,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z350 u87 87),(R (R Z4381 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1312 30),Z5463,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u56 Z2065 56),Z6803,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u43 Z3002 43)⟩,⟨⟨(R Z506 u78 78),(R (R Z4816 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5576 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),Z7024,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1781,Z6158,Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R Z7649 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4068 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1110 30),(R (R Z5224 u23 23) u87 87),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1968,Z6504,Z1968,Z1968⟩,(R u56 Z2793 56)⟩,⟨⟨(R Z378 u16 16),(R (R Z4420 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,(R (R Z5510 u23 23) u87 87),Z1353,Z1353⟩,⟨(R Z2099 u120 120),(R Z6840 u28 28),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z548 107),Z4860,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1540 30),Z5646,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2298 45),(R Z7228 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R (R Z5099 u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1849,Z6226,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7743 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z272,(R Z4148 u78 78),Z272,Z272⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5257,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2018,Z6612,Z2018,Z2018⟩,(R u56 Z2852 56)⟩,⟨⟨(R u80 Z396 80),Z4560,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1390,(R (R (R Z5529 u23 23) u87 87) u124 124),Z1390,Z1390⟩,⟨Z2197,Z6895,Z2197,Z2197⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z602 80),(R Z4912 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1602,(R Z5744 u124 124),Z1602,Z1602⟩,⟨(R u109 Z2322 109),(R Z7419 u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨(R u20 Z999 20),(R (R Z5124 u78 78) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1878,Z6350,Z1878,Z1878⟩,⟨Z2628,(R Z7837 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z307,Z4317,Z307,Z307⟩,⟨Z1276,(R (R Z5420 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2049,(R Z6727 u118 118),Z2049,Z2049⟩,Z2942⟩,⟨⟨Z466,Z4745,Z466,Z466⟩,⟨Z1451,(R (R Z5550 u23 23) u87 87),Z1451,Z1451⟩,⟨(R u43 Z2225 43),(R Z6972 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨(R u109 Z663 109),(R Z4963 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u80 Z1657 80),(R Z5836 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7479 u118 118),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z810 80),(R Z5009 u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1756,Z6054,Z1756,Z1756⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z7593 u28 28) u118 118),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z193 u84 84),Z3884,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1096,(R Z5177 u78 78),Z1096,Z1096⟩,⟨(R u109 Z1936 109),(R Z6454 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z354,(R (R Z4388 u23 23) u87 87),Z354,Z354⟩,⟨(R u30 Z1324 30),Z5476,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2069 56),Z6812,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z511 u78 78),(R (R Z4821 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1517 u94 94),Z5587,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),Z7029,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5066 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),Z6182,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),(R Z7669 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z4092,Z247,Z247⟩,⟨(R u30 Z1115 30),(R (R Z5228 u23 23) u87 87),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1976,Z6522,Z1976,Z1976⟩,Z2830⟩,⟨⟨Z382,Z4468,Z382,Z382⟩,⟨(R Z1358 u94 94),(R (R Z5514 u23 23) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6844 u28 28) u118 118),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z557 107),Z4869,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1573,Z5662,Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R Z7252 u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3451⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R Z962 u23 23),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R (R Z7755 u28 28) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,(R Z4160 u78 78),Z283,Z283⟩,⟨(R u20 Z1218 20),Z5269,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2026,Z6662,Z2026,Z2026⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z402,Z4588,Z402,Z402⟩,⟨Z1397,(R (R Z5534 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2203,Z6911,Z2203,Z2203⟩,(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩,⟨⟨(R u80 Z608 80),(R (R Z4918 u78 78) u124 124),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1611,Z5761,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z7429,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3858,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1008 20),(R Z5137 u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1884,Z6372,Z1884,Z1884⟩,(R u56 (R u20 Z2646 20) 56)⟩,⟨⟨Z322,Z4341,Z322,Z322⟩,⟨Z1284,(R (R Z5425 u23 23) u87 87),Z1284,Z1284⟩,⟨Z2053,Z6758,Z2053,Z2053⟩,Z2962⟩,⟨⟨Z477,(R Z4757 u78 78),Z477,Z477⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5558 u23 23) u87 87),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2229 107),(R Z6978 u118 118),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4968 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5970,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7507,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z820 80),Z5020,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1771,(R Z6086 u118 118),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R Z7633 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u30 Z1100 30),(R (R Z5208 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1955,Z6470,Z1955,Z1955⟩,(R u113 Z2726 113)⟩,⟨⟨Z360,(R (R Z4401 u23 23) u87 87),Z360,Z360⟩,⟨Z1335,Z5483,Z1335,Z1335⟩,⟨Z2080,(R Z6819 u28 28),Z2080,Z2080⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z521 43),Z4840,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1522 30),Z5600,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2251 43),(R Z7131 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6196 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z7676,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z261,(R Z4122 u78 78),Z261,Z261⟩,⟨Z1133,(R (R Z5234 u23 23) u87 87),Z1133,Z1133⟩,⟨(R Z1990 u118 118),(R Z6546 u28 28),(R Z1990 u118 118),(R Z1990 u118 118)⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u80 Z387 80),Z4492,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1381 u28 28),(R (R Z5520 u23 23) u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6863,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3127 u62 62)⟩,⟨⟨(R Z587 u16 16),(R Z4886 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1579,Z5671,Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z7284,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5109 u23 23) u78 78) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1864,Z6318,Z1864,Z1864⟩,⟨(R u113 Z2603 113),(R (R Z7763 u28 28) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4180 u78 78) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1241,Z5280,Z1241,Z1241⟩,⟨Z2034,(R Z6690 u118 118),Z2034,Z2034⟩,Z2893⟩,⟨⟨(R u1 Z423 1),(R Z4640 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1408,(R (R (R Z5539 u23 23) u87 87) u124 124),Z1408,Z1408⟩,⟨(R u43 Z2212 43),Z6934,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3235 u64 64)⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R Z1620 u87 87),Z5768,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 Z2330 45),(R Z7445 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3862,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1063 u23 23),(R Z5149 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1888,Z6390,Z1888,Z1888⟩,(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨⟨Z331,(R (R Z4370 u23 23) u87 87),Z331,Z331⟩,⟨Z1292,Z5432,Z1292,Z1292⟩,⟨(R u56 Z2057 56),Z6787,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u126 Z2979 126)⟩,⟨⟨Z484,Z4800,Z484,Z484⟩,⟨(R u30 Z1468 30),(R (R (R Z5563 u23 23) u87 87) u124 124),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2234 107),(R Z6995 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3322⟩,⟨⟨(R Z747 u16 16),(R (R Z4972 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u80 Z1671 80) 128),Z5982,(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7528 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 (R Z824 u78 78) 80),Z5035,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1776,Z6114,Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R Z7644 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,Z5217,Z1105,Z1105⟩,⟨Z1964,(R Z6480 u118 118),Z1964,Z1964⟩,(R Z2759 u62 62)⟩,⟨⟨Z369,(R (R (R Z4411 u23 23) u87 87) u124 124),Z369,Z369⟩,⟨Z1342,(R Z5500 u124 124),Z1342,Z1342⟩,⟨Z2088,Z6826,Z2088,Z2088⟩,Z3054⟩,⟨⟨(R u43 Z531 43),Z4852,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1530 30),Z5607,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u107 Z2272 107),(R Z7192 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z5094 u78 78),Z926,Z926⟩,⟨(R u107 Z1830 107),Z6210,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z7682 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z268,(R Z4140 u78 78),Z268,Z268⟩,⟨(R (R Z1146 u94 94) u118 118),Z5246,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R Z1995 u118 118),(R Z6558 u28 28),(R Z1995 u118 118),(R Z1995 u118 118)⟩,(R u56 Z2844 56)⟩,⟨⟨Z391,Z4532,Z391,Z391⟩,⟨(R Z1385 u28 28),(R (R Z5524 u23 23) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z6871,Z2176,Z2176⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u80 Z592 80),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1588,Z5710,Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z7406,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z992 20),(R Z5115 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1874,Z6332,Z1874,Z1874⟩,⟨(R u113 Z2613 113),Z7818,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4198 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z5306,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2044,Z6719,Z2044,Z2044⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R Z5544 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u43 Z2218 43),Z6959,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u45 Z634 45),Z4954,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1625,(R Z5787 u124 124),Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R Z7451 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3553⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,⟨Z1076,(R Z5156 u78 78),Z1076,Z1076⟩,⟨(R u45 Z1898 45),Z6406,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R (R Z2680 u84 84) u120 120) u124 124)⟩,⟨⟨Z344,(R (R Z4375 u23 23) u87 87),Z344,Z344⟩,⟨Z1304,Z5442,Z1304,Z1304⟩,⟨(R u56 Z2061 56),Z6794,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 Z2991 126)⟩,⟨⟨Z499,Z4812,Z499,Z499⟩,⟨Z1506,(R (R (R Z5569 u23 23) u87 87) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z7017,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3327⟩,⟨⟨(R u80 Z752 80),(R (R Z4978 u23 23) u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5992 u28 28),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,(R Z7568 u28 28),Z2435,Z2435⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26824 ok26824)
