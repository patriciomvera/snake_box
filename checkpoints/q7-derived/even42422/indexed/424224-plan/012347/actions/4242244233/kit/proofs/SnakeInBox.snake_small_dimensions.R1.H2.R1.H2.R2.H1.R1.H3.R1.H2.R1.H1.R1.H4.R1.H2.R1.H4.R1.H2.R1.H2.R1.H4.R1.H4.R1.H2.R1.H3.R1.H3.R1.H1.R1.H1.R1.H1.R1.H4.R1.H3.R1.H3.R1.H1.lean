import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34446 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 208167) (lf 17623910766652) (lf 3589)) (node (lf 5442533085787212814) (lf 8878852511131678) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 29717011085) (lf 8740318608402496) (lf 29717011085) (lf 29717011085)) (node (lf 6561611630829422668) (lf 11702189970452) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 10615528971) (lf 221527) (lf 10615528971) (lf 10615528971)) (node (lf 32932981427) (lf 7049266491058216) (lf 32932981427) (lf 32932981427)) (node (lf 6128983214411523092) (lf 29985120264) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34557255401) (lf 16789594468388) (lf 34557255401) (lf 34557255401))) (node (node (lf 79387) (lf 14594742986782) (lf 79387) (lf 79387)) (node (lf 66157236) (lf 8457466824130606) (lf 66157236) (lf 66157236)) (node (lf 128715) (lf 12941289080840) (lf 128715) (lf 128715)) (node (lf 127609) (lf 13079533875242) (lf 127609) (lf 127609))) (node (node (lf 7661178377) (lf 17344202864712) (lf 7661178377) (lf 7661178377)) (node (lf 7473132551373956) (lf 8882978632556596) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29150759) (lf 6626363069977612) (lf 29150759) (lf 29150759)) (node (lf 34560929519) (lf 34423760944) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 9703941) (lf 219447) (lf 17624997095532) (lf 9703941)) (node (lf 12869161) (lf 13215371132958) (lf 12869161) (lf 12869161)) (node (lf 10622897679) (lf 8458844703336520) (lf 10622897679) (lf 10622897679)) (node (lf 15195756079) (lf 16237689073684) (lf 15195756079) (lf 15195756079))) (node (node (lf 23529856651) (lf 202089) (lf 23529856651) (lf 23529856651)) (node (lf 14968343) (lf 7050091124785192) (lf 14968343) (lf 14968343)) (node (lf 60999) (lf 29973569572) (lf 60999) (lf 60999)) (node (lf 64874163) (lf 17623904475172) (lf 64874163) (lf 64874163))) (node (node (lf 8138255) (lf 14182430317614) (lf 8138255) (lf 8138255)) (node (lf 8471207455) (lf 8881053681887278) (lf 8471207455) (lf 8471207455)) (node (lf 66435797) (lf 34404324360) (lf 66435797) (lf 66435797)) (node (lf 17625670340824) (lf 17618537318442) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 31182900388) (lf 16521179750484) (lf 31182900388) (lf 31182900388)) (node (lf 102985) (lf 16519547359290) (lf 102985) (lf 102985)) (node (lf 6489413298765219880) (lf 34396463116) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 34560926401) (lf 17617734106162) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 10231303) (lf 200005) (lf 10231303) (lf 10231303)) (node (lf 47277714) (lf 8880501778585630) (lf 47277714) (lf 47277714)) (node (lf 10892384841) (lf 17069842153548) (lf 10892384841) (lf 10892384841)) (node (lf 34288819919) (lf 7329778860313636) (lf 34288819919) (lf 34288819919))) (node (node (lf 40709779) (lf 211321) (lf 40709779) (lf 40709779)) (node (lf 16257413685) (lf 8951421621282856) (lf 16257413685) (lf 16257413685)) (node (lf 126615) (lf 25257867312) (lf 126615) (lf 126615)) (node (lf 6705727163172169780) (lf 14315952304166) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 84517) (lf 26894700602) (lf 84517) (lf 84517)) (node (lf 98881) (lf 17066620908596) (lf 98881) (lf 98881)) (node (lf 124645) (lf 16243057784840) (lf 124645) (lf 124645)) (node (lf 13378667733366844) (lf 16379155080240) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 16015915) (lf 17488084270200) (lf 16015915) (lf 16015915)) (node (lf 15970888682692) (lf 32241664058) (lf 15970888682692) (lf 15970888682692)) (node (lf 33483510473) (lf 6909212438330380) (lf 33483510473) (lf 33483510473)) (node (lf 220075) (lf 16243326221368) (lf 220075) (lf 220075)))) (node (node (node (lf 37558923) (lf 213327) (lf 37558923) (lf 37558923)) (node (lf 8202250789) (lf 17475986571294) (lf 8202250789) (lf 8202250789)) (node (lf 63283919) (lf 8953351672225876) (lf 63283919) (lf 63283919)) (node (lf 15195757161) (lf 13491046998052) (lf 15195757161) (lf 15195757161))) (node (node (lf 14592727393412) (lf 211867) (lf 14592727393412) (lf 14592727393412)) (node (lf 16793237045) (lf 8949223403317294) (lf 16793237045) (lf 16793237045)) (node (lf 47691) (lf 16243057802812) (lf 47691) (lf 47691)) (node (lf 8883537143515348) (lf 12942094393386) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 23532490375) (lf 14594751899712) (lf 23532490375) (lf 23532490375)) (node (lf 104131) (lf 8880229853466676) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 6624851241478156) (lf 30722629) (lf 30722629)) (node (lf 34021423805) (lf 16380497262640) (lf 34021423805) (lf 34021423805))) (node (node (lf 28604965) (lf 6767377853209630) (lf 28604965) (lf 28604965)) (node (lf 14651005509) (lf 8880231464079424) (lf 14651005509) (lf 14651005509)) (node (lf 62248651) (lf 12938336296974) (lf 62248651) (lf 62248651)) (node (lf 212253) (lf 17617736727612) (lf 212253) (lf 212253))))) (node (node (node (node (lf 75397) (lf 216367) (lf 8319480261300286) (lf 75397)) (node (lf 32123999911) (lf 14039999607838) (lf 32123999911) (lf 32123999911)) (node (lf 31867640461) (lf 17068231540800) (lf 31867640461) (lf 31867640461)) (node (lf 34020383461) (lf 19878928404) (lf 34020383461) (lf 34020383461))) (node (node (lf 9505144613639174) (lf 218459) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 25414683285) (lf 8738116363905064) (lf 25414683285) (lf 25414683285)) (node (lf 32939281045) (lf 28356665356) (lf 32939281045) (lf 32939281045)) (node (lf 32408720081) (lf 8175715625236516) (lf 32408720081) (lf 32408720081))) (node (node (lf 30235) (lf 17343522076702) (lf 30235) (lf 30235)) (node (lf 8740697647) (lf 7472854154121262) (lf 8740697647) (lf 8740697647)) (node (lf 113245) (lf 34402748424) (lf 113245) (lf 113245)) (node (lf 13237654830231608) (lf 34404331562) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 6587435529) (lf 27431583820) (lf 6587435529) (lf 6587435529)) (node (lf 101959) (lf 13769684058170) (lf 101959) (lf 101959)) (node (lf 61197991) (lf 8596687921632268) (lf 61197991) (lf 61197991)) (node (lf 34291441343) (lf 16241715605554) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 18098693) (lf 210235) (lf 18098693) (lf 18098693)) (node (lf 15179472425) (lf 8950045889560606) (lf 15179472425) (lf 15179472425)) (node (lf 6020121941324106766) (lf 17069305282632) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195741743) (lf 8597925945964564) (lf 15195741743) (lf 15195741743))) (node (node (lf 54861453) (lf 203117) (lf 54861453) (lf 54861453)) (node (lf 31227449) (lf 13216713310248) (lf 31227449) (lf 31227449)) (node (lf 111315) (lf 15972892200996) (lf 111315) (lf 111315)) (node (lf 16808995443) (lf 7330054006658086) (lf 16808995443) (lf 16808995443))) (node (node (lf 15277104901262) (lf 17343526271022) (lf 15277104901262) (lf 15277104901262)) (node (lf 33324591) (lf 17340694577198) (lf 33324591) (lf 33324591)) (node (lf 48719) (lf 31165800456) (lf 48719) (lf 48719)) (node (lf 33355323) (lf 8319477576945706) (lf 33355323) (lf 33355323))) (node (node (lf 15490603) (lf 32263430240) (lf 15490603) (lf 15490603)) (node (lf 10890807817) (lf 27405621306) (lf 10890807817) (lf 10890807817)) (node (lf 33483510503) (lf 13075507343372) (lf 33483510503) (lf 33483510503)) (node (lf 34559353537) (lf 8390122273298482) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 52240007) (lf 209223) (lf 52240007) (lf 52240007)) (node (lf 63530642) (lf 8458426749328414) (lf 63530642) (lf 63530642)) (node (lf 15187877449) (lf 8458845508642894) (lf 15187877449) (lf 15187877449)) (node (lf 34288293551) (lf 11704337454116) (lf 34288293551) (lf 34288293551))) (node (node (lf 76309) (lf 217465) (lf 76309) (lf 76309)) (node (lf 8471209515) (lf 17477328748584) (lf 8471209515) (lf 8471209515)) (node (lf 23374409) (lf 31730751536) (lf 23374409) (lf 23374409)) (node (lf 34021435093) (lf 8175715893671974) (lf 34021435093) (lf 34021435093))) (node (node (lf 30783394469) (lf 51167290) (lf 30783394469) (lf 30783394469)) (node (lf 17070649) (lf 7190830224801844) (lf 17070649) (lf 17070649)) (node (lf 118467) (lf 14319978842120) (lf 118467) (lf 118467)) (node (lf 34560407277) (lf 25517649968) (lf 34560407277) (lf 34560407277))) (node (node (lf 11291149) (lf 11566093717534) (lf 11291149) (lf 11291149)) (node (lf 104011) (lf 17074673999930) (lf 104011) (lf 104011)) (node (lf 8742248285587656) (lf 8316999649232908) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 204041) (lf 16248963387448) (lf 204041) (lf 204041)))) (node (node (node (lf 40705675) (lf 209233) (lf 40705675) (lf 40705675)) (node (lf 15718443557) (lf 8883525435584542) (lf 15718443557) (lf 15718443557)) (node (lf 63283913) (lf 17074673999968) (lf 63283913) (lf 63283913)) (node (lf 15195755057) (lf 16789594464292) (lf 15195755057) (lf 15195755057))) (node (node (lf 11783) (lf 219519) (lf 11783) (lf 11783)) (node (lf 17070645) (lf 14179586569262) (lf 17070645) (lf 17070645)) (node (lf 63051) (lf 15972899016766) (lf 63051) (lf 63051)) (node (lf 8883330578753716) (lf 15965762904106) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 30915776679) (lf 16518897262656) (lf 30915776679) (lf 30915776679)) (node (lf 11428727301) (lf 8739904680926260) (lf 11428727301) (lf 11428727301)) (node (lf 64344805) (lf 11288797267980) (lf 64344805) (lf 64344805)) (node (lf 9024618900863164) (lf 16243326221360) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 89647) (lf 8737702704864286) (lf 89647) (lf 89647)) (node (lf 5984022775292528652) (lf 14044568262720) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772907) (lf 17617456232462) (lf 62772907) (lf 62772907)) (node (lf 220445) (lf 8387374836385852) (lf 220445) (lf 220445))))) (node (node (node (node (lf 99975) (lf 207153) (lf 17620154753092) (lf 99975)) (node (lf 25681546895) (lf 16513910207518) (lf 25681546895) (lf 25681546895)) (node (lf 8318658068976780) (lf 8882980243169344) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 8882986311862476) (lf 16375128547348) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 45948555) (lf 213345) (lf 45948555) (lf 45948555)) (node (lf 12943601780884) (lf 13766462829608) (lf 12943601780884) (lf 12943601780884)) (node (lf 8599858840176788) (lf 29967282188) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16593399697616) (lf 8316590553594916) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41760395) (lf 22573778472) (lf 41760395) (lf 41760395)) (node (lf 17071647) (lf 14042152343598) (lf 17071647) (lf 17071647)) (node (lf 49757) (lf 14315952294920) (lf 49757) (lf 49757)) (node (lf 34559356649) (lf 8175716430542890) (lf 34559356649) (lf 34559356649))) (node (node (lf 14103628297) (lf 17482178690124) (lf 14103628297) (lf 14103628297)) (node (lf 27041351) (lf 25795002426) (lf 27041351) (lf 27041351)) (node (lf 60657319) (lf 12938067861516) (lf 60657319) (lf 60657319)) (node (lf 9024756338244798) (lf 6697973865543730) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 51714693) (lf 220475) (lf 51714693) (lf 51714693)) (node (lf 29655601) (lf 8458014432464926) (lf 29655601) (lf 29655601)) (node (lf 32132931215) (lf 8954174695340104) (lf 32132931215) (lf 32132931215)) (node (lf 17074789935) (lf 17623363407892) (lf 17074789935) (lf 17074789935))) (node (node (lf 54598796) (lf 213361) (lf 54598796) (lf 54598796)) (node (lf 10915272581997590) (lf 13766469128232) (lf 10915272581997590) (lf 10915272581997590)) (node (lf 111255) (lf 12942100428842) (lf 111255) (lf 111255)) (node (lf 16808995413) (lf 13078997000230) (lf 16808995413) (lf 16808995413))) (node (node (lf 7824008685366414) (lf 13770115026996) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34276212399) (lf 8954171205679150) (lf 34276212399) (lf 34276212399)) (node (lf 130783) (lf 25248690184) (lf 130783) (lf 130783)) (node (lf 66451187) (lf 17623906048042) (lf 66451187) (lf 66451187))) (node (node (lf 14376787499) (lf 33855422499) (lf 14376787499) (lf 14376787499)) (node (lf 5912387943877872708) (lf 16520352668730) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33481412265) (lf 6697968765270028) (lf 33481412265) (lf 33481412265)) (node (lf 17695061958848) (lf 13081949796408) (lf 17695061958848) (lf 17695061958848)))) (node (node (node (lf 18147312929796) (lf 216393) (lf 18147312929796) (lf 18147312929796)) (node (lf 7664330261) (lf 14589760677918) (lf 7664330261) (lf 7664330261)) (node (lf 15192072781) (lf 17482429022286) (lf 15192072781) (lf 15192072781)) (node (lf 34288279215) (lf 8174478674646052) (lf 34288279215) (lf 34288279215))) (node (node (lf 9716666117399556) (lf 211325) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 5660817894048289818) (lf 8953895522463784) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31765065) (lf 16247773780018) (lf 31765065) (lf 31765065)) (node (lf 34022484693) (lf 8175853332626470) (lf 34022484693) (lf 34022484693))) (node (node (lf 30645766788) (lf 34142485562) (lf 30645766788) (lf 30645766788)) (node (lf 34544647869) (lf 8457467629436980) (lf 34544647869) (lf 34544647869)) (node (lf 16661580728514) (lf 15970863194120) (lf 16661580728514) (lf 16661580728514)) (node (lf 34560404205) (lf 31972683824) (lf 34560404205) (lf 34560404205))) (node (node (lf 28595725) (lf 7470652983365662) (lf 28595725) (lf 28595725)) (node (lf 54368971) (lf 17488066179130) (lf 54368971) (lf 54368971)) (node (lf 8742248285573288) (lf 8601223407130636) (lf 8742248285573288) (lf 8742248285573288)) (node (lf 203023) (lf 16799258171448) (lf 203023) (lf 203023)))) (node (node (node (lf 72205) (lf 217429) (lf 72205) (lf 72205)) (node (lf 15719492117) (lf 6767379195386920) (lf 15719492117) (lf 15719492117)) (node (lf 109267) (lf 17488066179168) (lf 109267) (lf 109267)) (node (lf 15195218481) (lf 8315765919867940) (lf 15195218481) (lf 15195218481))) (node (node (lf 41758355) (lf 13424498599966) (lf 41758355) (lf 41758355)) (node (lf 31285) (lf 17065815602222) (lf 31285) (lf 31285)) (node (lf 113363) (lf 12938067843080) (lf 113363) (lf 113363)) (node (lf 62071) (lf 34404327466) (lf 62071) (lf 62071))) (node (node (lf 86569) (lf 17343530989632) (lf 86569) (lf 86569)) (node (lf 28642218693) (lf 8740316997789748) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 6696319497816076) (lf 62245573) (lf 62245573)) (node (lf 130687) (lf 34411153456) (lf 130687) (lf 130687))) (node (node (lf 6589009423) (lf 6767790170073118) (lf 6589009423) (lf 6589009423)) (node (lf 5984586550283110412) (lf 8950875086690368) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 121453) (lf 6274108103346196) (lf 121453) (lf 121453)) (node (lf 217375) (lf 8388199470112828) (lf 217375) (lf 217375))))) (node (node (node (node (lf 13351210519684) (lf 219445) (lf 17623379136592) (lf 13351210519684)) (node (lf 13080233331854) (lf 7050089782607902) (lf 13080233331854) (lf 13080233331854)) (node (lf 14919441995) (lf 8954173621598272) (lf 14919441995) (lf 14919441995)) (node (lf 17349179197644) (lf 8315763772384276) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 54337159) (lf 220075) (lf 54337159) (lf 54337159)) (node (lf 8597930391455892) (lf 16515252384808) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 61017) (lf 16247764342798) (lf 61017) (lf 61017)) (node (lf 30729779) (lf 17620146364452) (lf 30729779) (lf 30729779))) (node (node (lf 31245) (lf 13424502794286) (lf 31245) (lf 31245)) (node (lf 17062723103) (lf 8880641365023790) (lf 17062723103) (lf 17062723103)) (node (lf 32815693) (lf 12942094390280) (lf 32815693) (lf 32815693)) (node (lf 17625670871272) (lf 17617463572522) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 14107824649) (lf 17070130262094) (lf 14107824649) (lf 14107824649)) (node (lf 60658375) (lf 17480549957690) (lf 60658375) (lf 60658375)) (node (lf 16270021193) (lf 15961736372236) (lf 16270021193) (lf 16270021193)) (node (lf 34560932593) (lf 8597929972496434) (lf 34560932593) (lf 34560932593)))) (node (node (node (lf 13491068016773) (lf 215361) (lf 13491068016773) (lf 13491068016773)) (node (lf 15493683) (lf 7262020650440734) (lf 15493683) (lf 15493683)) (node (lf 8389164252632206) (lf 8740320219015244) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245391) (lf 17624974026772) (lf 32409245391) (lf 32409245391))) (node (node (lf 13381139) (lf 219505) (lf 13381139) (lf 13381139)) (node (lf 31748661) (lf 14178785991720) (lf 31748661) (lf 31748661)) (node (lf 114375) (lf 55341104) (lf 114375) (lf 114375)) (node (lf 16807930421) (lf 34403278886) (lf 16807930421) (lf 16807930421))) (node (node (lf 49729) (lf 26219692084) (lf 49729) (lf 49729)) (node (lf 34141732526) (lf 14180391875636) (lf 34141732526) (lf 34141732526)) (node (lf 52837) (lf 13081949796360) (lf 52837) (lf 52837)) (node (lf 17488635880682) (lf 12943168136240) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 31452649098) (lf 17074693664880) (lf 31452649098) (lf 31452649098)) (node (lf 31329718981) (lf 16521157978170) (lf 31329718981) (lf 31329718981)) (node (lf 32407669417) (lf 8316449893414924) (lf 32407669417) (lf 32407669417)) (node (lf 203659) (lf 16243057784888) (lf 203659) (lf 203659)))) (node (node (node (lf 71179) (lf 216397) (lf 71179) (lf 71179)) (node (lf 15719492147) (lf 8951420279105566) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 17345794850900) (lf 32401366733) (lf 32401366733)) (node (lf 8953355324464302) (lf 12254091698212) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 47524485) (lf 217469) (lf 47524485) (lf 47524485)) (node (lf 17070651) (lf 7049267296364590) (lf 17070651) (lf 17070651)) (node (lf 65385161) (lf 31730751544) (lf 65385161) (lf 65385161)) (node (lf 33484548789) (lf 17623368126502) (lf 33484548789) (lf 33484548789))) (node (node (lf 12341799) (lf 14182002492992) (lf 12341799) (lf 12341799)) (node (lf 67207868) (lf 7472854959427636) (lf 67207868) (lf 67207868)) (node (lf 27576901) (lf 34414305288) (lf 27576901) (lf 27576901)) (node (lf 34560400061) (lf 13494268229680) (lf 34560400061) (lf 34560400061))) (node (node (lf 16015885) (lf 8878027877404702) (lf 16015885) (lf 16015885)) (node (lf 54367883) (lf 7472856570040384) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 6626088460504078) (lf 29152811) (lf 29152811)) (node (lf 214291) (lf 7331431348993084) (lf 214291) (lf 214291)))) (node (node (node (lf 53811851) (lf 213335) (lf 53811851) (lf 53811851)) (node (lf 5552520258378024980) (lf 8878441536445480) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 109141) (lf 8954180064049264) (lf 109141) (lf 109141)) (node (lf 12955628752379952) (lf 13078728568868) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 56700052) (lf 13426109218846) (lf 56700052) (lf 56700052)) (node (lf 34007775925) (lf 7190829419495470) (lf 34007775925) (lf 34007775925)) (node (lf 128735) (lf 14313536366600) (lf 128735) (lf 128735)) (node (lf 65400551) (lf 8315766725174314) (lf 65400551) (lf 65400551))) (node (node (lf 14103629349) (lf 14595423774792) (lf 14103629349) (lf 14103629349)) (node (lf 28641168005) (lf 17066620928052) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 17614234470412) (lf 60132005) (lf 60132005)) (node (lf 13449173378055230) (lf 16248963387440) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 6319525391) (lf 7471477617092638) (lf 6319525391) (lf 6319525391)) (node (lf 31863445133) (lf 8739906291539008) (lf 31863445133) (lf 31863445133)) (node (lf 32825965) (lf 8596276678510612) (lf 32825965) (lf 32825965)) (node (lf 197927) (lf 8389848737566780) (lf 197927) (lf 197927)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 211245) (lf 17624179203132) (lf 4650039322884967428)) (node (lf 5444222897855681574) (lf 8949221255833630) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 31864494733) (lf 8881056097806400) (lf 31864494733) (lf 31864494733)) (node (lf 34020383467) (lf 8315214016566292) (lf 34020383467) (lf 34020383467))) (node (node (lf 10615528967) (lf 210267) (lf 10615528967) (lf 10615528967)) (node (lf 24340417173) (lf 7190003980462120) (lf 24340417173) (lf 24340417173)) (node (lf 6128983214008076308) (lf 14521858017292) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 32409244369) (lf 34402758692) (lf 32409244369) (lf 32409244369))) (node (node (lf 15899) (lf 26213924894) (lf 15899) (lf 15899)) (node (lf 33873296052) (lf 8738941802938414) (lf 33873296052) (lf 33873296052)) (node (lf 104091) (lf 14315683858440) (lf 104091) (lf 104091)) (node (lf 16271069753) (lf 14316489175082) (lf 16271069753) (lf 16271069753))) (node (node (lf 14107824679) (lf 17481641819208) (lf 14107824679) (lf 14107824679)) (node (lf 8036082504795268) (lf 8883528388374580) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62771943) (lf 6696731814679564) (lf 62771943) (lf 62771943)) (node (lf 34560929471) (lf 12943168139314) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 18092549) (lf 220471) (lf 18092549) (lf 18092549)) (node (lf 17064495) (lf 8457464676646942) (lf 17064495) (lf 17064495)) (node (lf 14918915599) (lf 8740319682144328) (lf 14918915599) (lf 14918915599)) (node (lf 15195754031) (lf 16787446984724) (lf 15195754031) (lf 15195754031))) (node (node (lf 23529856647) (lf 207209) (lf 23529856647) (lf 23529856647)) (node (lf 31224371) (lf 7190828614189096) (lf 31224371) (lf 31224371)) (node (lf 36375) (lf 29973573668) (lf 36375) (lf 36375)) (node (lf 65922739) (lf 17624978221092) (lf 65922739) (lf 65922739))) (node (node (lf 16530959) (lf 26218119214) (lf 16530959) (lf 16530959)) (node (lf 17062196783) (lf 8951422426589230) (lf 17062196783) (lf 17062196783)) (node (lf 66435789) (lf 14704648) (lf 66435789) (lf 66435789)) (node (lf 128635) (lf 8177090820087850) (lf 128635) (lf 128635))) (node (node (lf 60904102) (lf 17070935568468) (lf 60904102) (lf 60904102)) (node (lf 10890808841) (lf 17344184225850) (lf 10890808841) (lf 10890808841)) (node (lf 6489131342348980264) (lf 8315762698642444) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 34560406257) (lf 8319478650687538) (lf 34560406257) (lf 34560406257)))) (node (node (node (lf 18619911) (lf 204101) (lf 18619911) (lf 18619911)) (node (lf 63531187) (lf 8950870523287582) (lf 63531187) (lf 63531187)) (node (lf 13040393805) (lf 17344721109068) (lf 13040393805) (lf 13040393805)) (node (lf 34288819887) (lf 8174203796737060) (lf 34288819887) (lf 34288819887))) (node (node (lf 47001235) (lf 213369) (lf 47001235) (lf 47001235)) (node (lf 16255314473) (lf 16515252404264) (lf 16255314473) (lf 16255314473)) (node (lf 8670640303869078) (lf 29979867184) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34022484723) (lf 15965226037286) (lf 34022484723) (lf 34022484723))) (node (node (lf 13914661) (lf 27431573562) (lf 13914661) (lf 13914661)) (node (lf 17071677) (lf 17341499864116) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 16380497262600) (lf 117443) (lf 117443)) (node (lf 13378667731269692) (lf 16791473513520) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 12867085) (lf 17488621141116) (lf 12867085) (lf 12867085)) (node (lf 15971962424516) (lf 33317503034) (lf 15971962424516) (lf 15971962424516)) (node (lf 33483510441) (lf 8316587332369420) (lf 33483510441) (lf 33483510441)) (node (lf 198921) (lf 16380765699128) (lf 198921) (lf 198921)))) (node (node (node (lf 40704651) (lf 215375) (lf 40704651) (lf 40704651)) (node (lf 8202250773) (lf 8742238190362654) (lf 8202250773) (lf 8202250773)) (node (lf 32401365705) (lf 8883532683341908) (lf 32401365705) (lf 32401365705)) (node (lf 15195757137) (lf 14315683864612) (lf 15195757137) (lf 15195757137))) (node (node (lf 77335) (lf 213375) (lf 77335) (lf 77335)) (node (lf 31291) (lf 13217510224942) (lf 31291) (lf 31291)) (node (lf 63069) (lf 16247776401468) (lf 63069) (lf 63069)) (node (lf 8883537143515316) (lf 13079533871146) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 31050257063) (lf 25795002403) (lf 31050257063) (lf 31050257063)) (node (lf 100933) (lf 14042957649972) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 8313701114325004) (lf 30722597) (lf 30722597)) (node (lf 34019326653) (lf 16792815695920) (lf 34019326653) (lf 34019326653))) (node (node (lf 28592653) (lf 7471065300229150) (lf 28592653) (lf 28592653)) (node (lf 14651005453) (lf 8950600208781376) (lf 14651005453) (lf 14651005453)) (node (lf 62248619) (lf 6626913094231054) (lf 62248619) (lf 62248619)) (node (lf 215325) (lf 7331843665856572) (lf 215325) (lf 215325))))) (node (node (node (node (lf 99973) (lf 198961) (lf 8601230118017086) (lf 99973)) (node (lf 25681548943) (lf 14177439085598) (lf 25681548943) (lf 25681548943)) (node (lf 8318658068976836) (lf 17343110496320) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408718029) (lf 12939141603348) (lf 32408718029) (lf 32408718029))) (node (node (lf 9505146761122822) (lf 221531) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 32932981413) (lf 8878853853308968) (lf 32932981413) (lf 32932981413)) (node (lf 8600134121530564) (lf 29967278092) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254353) (lf 8316453114640420) (lf 34557254353) (lf 34557254353))) (node (node (lf 15482395) (lf 17480961031198) (lf 15482395) (lf 15482395)) (node (lf 8740697631) (lf 13767274434606) (lf 8740697631) (lf 8740697631)) (node (lf 25475669) (lf 22292745224) (lf 25475669) (lf 25475669)) (node (lf 6777679273082794040) (lf 6697972791801898) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 14105727525) (lf 16520106008652) (lf 14105727525) (lf 14105727525)) (node (lf 20746823) (lf 14044563013690) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 17615039779852) (lf 62770887) (lf 62770887)) (node (lf 34290392767) (lf 16379155083314) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 18106885) (lf 212283) (lf 18106885) (lf 18106885)) (node (lf 15183667759) (lf 7191377027829790) (lf 15183667759) (lf 15183667759)) (node (lf 6020685853485732878) (lf 17344184238152) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 14926257711) (lf 17617457805332) (lf 14926257711) (lf 14926257711))) (node (node (lf 72844) (lf 205711) (lf 72844) (lf 72844)) (node (lf 14962199) (lf 8457466018824232) (lf 14962199) (lf 14962199)) (node (lf 114393) (lf 16246159497252) (lf 114393) (lf 114393)) (node (lf 16271074901) (lf 17615046595622) (lf 16271074901) (lf 16271074901))) (node (node (lf 15281266963606) (lf 17480965225518) (lf 15281266963606) (lf 15281266963606)) (node (lf 33324575) (lf 17478134054958) (lf 33324575) (lf 33324575)) (node (lf 65119) (lf 31703719944) (lf 65119) (lf 65119)) (node (lf 32302651) (lf 8389846321647658) (lf 32302651) (lf 32302651))) (node (node (lf 15488523) (lf 33317503011) (lf 15488523) (lf 15488523)) (node (lf 14112033289) (lf 17482160576570) (lf 14112033289) (lf 14112033289)) (node (lf 32407670473) (lf 16236615331852) (lf 32407670473) (lf 32407670473)) (node (lf 17695063011568) (lf 8601228507404338) (lf 17695063011568) (lf 17695063011568)))) (node (node (node (lf 43855495) (lf 211273) (lf 43855495) (lf 43855495)) (node (lf 92725) (lf 8739901728136222) (lf 92725) (lf 92725)) (node (lf 15192072783) (lf 8951426721556558) (lf 15192072783) (lf 15192072783)) (node (lf 32139746991) (lf 6626366291203108) (lf 32139746991) (lf 32139746991))) (node (node (lf 22293011) (lf 219513) (lf 22293011) (lf 22293011)) (node (lf 5658706694147429402) (lf 8742239532539944) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 31765077) (lf 31733897264) (lf 31765077) (lf 31765077)) (node (lf 34021435061) (lf 8316453383075878) (lf 34021435061) (lf 34021435061))) (node (node (lf 30780246661) (lf 32263430202) (lf 30780246661) (lf 30780246661)) (node (lf 17070641) (lf 7261198969503796) (lf 17070641) (lf 17070641)) (node (lf 124651) (lf 16244131530760) (lf 124651) (lf 124651)) (node (lf 34560407229) (lf 27938287664) (lf 34560407229) (lf 34560407229))) (node (node (lf 28595749) (lf 6766965536346142) (lf 28595749) (lf 28595749)) (node (lf 20748875) (lf 17349552955450) (lf 20748875) (lf 20748875)) (node (lf 8742248285587624) (lf 8317824282959884) (lf 8742248285587624) (lf 8742248285587624)) (node (lf 206089) (lf 16386402865208) (lf 206089) (lf 206089)))) (node (node (node (lf 44899979) (lf 211285) (lf 44899979) (lf 44899979)) (node (lf 15718443541) (lf 8953894180286494) (lf 15718443541) (lf 15718443541)) (node (lf 16520780028104) (lf 17349552955488) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195742769) (lf 34402754596) (lf 15195742769) (lf 15195742769))) (node (node (lf 77459) (lf 221567) (lf 77459) (lf 77459)) (node (lf 16794286645) (lf 14591905002542) (lf 16794286645) (lf 16794286645)) (node (lf 63003) (lf 16243326232126) (lf 63003) (lf 63003)) (node (lf 8883537139837108) (lf 16240641859626) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 15828877659782) (lf 17068231524387) (lf 15828877659782) (lf 15828877659782)) (node (lf 5840188786643076100) (lf 8880642170330164) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 6274107029604364) (lf 61196997) (lf 61196997)) (node (lf 9024618898766012) (lf 16380765699120) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 6589011495) (lf 8878440194268190) (lf 6589011495) (lf 6589011495)) (node (lf 5984585725245949964) (lf 8458293873776704) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65918635) (lf 17624167144462) (lf 65918635) (lf 65918635)) (node (lf 210207) (lf 17618542037052) (lf 210207) (lf 210207))))) (node (node (node (node (lf 75403) (lf 211253) (lf 17623375990852) (lf 75403)) (node (lf 32128196263) (lf 17063668118558) (lf 32128196263) (lf 32128196263)) (node (lf 8318657665534092) (lf 8953348987871296) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 17349582640356) (lf 34398560276) (lf 17349582640356) (lf 17349582640356))) (node (node (lf 54337163) (lf 215393) (lf 54337163) (lf 54337163)) (node (lf 16792832795812) (lf 14041341785128) (lf 16792832795812) (lf 16792832795812)) (node (lf 8600133718083732) (lf 14525079255052) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 17624595028176) (lf 8317002870458404) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 21247108234) (lf 26216546344) (lf 21247108234) (lf 21247108234)) (node (lf 33325631) (lf 7473266470984750) (lf 33325631) (lf 33325631)) (node (lf 24422989) (lf 15965226028040) (lf 24422989) (lf 24422989)) (node (lf 34559355625) (lf 8316453919946794) (lf 34559355625) (lf 34559355625))) (node (node (lf 7663276553) (lf 14596229081166) (lf 7663276553) (lf 7663276553)) (node (lf 20745735) (lf 16518473613370) (lf 20745735) (lf 20745735)) (node (lf 119401) (lf 13075507339276) (lf 119401) (lf 119401)) (node (lf 9024755801373886) (lf 7331292567861298) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 43330181) (lf 209815) (lf 43330181) (lf 43330181)) (node (lf 15183667753) (lf 8739489411272734) (lf 15183667753) (lf 15183667753)) (node (lf 32132402831) (lf 7473270497516620) (lf 32132402831) (lf 32132402831)) (node (lf 6597710796861000750) (lf 8390118246766612) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 106638) (lf 215409) (lf 106638) (lf 106638)) (node (lf 10915272581991446) (lf 8739490753450024) (lf 10915272581991446) (lf 10915272581991446)) (node (lf 108231) (lf 15349720840234) (lf 108231) (lf 108231)) (node (lf 16808995381) (lf 14315952300070) (lf 16808995381) (lf 16808995381))) (node (node (lf 33311) (lf 14182431890484) (lf 33311) (lf 33311)) (node (lf 34276212383) (lf 13218315531316) (lf 34276212383) (lf 34276212383)) (node (lf 114335) (lf 27938287624) (lf 114335) (lf 114335)) (node (lf 66451179) (lf 17624174484522) (lf 66451179) (lf 66451179))) (node (node (lf 31587128971) (lf 33855422531) (lf 31587128971) (lf 31587128971)) (node (lf 5912387943877872648) (lf 17070110579770) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31333388969) (lf 6909074999375884) (lf 31333388969) (lf 31333388969)) (node (lf 17694793523392) (lf 13494268229688) (lf 17694793523392) (lf 17694793523392)))) (node (node (node (lf 9293627404848132) (lf 211277) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 15718443571) (lf 8458839066191902) (lf 15718443571) (lf 15718443571)) (node (lf 15192072777) (lf 8883531878035534) (lf 15192072777) (lf 15192072777)) (node (lf 8953355324476622) (lf 8315216164049956) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 47524499) (lf 212349) (lf 47524499) (lf 47524499)) (node (lf 96829) (lf 8954170400372776) (lf 96829) (lf 96829)) (node (lf 56994505) (lf 28369779768) (lf 56994505) (lf 56994505)) (node (lf 34022484661) (lf 8598065800838182) (lf 34022484661) (lf 34022484661))) (node (node (lf 15692244011652) (lf 13770118172736) (lf 15692244011652) (lf 15692244011652)) (node (lf 50691260) (lf 8738942608244788) (lf 50691260) (lf 50691260)) (node (lf 117349) (lf 16245742149640) (lf 117349) (lf 117349)) (node (lf 34560404189) (lf 32779563056) (lf 34560404189) (lf 34560404189))) (node (node (lf 16015909) (lf 11566103679006) (lf 16015909) (lf 16015909)) (node (lf 61709003) (lf 17488603052090) (lf 61709003) (lf 61709003)) (node (lf 8742248285049000) (lf 17623898183692) (lf 8742248285049000) (lf 8742248285049000)) (node (lf 204047) (lf 34421659704) (lf 204047) (lf 204047)))) (node (node (node (lf 6667) (lf 218453) (lf 6667) (lf 6667)) (node (lf 15717386773) (lf 7189591663598632) (lf 15717386773) (lf 15717386773)) (node (lf 108227) (lf 17488603052128) (lf 108227) (lf 108227)) (node (lf 15194169905) (lf 8597240898675748) (lf 15194169905) (lf 15194169905))) (node (node (lf 41758343) (lf 26213905438) (lf 41758343) (lf 41758343)) (node (lf 32799285) (lf 17340694557742) (lf 32799285) (lf 32799285)) (node (lf 113355) (lf 14312462620680) (lf 113355) (lf 113355)) (node (lf 65143) (lf 12254898578474) (lf 65143) (lf 65143))) (node (node (lf 6587436581) (lf 17480969944128) (lf 6587436581) (lf 6587436581)) (node (lf 30789702341) (lf 8881054487193652) (lf 30789702341) (lf 30789702341)) (node (lf 62245541) (lf 8174063136557068) (lf 62245541) (lf 62245541)) (node (lf 13449173917031518) (lf 15970863194160) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 14911036967) (lf 7049265148880926) (lf 14911036967) (lf 14911036967)) (node (lf 31864494795) (lf 7473268886903872) (lf 31864494795) (lf 31864494795)) (node (lf 16805844557) (lf 11289873106964) (lf 16805844557) (lf 16805844557)) (node (lf 218399) (lf 8599305704218684) (lf 218399) (lf 218399))))) (node (node (node (node (lf 68101) (lf 210231) (lf 17624184446032) (lf 68101)) (node (lf 16378768215182) (lf 7190827272011806) (lf 16378768215182) (lf 16378768215182)) (node (lf 10892383759) (lf 7473132521691208) (lf 10892383759) (lf 10892383759)) (node (lf 17349582637260) (lf 8597238751192084) (lf 17349582637260) (lf 17349582637260))) (node (node (lf 45956751) (lf 202083) (lf 45956751) (lf 45956751)) (node (lf 16792832788628) (lf 17065010295848) (lf 16792832788628) (lf 16792832788628)) (node (lf 45591) (lf 34397005326) (lf 45591) (lf 45591)) (node (lf 64875251) (lf 8319476771639332) (lf 64875251) (lf 64875251))) (node (node (lf 16001549) (lf 26218099758) (lf 16001549) (lf 16001549)) (node (lf 16545327) (lf 14591908161582) (lf 16545327) (lf 16545327)) (node (lf 47693) (lf 13491852301320) (lf 47693) (lf 47693)) (node (lf 17625670871256) (lf 8175853869497386) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 31317118629) (lf 17345008171086) (lf 31317118629) (lf 31317118629)) (node (lf 52792967) (lf 14183076237370) (lf 52792967) (lf 52792967)) (node (lf 16270021161) (lf 16236615327756) (lf 16270021161) (lf 16270021161)) (node (lf 34560932545) (lf 17617465669682) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 69127) (lf 217409) (lf 69127) (lf 69127)) (node (lf 15492627) (lf 7473126884546590) (lf 15492627) (lf 15492627)) (node (lf 8389164252630158) (lf 8881057708419148) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409245359) (lf 5992772710976548) (lf 32409245359) (lf 32409245359))) (node (node (lf 4938833749578622995) (lf 200053) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 17068585) (lf 8739903070313512) (lf 17068585) (lf 17068585)) (node (lf 114327) (lf 58486832) (lf 114327) (lf 114327)) (node (lf 15729994293) (lf 12254361707558) (lf 15729994293) (lf 15729994293))) (node (node (lf 38679904286) (lf 16518894116916) (lf 38679904286) (lf 38679904286)) (node (lf 34141732510) (lf 14592710308916) (lf 34141732510) (lf 34141732510)) (node (lf 6381115388755739682) (lf 13494268229640) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 129661) (lf 13080607614000) (lf 129661) (lf 129661))) (node (node (lf 61429386) (lf 17349571573872) (lf 61429386) (lf 61429386)) (node (lf 31329723081) (lf 17070915889210) (lf 31329723081) (lf 31329723081)) (node (lf 33481411273) (lf 8386818638116876) (lf 33481411273) (lf 33481411273)) (node (lf 205711) (lf 16380497262648) (lf 205711) (lf 205711)))) (node (node (node (lf 3938827) (lf 218445) (lf 3938827) (lf 3938827)) (node (lf 7126927893) (lf 16513910226974) (lf 7126927893) (lf 7126927893)) (node (lf 54894285) (lf 17483234328660) (lf 54894285) (lf 54894285)) (node (lf 8953355323415726) (lf 22026412068) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 55913093) (lf 219517) (lf 55913093) (lf 55913093)) (node (lf 16794286651) (lf 7260373530470446) (lf 16794286651) (lf 16794286651)) (node (lf 111305) (lf 31733897272) (lf 111305) (lf 111305)) (node (lf 34021427925) (lf 17623904999462) (lf 34021427925) (lf 34021427925))) (node (node (lf 12340743) (lf 14182435036224) (lf 12340743) (lf 12340743)) (node (lf 35395) (lf 13768079740980) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 34422184968) (lf 27576869) (lf 27576869)) (node (lf 34560391869) (lf 14318905096240) (lf 34560391869) (lf 34560391869))) (node (node (lf 28604977) (lf 8948396622106654) (lf 28604977) (lf 28604977)) (node (lf 105037) (lf 13769690353728) (lf 105037) (lf 105037)) (node (lf 28087851) (lf 6626363338413070) (lf 28087851) (lf 28087851)) (node (lf 199957) (lf 8175856285416508) (lf 199957) (lf 199957)))) (node (node (node (lf 53811845) (lf 214359) (lf 53811845) (lf 53811845)) (node (lf 5552520258781464596) (lf 8948810281147432) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 15725791765) (lf 8954181137791096) (lf 15725791765) (lf 15725791765)) (node (lf 32409246441) (lf 14315683868708) (lf 32409246441) (lf 32409246441))) (node (node (lf 56700052) (lf 13770109259806) (lf 56700052) (lf 56700052)) (node (lf 50428596) (lf 7261198164197422) (lf 50428596) (lf 50428596)) (node (lf 114331) (lf 11429454825480) (lf 114331) (lf 114331)) (node (lf 66973427) (lf 8597241703982122) (lf 66973427) (lf 66973427))) (node (node (lf 7663276583) (lf 26894712904) (lf 7663276583) (lf 7663276583)) (node (lf 30791801541) (lf 17341499883572) (lf 30791801541) (lf 30791801541)) (node (lf 29151847) (lf 11701114131468) (lf 29151847) (lf 29151847)) (node (lf 6885977045520137278) (lf 16386402865200) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14910510631) (lf 12390737405982) (lf 14910510631) (lf 14910510631)) (node (lf 31864494789) (lf 8880643780942912) (lf 31864494789) (lf 31864494789)) (node (lf 29678157) (lf 17614236567572) (lf 29678157) (lf 29678157)) (node (lf 200999) (lf 17623373893692) (lf 200999) (lf 200999)))))) (node (node (node (node (node (lf 69253) (lf 219437) (lf 17624984512572) (lf 69253)) (node (lf 25681548967) (lf 13215362741278) (lf 25681548967) (lf 25681548967)) (node (lf 29715958413) (lf 8951424842508352) (lf 29715958413) (lf 29715958413)) (node (lf 32408721101) (lf 8596688995374100) (lf 32408721101) (lf 32408721101))) (node (node (lf 10615537167) (lf 212315) (lf 10615537167) (lf 10615537167)) (node (lf 32930883237) (lf 12392079583272) (lf 32930883237) (lf 32930883237)) (node (lf 32940337861) (lf 15346491738124) (lf 32940337861) (lf 32940337861)) (node (lf 34557255377) (lf 6909078220601380) (lf 34557255377) (lf 34557255377))) (node (node (lf 13843) (lf 16518888349726) (lf 13843) (lf 13843)) (node (lf 97855) (lf 8879679292342318) (lf 97855) (lf 97855)) (node (lf 128667) (lf 15964957591560) (lf 128667) (lf 128667)) (node (lf 13237654830239832) (lf 16240641863722) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 14103629321) (lf 14183643782220) (lf 14103629321) (lf 14103629321)) (node (lf 8036632260609156) (lf 8953897133076532) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 8174475453420556) (lf 64869095) (lf 64869095)) (node (lf 34560925375) (lf 13080607617074) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 5511685) (lf 205113) (lf 5511685) (lf 5511685)) (node (lf 29647407) (lf 8738939655454750) (lf 29647407) (lf 29647407)) (node (lf 14918913551) (lf 8951425916250184) (lf 14918913551) (lf 14918913551)) (node (lf 17075330639) (lf 34398564372) (lf 17075330639) (lf 17075330639))) (node (node (lf 27829026447) (lf 209257) (lf 27829026447) (lf 27829026447)) (node (lf 16544295) (lf 7261197358891048) (lf 16544295) (lf 16544295)) (node (lf 60951) (lf 14525085546532) (lf 60951) (lf 60951)) (node (lf 8813030826419378) (lf 11704603792422) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5155429569463331854) (lf 16518892544046) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196767) (lf 16516057710638) (lf 17062196767) (lf 17062196767)) (node (lf 33880910028) (lf 25248686088) (lf 33880910028) (lf 33880910028)) (node (lf 33356411) (lf 8317828309491754) (lf 33356411) (lf 33356411))) (node (node (lf 60904100) (lf 17345813477460) (lf 60904100) (lf 60904100)) (node (lf 14112034313) (lf 17481623703610) (lf 14112034313) (lf 14112034313)) (node (lf 6489413298765205544) (lf 17616113525772) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 34560406209) (lf 8389847395389490) (lf 34560406209) (lf 34560406209)))) (node (node (node (lf 39657095) (lf 206149) (lf 39657095) (lf 39657095)) (node (lf 32527967890) (lf 7473264323501086) (lf 32527967890) (lf 32527967890)) (node (lf 15187877453) (lf 17482160586828) (lf 15187877453) (lf 15187877453)) (node (lf 32409231023) (lf 11704335356964) (lf 32409231023) (lf 32409231023))) (node (node (lf 47003283) (lf 214393) (lf 47003283) (lf 47003283)) (node (lf 16257413673) (lf 17065010315304) (lf 16257413673) (lf 16257413673)) (node (lf 111193) (lf 29980392496) (lf 111193) (lf 111193)) (node (lf 33484564181) (lf 6909078489036838) (lf 33484564181) (lf 33484564181))) (node (node (lf 5263726380768838660) (lf 27700010042) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17071673) (lf 17478939341876) (lf 17071673) (lf 17071673)) (node (lf 120551) (lf 34409052168) (lf 120551) (lf 120551)) (node (lf 6849877879488034876) (lf 34406425648) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 28598827) (lf 6133646834028574) (lf 28598827) (lf 28598827)) (node (lf 15971964261062) (lf 33855422522) (lf 15971964261062) (lf 15971964261062)) (node (lf 32407655081) (lf 8598062311177228) (lf 32407655081) (lf 32407655081)) (node (lf 200969) (lf 34409577528) (lf 200969) (lf 200969)))) (node (node (node (lf 44898955) (lf 216399) (lf 44898955) (lf 44898955)) (node (lf 15719494197) (lf 8882975679766558) (lf 15719494197) (lf 15719494197)) (node (lf 54893257) (lf 8953901428043860) (lf 54893257) (lf 54893257)) (node (lf 15195757105) (lf 15964957597732) (lf 15195757105) (lf 15195757105))) (node (node (lf 11795) (lf 215423) (lf 11795) (lf 11795)) (node (lf 32799291) (lf 13767268135982) (lf 32799291) (lf 32799291)) (node (lf 47643) (lf 34409063996) (lf 47643) (lf 47643)) (node (lf 8883537143507124) (lf 13491852304426) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 31048683143) (lf 25795003968) (lf 31048683143) (lf 31048683143)) (node (lf 11428729413) (lf 7473267276291124) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 17612086978572) (lf 26511909) (lf 26511909)) (node (lf 9024618900871388) (lf 34409052208) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 28604941) (lf 11978420542494) (lf 28604941) (lf 28604941)) (node (lf 14649952781) (lf 7262025213843520) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 6909075267811342) (lf 65920747) (lf 65920747)) (node (lf 217373) (lf 8176268602279996) (lf 217373) (lf 217373))))) (node (node (node (node (lf 71303) (lf 201009) (lf 17624179727422) (lf 71303)) (node (lf 32128196267) (lf 14589757518878) (lf 32128196267) (lf 32128196267)) (node (lf 7754883078391948) (lf 17480549974080) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34020383437) (lf 15962810114068) (lf 34020383437) (lf 34020383437))) (node (node (lf 9505146765057542) (lf 207763) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 32932981397) (lf 8949222598010920) (lf 32932981397) (lf 32932981397)) (node (lf 7755433910044820) (lf 18812268556) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557252305) (lf 8597928093448228) (lf 34557252305) (lf 34557252305))) (node (node (lf 15480339) (lf 13426111840296) (lf 15480339) (lf 15480339)) (node (lf 17062723131) (lf 8739491558756398) (lf 17062723131) (lf 17062723131)) (node (lf 25475661) (lf 22294842376) (lf 25475661) (lf 25475661)) (node (lf 13237654827085880) (lf 6909079025907754) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 7661177353) (lf 17069861826636) (lf 7661177353) (lf 7661177353)) (node (lf 27038279) (lf 14182002491450) (lf 27038279) (lf 27038279)) (node (lf 62770855) (lf 12250870472716) (lf 62770855) (lf 62770855)) (node (lf 9024756340350174) (lf 16791473516594) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 39131781) (lf 215355) (lf 39131781) (lf 39131781)) (node (lf 17064489) (lf 7261745772531742) (lf 17064489) (lf 17064489)) (node (lf 6020685853485730830) (lf 17481623715912) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074802255) (lf 8319474624155668) (lf 17074802255) (lf 17074802255))) (node (node (lf 54598796) (lf 209263) (lf 54598796) (lf 54598796)) (node (lf 10911423484414998) (lf 8738940997632040) (lf 10911423484414998) (lf 10911423484414998)) (node (lf 111303) (lf 16247770109988) (lf 111303) (lf 111303)) (node (lf 16807945781) (lf 22294847526) (lf 16807945781) (lf 16807945781))) (node (node (lf 15281266963598) (lf 26219672628) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062190623) (lf 8882977827250222) (lf 17062190623) (lf 17062190623)) (node (lf 48671) (lf 67133448) (lf 48671) (lf 48671)) (node (lf 32298555) (lf 17623369175082) (lf 32298555) (lf 32298555))) (node (node (lf 28079659) (lf 33317503043) (lf 28079659) (lf 28079659)) (node (lf 14114132489) (lf 14596199980090) (lf 14114132489) (lf 14114132489)) (node (lf 32407670441) (lf 16786373242892) (lf 32407670441) (lf 32407670441)) (node (lf 17695063011520) (lf 17623908145202) (lf 17695063011520) (lf 17695063011520)))) (node (node (node (lf 52252295) (lf 213321) (lf 52252295) (lf 52252295)) (node (lf 8202250803) (lf 8880639217540126) (lf 8202250803) (lf 8202250803)) (node (lf 13040392777) (lf 17070110589006) (lf 13040392777) (lf 13040392777)) (node (lf 34288291535) (lf 6696735035905060) (lf 34288291535) (lf 34288291535))) (node (node (lf 22292997) (lf 199555) (lf 22292997) (lf 22292997)) (node (lf 5660817894048293930) (lf 8953345766645800) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 25473609) (lf 67151408) (lf 25473609) (lf 25473609)) (node (lf 32947153589) (lf 8386822127777830) (lf 32947153589) (lf 32947153589))) (node (node (lf 24203315844) (lf 33337176122) (lf 24203315844) (lf 24203315844)) (node (lf 17068593) (lf 7472305203609652) (lf 17068593) (lf 17068593)) (node (lf 120515) (lf 16793889441800) (lf 120515) (lf 120515)) (node (lf 34023008957) (lf 31165804592) (lf 34023008957) (lf 34023008957))) (node (node (lf 16012813) (lf 7189178004557854) (lf 16012813) (lf 16012813)) (node (lf 20223499) (lf 17486992433210) (lf 20223499) (lf 20223499)) (node (lf 8460291869348008) (lf 17620140072972) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 208137) (lf 34420609080) (lf 208137) (lf 208137)))) (node (node (node (lf 44906123) (lf 212309) (lf 44906123) (lf 44906123)) (node (lf 8201194005) (lf 8954169058195486) (lf 8201194005) (lf 8201194005)) (node (lf 43603) (lf 17486992433248) (lf 43603) (lf 43603)) (node (lf 15195230801) (lf 12254093272100) (lf 15195230801) (lf 15195230801))) (node (node (lf 81559) (lf 13422887981086) (lf 81559) (lf 81559)) (node (lf 33341) (lf 23379080238) (lf 33341) (lf 33341)) (node (lf 6237280849675981850) (lf 11701112543240) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 126583) (lf 16378081337386) (lf 126583) (lf 126583))) (node (node (lf 30914203270) (lf 17068231525952) (lf 30914203270) (lf 30914203270)) (node (lf 5840189336398889988) (lf 14592713467956) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 11288799365132) (lf 61196965) (lf 61196965)) (node (lf 8918858818762940) (lf 16793084132400) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 6589011471) (lf 8948808938970142) (lf 6589011471) (lf 6589011471)) (node (lf 5984586550283113484) (lf 8739768852584512) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 5992633124538388) (lf 61707947) (lf 61707947)) (node (lf 213279) (lf 8177093236006972) (lf 213279) (lf 213279))))) (node (node (node (node (lf 99979) (lf 212277) (lf 17624181300292) (lf 99979)) (node (lf 32123997839) (lf 17338547074078) (lf 32123997839) (lf 32123997839)) (node (lf 8318658068973708) (lf 8883529998987328) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 16524545476812) (lf 12251945788436) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 41754247) (lf 217441) (lf 41754247) (lf 41754247)) (node (lf 16792832795796) (lf 14178781262888) (lf 16792832795796) (lf 16792832795796)) (node (lf 45651) (lf 15349712975884) (lf 45651) (lf 45651)) (node (lf 17624595026128) (lf 8177090014781476) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 10765) (lf 17068646789160) (lf 10765) (lf 10765)) (node (lf 8740691487) (lf 14179591298094) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 22829618184) (lf 32815701) (lf 32815701)) (node (lf 34559349465) (lf 8386822664648746) (lf 34559349465) (lf 34559349465))) (node (node (lf 14107828777) (lf 27700019278) (lf 14107828777) (lf 14107828777)) (node (lf 5876288089845695494) (lf 17068231524410) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16270021223) (lf 13487825772556) (lf 16270021223) (lf 16270021223)) (node (lf 8989227831901374) (lf 8316454993688626) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 51718789) (lf 211265) (lf 51718789) (lf 51718789)) (node (lf 10703754299202600) (lf 8880226900676638) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 8389164252632262) (lf 14595934693452) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597218146260130862) (lf 17623900280852) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 106636) (lf 216433) (lf 106636) (lf 106636)) (node (lf 17068597) (lf 8950596987555880) (lf 17068597) (lf 17068597)) (node (lf 126675) (lf 14316489973802) (lf 126675) (lf 126675)) (node (lf 16271067733) (lf 15965226033190) (lf 16271067733) (lf 16271067733))) (node (node (lf 49695) (lf 14592710305827) (lf 49695) (lf 49695)) (node (lf 34275679903) (lf 13768073442356) (lf 34275679903) (lf 34275679903)) (node (lf 25473617) (lf 31165804552) (lf 25473617) (lf 25473617)) (node (lf 66975475) (lf 17624979793962) (lf 66975475) (lf 66975475))) (node (node (lf 45700746) (lf 33874049120) (lf 45700746) (lf 45700746)) (node (lf 31325523653) (lf 17344989535290) (lf 31325523653) (lf 31325523653)) (node (lf 33483510501) (lf 7331287467587596) (lf 33483510501) (lf 33483510501)) (node (lf 197891) (lf 14318905096248) (lf 197891) (lf 197891)))) (node (node (node (lf 18151616025094) (lf 212301) (lf 18151616025094) (lf 18151616025094)) (node (lf 8201201189) (lf 8740314044999710) (lf 8201201189) (lf 8201201189)) (node (lf 11829658509417544) (lf 16521157984340) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 8953355324476590) (lf 8596691142857764) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 55913107) (lf 213919) (lf 55913107) (lf 55913107)) (node (lf 8740173365) (lf 12392874928174) (lf 8740173365) (lf 8740173365)) (node (lf 65385173) (lf 29980392504) (lf 65385173) (lf 65385173)) (node (lf 33484557013) (lf 8177090283216934) (lf 33484557013) (lf 33484557013))) (node (node (lf 30648912516) (lf 14044996081728) (lf 30648912516) (lf 30648912516)) (node (lf 34410429628) (lf 8879680097648692) (lf 34410429628) (lf 34410429628)) (node (lf 28627557) (lf 16383181627400) (lf 28627557) (lf 28627557)) (node (lf 34560404157) (lf 67137584) (lf 34560404157) (lf 34560404157))) (node (node (lf 12864013) (lf 8455815409192990) (lf 12864013) (lf 12864013)) (node (lf 53843595) (lf 7191381591232576) (lf 53843595) (lf 53843595)) (node (lf 120427) (lf 17624166620172) (lf 120427) (lf 120427)) (node (lf 206095) (lf 34423760952) (lf 206095) (lf 206095)))) (node (node (node (lf 6661) (lf 221525) (lf 6661) (lf 6661)) (node (lf 5550549658663143444) (lf 11979762719784) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 124627) (lf 8883536441438320) (lf 124627) (lf 124627)) (node (lf 12955629021876304) (lf 17616119817252) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 76948) (lf 13215362729502) (lf 76948) (lf 76948)) (node (lf 32799285) (lf 17478134035502) (lf 32799285) (lf 32799285)) (node (lf 128733) (lf 16236615309320) (lf 128733) (lf 128733)) (node (lf 65400563) (lf 6626916852327466) (lf 65400563) (lf 65400563))) (node (node (lf 7661178405) (lf 14045667956808) (lf 7661178405) (lf 7661178405)) (node (lf 27567426181) (lf 8951423231895604) (lf 27567426181) (lf 27567426181)) (node (lf 64342725) (lf 8314800625960972) (lf 64342725) (lf 64342725)) (node (lf 13449173917023294) (lf 16245742149680) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 8468585999) (lf 7190002638284830) (lf 8468585999) (lf 8468585999)) (node (lf 28105348749) (lf 14182007217216) (lf 28105348749) (lf 28105348749)) (node (lf 29678181) (lf 6625951826855956) (lf 29678181) (lf 29678181)) (node (lf 205089) (lf 17620152655932) (lf 205089) (lf 205089))))) (node (node (node (node (lf 3412485) (lf 213303) (lf 17624190737512) (lf 3412485)) (node (lf 16380782793870) (lf 7261196016713758) (lf 16380782793870) (lf 16380782793870)) (node (lf 14919441935) (lf 7473269960645704) (lf 14919441935) (lf 14919441935)) (node (lf 122479) (lf 17616115622932) (lf 122479) (lf 122479))) (node (node (lf 54345359) (lf 207203) (lf 54345359) (lf 54345359)) (node (lf 16544307) (lf 17339889251368) (lf 16544307) (lf 16544307)) (node (lf 42567) (lf 15347303339044) (lf 42567) (lf 42567)) (node (lf 65923827) (lf 17623367602212) (lf 65923827) (lf 65923827))) (node (node (lf 9998691924977676) (lf 13426113413166) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 16545311) (lf 8458841213675566) (lf 16545311) (lf 16545311)) (node (lf 64093) (lf 14316489167880) (lf 64093) (lf 64093)) (node (lf 17144231350488) (lf 8316591358901290) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 44387492) (lf 17482447125582) (lf 44387492) (lf 44387492)) (node (lf 54365831) (lf 14595394670650) (lf 54365831) (lf 54365831)) (node (lf 15194165801) (lf 16374054805516) (lf 15194165801) (lf 15194165801)) (node (lf 34560930545) (lf 8316592432643122) (lf 34560930545) (lf 34560930545)))) (node (node (node (lf 3936775) (lf 220481) (lf 3936775) (lf 3936775)) (node (lf 30176819) (lf 8458289310373918) (lf 30176819) (lf 30176819)) (node (lf 8389164117101710) (lf 8951426453121100) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819943) (lf 11429457447972) (lf 34288819943) (lf 34288819943))) (node (node (lf 40708755) (lf 202101) (lf 40708755) (lf 40708755)) (node (lf 31752761) (lf 14591102855208) (lf 31752761) (lf 31752761)) (node (lf 126663) (lf 25254721584) (lf 126663) (lf 126663)) (node (lf 6705727369736931380) (lf 6626916315456550) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 18979) (lf 17480966798388) (lf 18979) (lf 18979)) (node (lf 17480567053470) (lf 24184386612) (lf 17480567053470) (lf 17480567053470)) (node (lf 118501) (lf 14318905096200) (lf 118501) (lf 118501)) (node (lf 13378667733375068) (lf 15966836646960) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 31452649098) (lf 17487010528368) (lf 31452649098) (lf 31452649098)) (node (lf 8177645701663940) (lf 17345794844730) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 33481411241) (lf 8597924872222732) (lf 33481411241) (lf 33481411241)) (node (lf 206083) (lf 16792815695928) (lf 206083) (lf 206083)))) (node (node (node (lf 11279883) (lf 221517) (lf 11279883) (lf 11279883)) (node (lf 15717393957) (lf 17063668138014) (lf 15717393957) (lf 15717393957)) (node (lf 32401366729) (lf 8742245438120020) (lf 32401366729) (lf 32401366729)) (node (lf 8953285932850350) (lf 12941289087012) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 55929493) (lf 221565) (lf 55929493) (lf 55929493)) (node (lf 16021045) (lf 7471479764576302) (lf 16021045) (lf 16021045)) (node (lf 127705) (lf 16243057796668) (lf 127705) (lf 127705)) (node (lf 34021427893) (lf 12254897004586) (lf 34021427893) (lf 34021427893))) (node (node (lf 27024935) (lf 14594320924707) (lf 27024935) (lf 27024935)) (node (lf 101059) (lf 8458017385254964) (lf 101059) (lf 101059)) (node (lf 30726757) (lf 5991532539160588) (lf 30726757) (lf 30726757)) (node (lf 34021432029) (lf 15968178829360) (lf 34021432029) (lf 34021432029))) (node (node (lf 28598797) (lf 6345165384997918) (lf 28598797) (lf 28598797)) (node (lf 14649955909) (lf 8458018995867712) (lf 14649955909) (lf 14649955909)) (node (lf 62773995) (lf 8315213211259918) (lf 62773995) (lf 62773995)) (node (lf 205077) (lf 8316593774820412) (lf 205077) (lf 205077)))) (node (node (node (lf 27417449604) (lf 217431) (lf 27417449604) (lf 27417449604)) (node (lf 25414690469) (lf 12392069621800) (lf 25414690469) (lf 25414690469)) (node (lf 6128983214411523140) (lf 28369254408) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34557255405) (lf 15964957601828) (lf 34557255405) (lf 34557255405))) (node (node (lf 110742) (lf 14044987168798) (lf 110742) (lf 110742)) (node (lf 33873296052) (lf 7472304398303278) (lf 33873296052) (lf 33873296052)) (node (lf 128723) (lf 11704333781000) (lf 128723) (lf 128723)) (node (lf 66973415) (lf 17616121390122) (lf 66973415) (lf 66973415))) (node (node (lf 6587436553) (lf 16519569137736) (lf 6587436553) (lf 6587436553)) (node (lf 28642216581) (lf 17478939361332) (lf 28642216581) (lf 28642216581)) (node (lf 27577927) (lf 6274519346467852) (lf 27577927) (lf 27577927)) (node (lf 34560931567) (lf 16799258171440) (lf 34560931567) (lf 34560931567))) (node (node (lf 14910510607) (lf 8456640042919966) (lf 14910510607) (lf 14910510607)) (node (lf 28105345677) (lf 14594324080704) (lf 28105345677) (lf 28105345677)) (node (lf 16805841485) (lf 11702187873300) (lf 16805841485) (lf 16805841485)) (node (lf 202023) (lf 8390123615475772) (lf 202023) (lf 202023)))))) (node (node (node (node (node (lf 71301) (lf 210223) (lf 8317006360119358) (lf 71301)) (node (lf 23533014671) (lf 13765120652318) (lf 23533014671) (lf 23533014671)) (node (lf 31863442061) (lf 16518473629760) (lf 31863442061) (lf 31863442061)) (node (lf 34019333837) (lf 12251944214548) (lf 34019333837) (lf 34019333837))) (node (node (lf 9502945590383622) (lf 215387) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 32930883221) (lf 8456641385097256) (lf 32930883221) (lf 32930883221)) (node (lf 32940337813) (lf 15347297047564) (lf 32940337813) (lf 32940337813)) (node (lf 34557254377) (lf 7331290688813092) (lf 34557254377) (lf 34557254377))) (node (node (lf 13835) (lf 17068644167710) (lf 13835) (lf 13835)) (node (lf 17071675) (lf 8950048037044270) (lf 17071675) (lf 17071675)) (node (lf 8811378329097370) (lf 16239836547080) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 13237654830239800) (lf 16790399774762) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 7663276581) (lf 14595960645708) (lf 7663276581) (lf 7663276581)) (node (lf 8036632797480068) (lf 8954172010985524) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61198023) (lf 8315212942824460) (lf 61198023) (lf 61198023)) (node (lf 34291445439) (lf 15966836650034) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 9705989) (lf 207161) (lf 9705989) (lf 9705989)) (node (lf 8737021481) (lf 8879677144858654) (lf 8737021481) (lf 8737021481)) (node (lf 6020685853485732934) (lf 16519547371592) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075330607) (lf 8316450967156756) (lf 17075330607) (lf 17075330607))) (node (node (lf 7259959083209862) (lf 200045) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16544279) (lf 7472303592996904) (lf 16544279) (lf 16544279)) (node (lf 6165082517612825622) (lf 15349719267364) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 125557) (lf 6626366559638566) (lf 125557) (lf 125557))) (node (node (lf 25677346447) (lf 17068648362030) (lf 25677346447) (lf 25677346447)) (node (lf 16539167) (lf 17065815621678) (lf 16539167) (lf 16539167)) (node (lf 49759) (lf 27938283528) (lf 49759) (lf 49759)) (node (lf 32831035) (lf 17620147937322) (lf 32831035) (lf 32831035))) (node (node (lf 87595) (lf 17483252431956) (lf 87595) (lf 87595)) (node (lf 14114132549) (lf 14595931543610) (lf 14114132549) (lf 14114132549)) (node (lf 6489413298764681256) (lf 12938067865612) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 34560402113) (lf 17623371272242) (lf 34560402113) (lf 34560402113)))) (node (node (node (lf 43851399) (lf 209221) (lf 43851399) (lf 43851399)) (node (lf 32527967890) (lf 14177443814430) (lf 32527967890) (lf 32527967890)) (node (lf 13040393801) (lf 14596203128910) (lf 13040393801) (lf 13040393801)) (node (lf 34288293583) (lf 6274522567693348) (lf 34288293583) (lf 34288293583))) (node (node (lf 7400970914441363) (lf 215971) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 10985779033827368) (lf 17339889270824) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 25473621) (lf 31197024304) (lf 25473621) (lf 25473621)) (node (lf 33484564149) (lf 7331290957248550) (lf 33484564149) (lf 33484564149))) (node (node (lf 24337795717) (lf 28505319482) (lf 24337795717) (lf 24337795717)) (node (lf 17071665) (lf 7050092735397940) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 14319173532680) (lf 124647) (lf 124647)) (node (lf 13378666925963324) (lf 25248690224) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 16012837) (lf 6344753068134430) (lf 16012837) (lf 16012837)) (node (lf 15971964261060) (lf 34124382266) (lf 15971964261060) (lf 15971964261060)) (node (lf 33481396905) (lf 17617724144652) (lf 33481396905) (lf 33481396905)) (node (lf 201993) (lf 14319978842168) (lf 201993) (lf 201993)))) (node (node (node (lf 53287563) (lf 218447) (lf 53287563) (lf 53287563)) (node (lf 7664323093) (lf 8953344424468510) (lf 7664323093) (lf 7664323093)) (node (lf 63283917) (lf 8954176305952852) (lf 63283917) (lf 63283917)) (node (lf 15195755089) (lf 16239836553252) (lf 15195755089) (lf 15195755089))) (node (node (lf 15895) (lf 217471) (lf 15895) (lf 15895)) (node (lf 32799291) (lf 14042147091502) (lf 32799291) (lf 32799291)) (node (lf 63059) (lf 34415147068) (lf 63059) (lf 63059)) (node (lf 8742593090398388) (lf 14316489170986) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 23398010502) (lf 26222837824) (lf 23398010502) (lf 23398010502)) (node (lf 10353936901) (lf 14180396604468) (lf 10353936901) (lf 10353936901)) (node (lf 62247653) (lf 5992632050796556) (lf 62247653) (lf 62247653)) (node (lf 9024618900871356) (lf 15968447265840) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 10562741395805196) (lf 8456227726056478) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 5984586550283113540) (lf 7473131447949376) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62772939) (lf 8316450161850382) (lf 62772939) (lf 62772939)) (node (lf 218397) (lf 8317006091683900) (lf 218397) (lf 218397))))) (node (node (node (node (lf 75399) (lf 203057) (lf 8177094309748804) (lf 75399)) (node (lf 32123999887) (lf 21231596574) (lf 32123999887) (lf 32123999887)) (node (lf 8317833031813260) (lf 8742242753765440) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34019330765) (lf 16237689069588) (lf 34019330765) (lf 34019330765))) (node (node (lf 41754251) (lf 211297) (lf 41754251) (lf 41754251)) (node (lf 32930876053) (lf 13216704918568) (lf 32930876053) (lf 32930876053)) (node (lf 8600134121530516) (lf 28356669452) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17624595028200) (lf 17617461999652) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 41760403) (lf 22573764643) (lf 41760403) (lf 41760403)) (node (lf 17071663) (lf 8950597792862254) (lf 17071663) (lf 17071663)) (node (lf 32817757) (lf 12941557517320) (lf 32817757) (lf 32817757)) (node (lf 13237654558650424) (lf 7331291494119466) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 14107824677) (lf 17344739735628) (lf 14107824677) (lf 14107824677)) (node (lf 19172871) (lf 14594320924730) (lf 19172871) (lf 19172871)) (node (lf 64868007) (lf 18805186572) (lf 64868007) (lf 64868007)) (node (lf 9024756340341950) (lf 34406428722) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 43326085) (lf 219451) (lf 43326085) (lf 43326085)) (node (lf 29647401) (lf 7472852006637598) (lf 29647401) (lf 29647401)) (node (lf 32132931271) (lf 8883531072729160) (lf 32132931271) (lf 32132931271)) (node (lf 14925209135) (lf 8389843368857620) (lf 14925209135) (lf 14925209135))) (node (node (lf 54598796) (lf 211313) (lf 54598796) (lf 54598796)) (node (lf 10915272581997606) (lf 8950047231737896) (lf 10915272581997606) (lf 10915272581997606)) (node (lf 126681) (lf 29975142442) (lf 126681) (lf 126681)) (node (lf 16808995429) (lf 12941557522470) (lf 16808995429) (lf 16808995429))) (node (node (lf 15281266961550) (lf 13426114986036) (lf 15281266961550) (lf 15281266961550)) (node (lf 25954180767) (lf 8953896327770158) (lf 25954180767) (lf 25954180767)) (node (lf 114383) (lf 14317562913800) (lf 114383) (lf 114383)) (node (lf 66976507) (lf 8601227433662506) (lf 66976507) (lf 66976507))) (node (node (lf 7931188747) (lf 33337176160) (lf 7931188747) (lf 7931188747)) (node (lf 14116229641) (lf 27674057786) (lf 14116229641) (lf 14116229641)) (node (lf 33481412297) (lf 34396467212) (lf 33481412297) (lf 33481412297)) (node (lf 17695063007424) (lf 17624981891122) (lf 17695063007424) (lf 17695063007424)))) (node (node (node (lf 13628775931015) (lf 214345) (lf 13628775931015) (lf 13628775931015)) (node (lf 7664330277) (lf 8951007962242078) (lf 7664330277) (lf 7664330277)) (node (lf 15187876425) (lf 17344989544526) (lf 15187876425) (lf 15187876425)) (node (lf 34288291503) (lf 7330053738222628) (lf 34288291503) (lf 34288291503))) (node (node (lf 22309397) (lf 201607) (lf 22309397) (lf 22309397)) (node (lf 5660817894048293914) (lf 8883526777761832) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31769177) (lf 12943174170674) (lf 31769177) (lf 31769177)) (node (lf 34022484709) (lf 17617462523942) (lf 34022484709) (lf 34022484709))) (node (node (lf 30648914085) (lf 33874049082) (lf 30648914085) (lf 30648914085)) (node (lf 11263474171670576) (lf 13218323922996) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124611) (lf 34411153416) (lf 124611) (lf 124611)) (node (lf 34023004861) (lf 31703724080) (lf 34023004861) (lf 34023004861))) (node (node (lf 28604971) (lf 7259546749259806) (lf 28604971) (lf 28604971)) (node (lf 20747787) (lf 17350626701370) (lf 20747787) (lf 20747787)) (node (lf 8741766846058664) (lf 17623361310732) (lf 8741766846058664) (lf 8741766846058664)) (node (lf 197903) (lf 16386939738168) (lf 197903) (lf 197903)))) (node (node (node (lf 53302923) (lf 214357) (lf 53302923) (lf 53302923)) (node (lf 15719492133) (lf 11979752758312) (lf 15719492133) (lf 15719492133)) (node (lf 42515) (lf 17350626701408) (lf 42515) (lf 42515)) (node (lf 15195230769) (lf 6626916047021092) (lf 15195230769) (lf 15195230769))) (node (node (lf 77447) (lf 13423693290526) (lf 77447) (lf 77447)) (node (lf 32801341) (lf 16516057691182) (lf 32801341) (lf 32801341)) (node (lf 114397) (lf 18803070984) (lf 114397) (lf 114397)) (node (lf 33354359) (lf 16790399770666) (lf 33354359) (lf 33354359))) (node (node (lf 30915776134) (lf 17068653080640) (lf 30915776134) (lf 30915776134)) (node (lf 5840189336935760900) (lf 8458842018981940) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 6625950753114124) (lf 64346853) (lf 64346853)) (node (lf 9024618093459644) (lf 16244131530800) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 14911036971) (lf 12390727444510) (lf 14911036971) (lf 14911036971)) (node (lf 5984586549879670796) (lf 8880506341988416) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 8812479994762410) (lf 11289871009812) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 215327) (lf 8317830725410876) (lf 215327) (lf 215327))))) (node (node (node (node (lf 99987) (lf 214325) (lf 8389851421921360) (lf 99987)) (node (lf 32128196239) (lf 17475986551838) (lf 32128196239) (lf 32128196239)) (node (lf 106063) (lf 8953898743689280) (lf 106063) (lf 106063)) (node (lf 17349582640332) (lf 6626913899537428) (lf 17349582640332) (lf 17349582640332))) (node (node (lf 45948551) (lf 218465) (lf 45948551) (lf 45948551)) (node (lf 16791892478100) (lf 22573773864) (lf 16791892478100) (lf 16791892478100)) (node (lf 45639) (lf 12938342332430) (lf 45639) (lf 45639)) (node (lf 17624594501840) (lf 8317827504185380) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 31253) (lf 17480963652648) (lf 31253) (lf 31253)) (node (lf 17062723119) (lf 8739903875619886) (lf 17062723119) (lf 17062723119)) (node (lf 47701) (lf 22831715336) (lf 47701) (lf 47701)) (node (lf 9024343486091480) (lf 8597928898754602) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 14105727497) (lf 16520374444110) (lf 14105727497) (lf 14105727497)) (node (lf 54366919) (lf 17343110479930) (lf 54366919) (lf 54366919)) (node (lf 15194180169) (lf 14312462639116) (lf 15194180169) (lf 15194180169)) (node (lf 34560932601) (lf 8386823738390578) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 51726981) (lf 213313) (lf 51726981) (lf 51726981)) (node (lf 91699) (lf 8950595645378590) (lf 91699) (lf 91699)) (node (lf 7825252091006094) (lf 8458845240207436) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819947) (lf 17624168717332) (lf 34288819947) (lf 34288819947))) (node (node (lf 13380115) (lf 218023) (lf 13380115) (lf 13380115)) (node (lf 14969385) (lf 14041347037224) (lf 14969385) (lf 14969385)) (node (lf 108183) (lf 29977240624) (lf 108183) (lf 108183)) (node (lf 16271059509) (lf 16240104988710) (lf 16271059509) (lf 16271059509))) (node (node (lf 25461279) (lf 14592710313524) (lf 25461279) (lf 25461279)) (node (lf 25819962526) (lf 14042952397876) (lf 25819962526) (lf 25819962526)) (node (lf 12391577405141072) (lf 67137544) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 66975467) (lf 23905461296) (lf 66975467) (lf 66975467))) (node (node (lf 61430955) (lf 34142485600) (lf 61430955) (lf 61430955)) (node (lf 31327621829) (lf 28479367226) (lf 31327621829) (lf 31327621829)) (node (lf 32407669449) (lf 8175712404011020) (lf 32407669449) (lf 32407669449)) (node (lf 201607) (lf 15968178829368) (lf 201607) (lf 201607)))) (node (node (node (lf 18151616025092) (lf 215373) (lf 18151616025092) (lf 18151616025092)) (node (lf 8201201173) (lf 8881051534403614) (lf 8201201173) (lf 8201201173)) (node (lf 28105874121) (lf 17070915895380) (lf 28105874121) (lf 28105874121)) (node (lf 8460704723606702) (lf 17615046071332) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 28635900563) (lf 215421) (lf 28635900563) (lf 28635900563)) (node (lf 17070651) (lf 6767792317556782) (lf 17070651) (lf 17070651)) (node (lf 111317) (lf 31197024312) (lf 111317) (lf 111317)) (node (lf 33484556981) (lf 17620146888742) (lf 33484556981) (lf 33484556981))) (node (node (lf 85543) (lf 14182002491427) (lf 85543) (lf 85543)) (node (lf 67207870) (lf 8950048842350644) (lf 67207870) (lf 67207870)) (node (lf 30724709) (lf 16795500060680) (lf 30724709) (lf 30724709)) (node (lf 34560400093) (lf 13081949796400) (lf 34560400093) (lf 34560400093))) (node (node (lf 28598821) (lf 8737290388000798) (lf 28598821) (lf 28598821)) (node (lf 61710027) (lf 7261750335934528) (lf 61710027) (lf 61710027)) (node (lf 29153899) (lf 17624971929612) (lf 29153899) (lf 29153899)) (node (lf 212243) (lf 6909218880781372) (lf 212243) (lf 212243)))) (node (node (node (lf 39437) (lf 210263) (lf 39437) (lf 39437)) (node (lf 5552520258781471764) (lf 8737704047041576) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 108179) (lf 8953905186140272) (lf 108179) (lf 108179)) (node (lf 12955629020815408) (lf 12941289091108) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 56700052) (lf 13215363530782) (lf 56700052) (lf 56700052)) (node (lf 64061) (lf 7050091930091566) (lf 64061) (lf 64061)) (node (lf 113307) (lf 12938336279560) (lf 113307) (lf 113307)) (node (lf 66974455) (lf 7330604299346986) (lf 66974455) (lf 66974455))) (node (node (lf 5513169417) (lf 14183106911304) (lf 5513169417) (lf 5513169417)) (node (lf 30791799493) (lf 16516863017012) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 8596275604768780) (lf 64342693) (lf 64342693)) (node (lf 13449173914926142) (lf 34414305328) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 14911036943) (lf 7260371382986782) (lf 14911036943) (lf 14911036943)) (node (lf 27567950477) (lf 8458431312731200) (lf 27567950477) (lf 27567950477)) (node (lf 16806894157) (lf 8314801699702804) (lf 16806894157) (lf 16806894157)) (node (lf 199973) (lf 8319479992864828) (lf 199973) (lf 199973))))) (node (node (node (node (lf 5509637) (lf 214327) (lf 17624996046952) (lf 5509637)) (node (lf 16380782791822) (lf 7472302250819614) (lf 16380782791822) (lf 16380782791822)) (node (lf 14918915655) (lf 14595397822536) (lf 14918915655) (lf 14918915655)) (node (lf 15195756111) (lf 12939141607444) (lf 15195756111) (lf 15195756111))) (node (node (lf 54353551) (lf 201065) (lf 54353551) (lf 54353551)) (node (lf 14968359) (lf 17477328729128) (lf 14968359) (lf 14968359)) (node (lf 61011) (lf 28362956836) (lf 61011) (lf 61011)) (node (lf 64349875) (lf 8601226628356132) (lf 64349875) (lf 64349875))) (node (node (lf 81439) (lf 13770113454126) (lf 81439) (lf 81439)) (node (lf 33324603) (lf 8740316192483374) (lf 33324603) (lf 33324603)) (node (lf 58043085) (lf 16240641856520) (lf 58043085) (lf 58043085)) (node (lf 17625670865112) (lf 17617732009002) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 31182900388) (lf 28505325652) (lf 31182900388) (lf 31182900388)) (node (lf 8106588688450694) (lf 26868748346) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267907625) (lf 16786373238796) (lf 16267907625) (lf 16267907625)) (node (lf 34560930497) (lf 8598067411450930) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 10228231) (lf 222127) (lf 10228231) (lf 10228231)) (node (lf 32662447763) (lf 8739764289181726) (lf 32662447763) (lf 32662447763)) (node (lf 107089) (lf 16520084242508) (lf 107089) (lf 107089)) (node (lf 32409243311) (lf 6626091413294116) (lf 32409243311) (lf 32409243311))) (node (node (lf 47000211) (lf 203659) (lf 47000211) (lf 47000211)) (node (lf 31748649) (lf 8740315387177000) (lf 31748649) (lf 31748649)) (node (lf 102039) (lf 28369254448) (lf 102039) (lf 102039)) (node (lf 6705586425683814452) (lf 12941557526566) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 20003) (lf 26222821434) (lf 20003) (lf 20003)) (node (lf 34141461662) (lf 16516862997556) (lf 34141461662) (lf 34141461662)) (node (lf 120549) (lf 15968178829320) (lf 120549) (lf 120549)) (node (lf 13378667733375036) (lf 16241715602480) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 12867109) (lf 17350645315704) (lf 12867109) (lf 12867109)) (node (lf 14871377054916) (lf 17483234322490) (lf 14871377054916) (lf 14871377054916)) (node (lf 31332864681) (lf 17617455708172) (lf 31332864681) (lf 31332864681)) (node (lf 208131) (lf 34409052216) (lf 208131) (lf 208131)))) (node (node (node (lf 19668491) (lf 210255) (lf 19668491) (lf 19668491)) (node (lf 15717393941) (lf 17338547093534) (lf 15717393941) (lf 15717393941)) (node (lf 54894281) (lf 8882982927523924) (lf 54894281) (lf 54894281)) (node (lf 123505) (lf 13078728564772) (lf 123505) (lf 123505))) (node (node (lf 28635900549) (lf 210303) (lf 28635900549) (lf 28635900549)) (node (lf 16021045) (lf 12392884889646) (lf 16021045) (lf 16021045)) (node (lf 47699) (lf 16246165788732) (lf 47699) (lf 47699)) (node (lf 34021419701) (lf 22831718442) (lf 34021419701) (lf 34021419701))) (node (node (lf 5299825134215644166) (lf 14594320926272) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 8739492364062772) (lf 102083) (lf 102083)) (node (lf 28625477) (lf 10189285632012) (lf 28625477) (lf 28625477)) (node (lf 34021431997) (lf 16243057784880) (lf 34021431997) (lf 34021431997))) (node (node (lf 16009741) (lf 11978410581022) (lf 16009741) (lf 16009741)) (node (lf 14649955853) (lf 8739493974675520) (lf 14649955853) (lf 14649955853)) (node (lf 65919723) (lf 17615040304142) (lf 65919723) (lf 65919723)) (node (lf 211229) (lf 8598068753628220) (lf 211229) (lf 211229)))) (node (node (node (lf 73231) (lf 218455) (lf 73231) (lf 73231)) (node (lf 25414690453) (lf 6767791512250408) (lf 25414690453) (lf 25414690453)) (node (lf 6128138514200037396) (lf 28374507528) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32409246417) (lf 16239836557348) (lf 32409246417) (lf 32409246417))) (node (node (lf 110740) (lf 14182426123294) (lf 110740) (lf 110740)) (node (lf 66158781) (lf 13217518616622) (lf 66158781) (lf 66158781)) (node (lf 108187) (lf 22024308744) (lf 108187) (lf 108187)) (node (lf 17488097961190) (lf 12942094397482) (lf 17488097961190) (lf 17488097961190))) (node (node (lf 14105727527) (lf 17069324955720) (lf 14105727527) (lf 14105727527)) (node (lf 8036632798268098) (lf 8742241143152692) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27577895) (lf 11701116228620) (lf 27577895) (lf 27577895)) (node (lf 34560931519) (lf 34421659696) (lf 34560931519) (lf 34560931519))) (node (node (lf 14910508559) (lf 8738115021727774) (lf 14910508559) (lf 14910508559)) (node (lf 31867642573) (lf 8458843629594688) (lf 31867642573) (lf 31867642573)) (node (lf 32823885) (lf 6274520420209684) (lf 32823885) (lf 32823885)) (node (lf 207143) (lf 8601229849581628) (lf 207143) (lf 207143)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87bc13a21b61eb2388a3e24761e7238891d878c6e224561df22d87a220661db2b38c25875c79220961d30388155873c8e2245512f44c912d681cbba33d9a05872ca6219a8c863c960b72daa0b53dccb062b38f71871cc923278aa1870cd8e36b8aa186dcf3a37b8a623618d9e397a1b586fce4e16d8e8186ec4727c861b73c6a1b331b8c7a2a861af088811e094504741f904586ac9b22e08e3d869e16243661a3447a19f47091bd866cb8234b61972918c1a3b561932958de61958ee9863cde6189a169862c72e1e2618746a91a5860d1ae85b890185fd0de3a0918e46b617b11c84ed85dd0da46a909985cc9ba848616f46390dd85aca563929aaa3baa167469a16346a91c5848c1da07c60eb2c18f19826e09a46960b737b8a622d48aa239b8c6e3c6606f2388daa82c8aa1815cd863678aa13f9d1323f94fc346a8fc16acd12e44c91956abd1c241a5aab3928e816a9d1c23ef5aa326a8e356a4c2220955a8f28f86e22465a670328ff31048cb52c8c0a63fc919a3e14b1f2c88b1e2614f6f2c88f6d697c05a03e5a4f25f877d68ecace2e55a232b48b95681cace30a404b0129a4d63fcb1263f59f33af8ade30c59e70368a0d640c9ba07d58ff02382dd45ec98207d51772ba8dc5022c08a261450f05f850e83b515326c8b8e38e514f283a0521fb80f9422d11a422514303e913f1fc8812283501b1cc87891b6c73600c41a31ad88f61b6404b0129a060ea837e0eb81a13edc9a62614f7701a89120704f7333d8b993dbc09a0b64f6b01aa0b5390cd3e1214e3310982dd360c26a59e4d7f38c895e3904d7b45f914134ccb1a023a06d30dca961234c032918ed12eacf6a0014b432f4836d2aec40e02383722a282dd012da4e0128ae66a9838a68e8a7e0ee99e62a9c0ca0dd404b693804a69e83b20e083b6068d9e668e9aa605bc0ca843404b6938ede67c816e00d804a01482aa6799a922a99aa60e281a268e4aa72038c35068c4fa6979a66032836a14e853e6a3840a688416f3b799f26938d7e6a983ba0e299e668e805e03282aa03e87b613e9a5e1459aae6a98aba69980ca2a982e283a9a4e05b83762ea8bd26aaa0560da83d22d08d3211a901a4078f6e3dc914e4508c0214f8d620684d3334c8aba1a085fe39d857a35e4b4313e9a5e6998aa60b89a4e45d8f6e406913e11a853e15e81a32d09a2105bc7b634c9aa62ae80ca2a982e283a9a4e0dd8baa2f4a0560da83d205b846a1a085fe39d8d82300917a45f915105bc16e4068f6e3ed81a135fcede67ca0ea84899e601782aa14584fa6ab9a5e8598c361ed880e6a48f768584c373b799f201782aa1459aae85998fe64080fa30d8ec63a7a05130dc5166ab84fa6978d326998aa60b8a0ea6938c3630c8bba6aa9ab26a883462ab8e0635f8b4245d919e44f5ab33439ab1849e12611a616723c88f66a4870f1ae880e1c361631ad8ac223d86dd848cede08a99f13b7c06614482a92a9da4e2a982a2003805e67983860eea12268e4aa783d9a921ada0ea6938aa62b98aee6a99aae0ee838a0ed99e668e9a7a017a152032851213e99f269780fa23d80521ed8f761b74ecf3b389ea3b7615f1ae870d856c09a26161572c18b99421cbc60a88fbb00383753ddc16e4218f763ee81a1854c05e0a6614f02382d5847c2ce0b4801a847614b00682d9851d19a3fc614301b8af20a9613f2c18e262e54ffb3dc8ff984ec05e0aa60eb83a9a5e84e9a653fad1563fa613b12584a212999f26aba137019a1332bb82a9219c6be02488662c5873d84bcbbe2f08a0d83ae0ea67c849684ac17e12061273fc919a40560eb125a0e9848e10e6a9611f2a28371846c6ba01b8af21c161173c28f61844c6ba01b8af21c2610f2f18375842c9ae07e610728f8815840c01a0dc482b20a89e620760ff1ea882183ec9b61e260f701b8af20a860f32f680de0dd60ef34f848d83ada6612884d66979aae839caee34f848e838c0120aa51373dc913629d4b430cd85166a89aae3348aae2bd8b4130bcc2e29f8c353f5d1c23f560df2c18b91836cad62e460d72b88ec9834c07e2bf82bd833c3460ce8ada2e460cb34f8ad237060c70358bc60de60c3462918e41c50a345b90a182fd3e64ff8b324fe4ba73468ba32e98a7a2e86087297a0851dcc41282e476b1dc876a26160bb2f48cad1e3c22200c47831e3895a1e060b71ae89122ba870d82ccbce2f28a0d82bc9b607d60ab26d81f9829d1222d3d1aa4364b4b2d38a722d260a3437918e3f1609f3f0a09b46a9121825c7961f460931ec8879433ca622618f0e2834f833e090cd823c1ba07d608b297872e1e888ae21b60871cb8875820c7a2205607f6859a460c19a5132dcbd20de4cb332d8a8a32c607b26e81f981dcfe644c91d107fc21216f859d07ac1fe25881e981cc0da0dd606f10a82dd81acad22e460673038c1e2a8606315a860e817c472158605b11c85aa13b60576aa9aa63329a4d814c0c60338a0d813ca7e812c0660aa604705f8489) (ReplayFast.packedGroup 6 0x25e8e3981bc79203887d1816c7a221b51c331386523bc51ab1f98a0d467cb8e1e0519b0a4828e857518f1bda1cd462c066248517f294a1d5207ca4e207516f362a06d456cf3a8dc515726ea375452e3168c7513b26da35d44ccde68ba511b3cea0b5445c56a8165113138a1ad443ca5e88749173d1891541fc30a8344ef726ba08d0afc27e0af46d71ad86d51b7c6b61b748532948851240c8da24048fb23688f9241c8da2414a6f2938a6d3baca563ba424b29682493bbca563bb4ee72958ee5216ca563bd48572948859213ca52213428b294885509ec27a0a2506341f906143fd13243f4fb344c8fb13f3d1323f34f8f45f8f8d420d19e4204fef4678fed42cd16e42c5093463909105dd18e05d50fb463918940bd18e40b50f746a90f53dfd1aa3df50ab46a90a940ad1aa40a506747090f9414d1c2414500f470900d1cad0661ca510b4199159441d06645250d341990d1423d0664234fab4468fa93e5d11a3e5504b45590492ead19a2ea4f9f4668f9d29dd13a29d49db44589d9440d10e27650ff44489d943ed10627650f744289d9253d0fa25350f3440894d424d0f62534fb343f894d3ebd0f2253472b424872905dcfb205d4f7f3eb8175001cf7e0016233293a2318eec36e2a5836a8edc02612361e32698a3e87863b307682553bcca563bc46ef29086ed83aca6283a63af26da1216a4ca666a460e7142a0e51dccb1a1dc6093297a0911bfc6ba1bf470b1ae8709352c8ea352418f23b818d249c8e2249491b2388919248c8e224847031ae87011c1c6ba1c1486f297886d1cfc6be1cf4873297887121aca5e21a4877297887521eca5e21e4f2b2988f293c6ca623c64f232988f21097ca6609742532998251095ca660954f1f2988f1d3c9ca623c962c7397a2c587dcdf687d62cf07581ed886ce3635fa2ce37aa2198cfc4528cf63ab39b8e6a31ea0b68708d7d098ca6609863a738d8d7e3b48df22dda3498e8c72e22f87891f3c7961f3639f1e888218e6e18200c425b29982598e5c8ca1df63932a38b951bbc8e236d86ed83acdfa83a638f36d8d9286c638b301a26586bc4d61399ced860ca6686b50e735ca181437c1da82a48ff26488da28e8bee1b2a38a23f90e6437913246391b642b8e8608c87e18e2ca3a08b822a3a187e246d90b744c90b5860c8da28e85ea86063878bb91b58e0cc3a33a637f2b68b99860ce82067a1818dec2b2767637737ba37338d8e3e363a0b585de1761d8636f8a38e158dac11e8d9c12a00c63631e0877e2b48b0e2e5635f23481ee8d6c97e1e262473778e4a28e85ea359a2b23a051a74618e09436cdde39289963588e1246191aa43691a68916357830869d8d4c8a633b634f06481f18d2ce663988aa18d1c9ee2828ed9427d18e4276343304a3413f4d07e3f463433018aa18b6ce5e19aa2d98cfc2b2756633b3658dba86c6337386918246fd1c229591be3ba63336ac8e198cbcda638d61633948a5618f8de63ba505785890558cace5218fa2418c9cda635f632304d8165875ccea2138be2875631f2988c823c68f2225e866e04fa21d87bca661cb88be87b631b15f8de23864dbf26b8dbd8c5ca66320813a3c6897a887631303d80318c3c8da23f47671c58765884c9aa884630b3cba30737b8e358c0c6ca1d8623f149a2fa14a4f7b001911a3de4dbf36fa23d247c8e2290891d8bfc8d205962fb01982a18bdc9b605a816603080fa018805a1dfa2f325f81ed8bbd13243950bf47090bd8b9ca56377a2e58bac6528af62e73138cee3bca19e45762e337b8f2e86d8e2e87da0b58b6ca628b66213238a2118b7c8da265819e35b8a2e24061e3238a1e16a3c8e26a362db3cc8c863c8516b45b91698b5c9622608e358b4ca463068ec98b3cdf22d48e2d245cb6a3048d1d1bbc6ee24562cb0329b1d8b1ca623cb8dee3c76213368a21188fc8e2290a23d81fc1da07e5d6b75a833281f62c32918ed58afc2b215962bb22ea085404d16e40462b7238a23d8acce128a9e2a646941bf8a38e1106bc1be06b80318abc7a228362ab3648aa18a9d1aa46162a33938d668a7c5c23a0629b2368d62240629704b81658a4c0fe874628f2d391858a2cf4e1ac6287377a1698a0c56289fc59e89ed03a89dd1aa4156273392a19140dd1c240d4c93324a26589be19e460626b1c590ef47090ee253626737d8dfa2a8491f26b891d41ed07e41e626347390cb45b90c9897cc1a896c8ce208625736f8a423b4605f3788572817625317c86b1893c996891624b3128ce9891ca3a2368d623a0822e240624311c81fd88fc1ba247623b268a2372cc8e1988cc99a2298a6d88bc13a822622b2c48b99889e05200c62233988ed1887c8c221d621b2da8aa23018e663b262172b6829d6a9daa646f481f236898e29b88fe21f86c62076213290891d883c13e822620b0698031881ca0a3b4503f463903d880cdf237a8aa16abdaae46f61ff29886663c78a0a09561fb39b8e6a2a861f723a8e6a35261f32b38b99)) (q (ReplayFast.packedGroup 6 0x3b5a0d23b466f3269a5999bbc9d221366eb0978a0625f88799b9c8d22e287899b8c8d284666df1ec80316a3c9a66a366db26987899b5ca8a2e4638b194a3898fac05a01889198e2cc621c587968fa88591e3e68e1e360d3397a38a83466d30d49dc19b3cace0cf478f8da81e79a3825e09681e61e366cb8998f259b1c12204b80319b0c05e97466bf3938e819aec80e05a66b787e8c933c78c923c863d71b28a1682590aa8f5509b1c5a1761d8909a42a822a82566b339491bd9abca0220566ab258897e1e166a72058a028b466a31cea69f04c886d9a6c3ae7264dcf2a58dcd9a5c5ba7c965ab377a5c9411e162411a5a99a4e16252c668f08781e2095668b12c85619a1cbfe99d66832348169063c21e063667f08585c2393a27d99ec63a073a62e08590423f9824999dce128a98e8d13bc4ee24066738b7819e13bc5be11c84ed99bcb4699ac0a6999cf9645163ff234a3fd998e32a415a161997c21e283665b1e58289991c13609648ff22788fd89fc47218ea27e98b5c639919c61995c65e994c136097650f9438e19993cc3a3c6664b197825d89aca5289a636f265a36e240664708b9ff58e0cbe28e066433938bee3a1663f052825998bc1ce98b663b1c58fb198dca9630a663311c863a1709f2195ae56a092662f18ea05d98aca1e968662743f91b578fc6360d49e3d988c36a0dd841e39b8f2940cc90213bd03213b661f7c083aa751661b1078369985cbfe3a166131e590fd983cb8a2348781968cd66968660b3598d625b665ff97fa60e9829dc20ef9af5983c37e0ea83a66c0660b0e383926c865ff97f9cba6b4839a72265ff97f9ace0ec9c95981c37e0eb83a678966030e383967af65ff0e183826b765fb97d863e19593bd8b9cb328b965f71938636194942d97cc06a85765ef04f81658efc7168ef65eb3bca1a38688a6d979cb0e2c28985977e5de21b65e32858901977c42e21a65772b4a575976c38e0e99de1975cde646fd1be29b65d32b982a9973ca66298867d972ca1691a65c735b8a2691a65c31b2a30d96fe3866aa65bb384a5b76ac8a6d96cc00e0dc65af1b2a529411d04647550338bb903196ac63e817617b170a17989be26e85865a7867a161968e2b28a8659f11c863e379a32a89e8561966c72e22e8789965cc863c96083306a081964ce4a192a31e8598ee98ddcc828dd658f3218f2146fd1be447658b2918c1a20565879228855960cd62384477b26c8b821de63ab37b8f1e8ea8f2595fcb120b7657b233815d2aec0d62ae65772b38ecd95cc14a21e656f39290e595ae452215656739486463ba65630328371957c6c2283655b3d4a1a9955cc8221a65532c1a1f9912c646912654f87e8f19952c0d60dc472b2d98b7e2a840071ca8005951c2c20ce65431988f1d8c1cf3e8c1629f393a29d1b9cb7e1b9877994fcb8e38f4c9b0c49ea9323cc9a3238aa194ee1e68738eca06da5372b8870594cc73e261652f4688e7994aca26825a3e623e652723ea5238a38e09947ce4e419651b424a51707181f9944ce0a943cfb2465650b2a38dc5941c59e940d06246e4d3b34e8dc593fc57238464fb25e878993dcb0e81a64f31cb886993bca3e87a891a35386c687564eb27487d982ec41e82e638b304a389939c796419517b2579179938cc1a2338d2d937c0621c064db2818821935cb868c964d3018a4cf2ba8709932c9ba05164c71c5a0b5930c9ba2e18e3d8f6ca16263889a1b2a3d992fc13200c64bb2e18d7d886c70a2b88821051cf468864143050814600c64b72cfa319820c8b282064b33ce8dee38f515b37b915992bcf2e397a4ab37b8f19929c19207a62f3256a2f1928cde68f1649f03f8855926cb7a2a864972bca15d832c5228328535924c9b63d1a1aa923c98207e648b4329129921c88682d64831b1878591fc77e91ec6c68c364772ee8c2991cc6c6353a1cd91bd0ca4738ef191ac1be24064670188705918e38639e6263213a2623b9645f2808825916c7da42c8fc9915ce4a90fcdde90f64534328fe1913e34a283644b3138eed911ce4a3b964432528e1190fcc4a3b9643b81987a620564372748ee590cc6f21df642f471a1868c7642b392a4273778ee5908c8da1e287821c486c63eb8b4e23e641f2a38dc1906ce52905cdde3ba64131cb886d903e34a3b4640b1ea8819901c71621464032b78c258ffcb8a05a81661e080628fec0c203e63f701880f98fce0a623e63ef26c8b8e8e863eb898884d8f9d0b243863e340da05d3deca1635b8f798f7c66a8b163db8c38b4e8f5d12229b617728986ca85da30d8f4c84e33aa3cf3e091718a4c8528a487d98f2cdde8f1ce4a3ba63c32818879823c9b22e3a08e1e163bf42491ca21663771e88869375cc522154dcb3758a8237263732858d623deca6e8298901063c1e20634a773de8a758d7cad61c1631f28e8e4e1738e818c5c0ca03e61d78758e098bacbd20dd621f01b8af20aa61d7250876186bce5e3c660d38e38f1982dc796213608f) (ReplayFast.packedGroup 6 0x7bde936a4f8a8689b81ea0d2a942a53a94a3cd8a9a2a4a81e32a826a4d492464db8c4e1129ef5a53c26a9e4e7924d4681f89b8a86a07834a07a8edea528f36a50a93e0d1a9361b086be109842221e826a4d4a7924d4936e4a4932a1718c4a7fc694b0058a8689482a9a50cede8a2626fa4d80162a48a86008a94289b8f4e89482a6a518b9e0b68911a51c8d2a46626f0088a92a4d82da2a18b96a4fa94200589120a9a2523cd826a4d4935e4bd936e4a4a792268a26e8c6694309a9225a4fc6ba1af89b61e1693b9aaa0a9a4dc23e3d286b226e8f4a1aea7f2005802e00a8226a4d85f207081f1a4dc6c223989762608e363a68ec22836933005802a03ea92f233a589a4ac49ea49e92278283ae76f69230df83967a7691f3f482394c2c9ae24652eb4ba888622692ed4bad30a22392e9962c6ba1b0a589a46c6ba1afa91726d877da44c8c2a41690f1ae86c22918c1a209690b6c79b560e29afda41c6c21afa5551dec6ba1af8779a40c26a48568ff26a891994fc9b294f68fb36989ba8c268f74aa86ca4b047b304987b221b649b3cea4a9918e7f63088bbe3c65a0b2638a6d67dca2a9188901244d9f6682459b2448709165c59a27585953a3cb629264e7f39f89c63a36373267a371986c0d698668dba2d999605b994fa36994e65983a664e594f0e0994da36d986650838e6575997a36a8f60e983c266568f765083b6656470f0188ae21c368f331f8c762a868ef1fda119a3ac26a51168e709a9451a34c00a003814d494d2522a8507f0da836e003a8d109fc27e41f68e30b0809da37c3762a68031653c37e65368db67199860eb994da35c05e9e268d329f82a1a33c97625581f9a32c0ca0da68c72b6a8c301782a1a2fd9760ee99b5a2ecb120b468b7a2d991664a83a664268b7a2d99420ec994da2dc3aa0ef9985a2cc51a38d68af03ba3d7268a3d5a2acf9602868a72a28c29a28cb12a26689f2c682d9a26cd0e68e689709a9425674c26a47c598b66299aa0ca99d1a24cb120b6688f50f86ca50c6857a159451a22d5fe09a93c1a21c26a51368832c682d1a1fc08e0b3687b1969731a1dcb120b5687301e80a1a1bc60a1a9686b26697b1a19c26a4e5686309c93a5a17c65618f9409a16d44a09a9811a0ec07ea0e685718e9731a14cb1a0b5684f334a84b2bd8b45a11c0c205368430238422053683f02083fea0ecb020af683709a9819a0cd39609a9551a0bcf8e407682b563a82709a93b1a08d52e66bc26a4e459472c6a14d157c55e66b99760c59945a07c34a07a8ede1a9681b2cd845215f9e99663c9ba38f595313184ce746455f157998e0c79941157c30e0ca9951156c55e2528559a05c0d61038371a04d08e3e65c2ba049c2a1369cd9a04c4ae12a9be5991c65e991680f0e88e89a02cc623bb68071c5888e214530f4c38031a00c9823c68f1e38ccb1a38c65432a6a38e9508ca59ffc4ce1289cb19fee7fa13384a273867fb73f84b67c467f72ee8c219fcc9aa2908da2873644f291a44d9fbcace2b78e2d9fac99a2238a6d9f9c17a03480319f8c99a2878a6d912ce5291267df85895d1385cde22cf8e159f6c896312a7d63b989322508a6e922884d9f5d1ce47490ca44b884e24b8a6d9f4c9ae06d81ed9f3c99a22991bd9f2db2272e83c67af67c72f1a7c32b98c299efcb362cc956173ec05e03e5c8715f82b27615a0b9ef9cfa721830268267bf9ef82ea0c69a259efda6a0bb9d859eed16a44a67b72908a46857674f2b88aea3b363d7226a3d5685d50e2cc950167dda160c582fe0cb99f5685e74e0c882f2685674f9d399fd9ecdcd60ef9b41728dca27889d120df9eb9728e7b20e083a672867b3732838e77465632f4a5616b9dae67449b6e0ea9eb96b9e7b26cc83a66b967b30ef83b273267af2918c1e3b567ab14da7a705f84919e8c99e228a5b99e7c2f20bf9cb99e6ccf668e679700a801603e67934d78b324bd678f008a2659e2cae60a867879e0a7864be88a24ba6787229889a4c567834d492f622493299dfc26a506677b2bb829d9ddcbd22a967737e0a6c26d4676f1048b417c0de8a7aa84a6128849e7c09c2684d9cd5835ca4236da0d6873459379b9e921649dbd9d2c3529d2676b72a9d3e0e29cd19d9daee74f83ba73467637359af20ee9d419d7e0f22f4a75b81c8a0d9d5c44a77165b796d8e199d4d5be0d496799d3c30a71e674b1109c899d1d6f211c97859c9c21698b863a9c95c8f723a74679f837e73867470e2839672c674300981c1723ddf276e83ae723673f3cd86ad9cee73a9cf9ce61359be19cfc4d21339c359cedf1a70a84e673667379cd9ad60df9b199cdc3920e19cb19ccdafa76e83aa723672f2b9829d9cac05a070672740ea276165672328d80ee08e671f2c28dfd9c6c06a00c67172908c1236d8ec99c4cf223c98dfa87e659b2e2a5999c3ca1a29b670b199878d9c1ca1a2288a6d9c0ca1a2268a6d9bfcde24ff66fb019806e246638f2a48a9a32b60d38e3a0d234966f7))) (q (q (ReplayFast.packedGroup 6 0xa6e6b3f125a60a35b98b1acecdba3658aa1acde0ea2e46527265a5258c0c89e8c061d723e90e22d390a2461a1d5acccb363836b2f43ea441acacd6635895b91b6c6be1b664731b187d5387d0fa4278e1e91c8761ac9cbf61f66b2324e90f5ac7cb8a3486b1b0df9d1d384cde215e8e11ac5cace2e46a2728caa25ac4c4621119649ac3cd623a06b0b11194e9ac1cdfa3ca6b0336e8d968716a2f3938a32a8b6aff1109ea9821c8be8216453222810a092a4529936afb1e590be419893a82d4617185972218c978d185c6161929819abdcc82a936af305a8862055650b29ea509abbdf7a1369d0170adc2a73b9f0612d9c3d8a7e5068a76aeb2a18a9e3716ae79aa81edab8cb1a0d16adf2a48a9e37fa9d9a54ca9e2a686c2a546adb2a18a922e46ad71098879979e5e62e46ad30ce98fe0d265432a486be2a686c29506acf05a815604f88d591ac99691a6acb21e8d0a21b6ac7182a419ab0ca5a0858e4e1ee6abf1db834a925c06e92546ff1bfa11a2b58349aaeccfe3c651034249101aade74e1bf6ab329f8a8a2e54cf32fd8cf1aabc73a00c6aab22fa5edaa9c06697467ab9ea852539cca7e2a08e71aa8c2ce0b480962c740df0378379aa7c7363ed66372a0a635750e0f228347e30e99d411f5c7d627087e1aa6c63a195978daa5c34a0ce8b1281a6a9332f8b36685635f1dba35daa3c9968a66a8b29f8a963716a8729f8a963705f9f3938e4a54f5f937a79f923349f9daa0c45e7bc5c331279c3194bce4e947a52da9fc9562836a1b34faa19a9ecade2b88925947ca5a9476a7726589a260f6a7399f952da9bc7962218c629f58ef176bc2b276b6a6b2f1836da99c8869c36a632d3a29992fc12692f6a5f3d086ada96cbfe1798e7da95caee0a96a5303f8155a93c8c221c6a4b78c9de20e99cad9a1cd669a16a47322813e21c6a430d49de1a8fd1a2867a271a8ec99e2868d6e8fc6a370d49e31a8bea261728352a8b6a3319191bda89ce4ea8969e3a789e51a8be5021686a2b192a419a89c5ca9856a2322197ed1ecc72e1ec64ff378a4fd1eee1862d38a322658d6223e87ba02b63f322686ca8fc8a6da87c6621a96a1b2bb8dc51eec7ba39e4dcf29f8dcda85cb261e26a13198a73da83c5baa82c3521686a072bb8ed9a80e2a638350771158612314869e33b916a41d69ff189860e50b69fb1758d663a0664f314a659376cdda993516393a8e853bad15e458a19e42a8eea93ac9c693a69f742d9171a7cce0a8a98e79a7bcb5a2dca1f9a7adcce97e9dd5a79e9e63598d625a669e75aa8d6e60169e37828e0679769df0dd8a7e0aa69db1af88e626169d7286a231a74ca622388a42397a0518b3c9ae06aa2cda73e6aa466d19a0d2676b9daa9ce0eb837e79769cf7be83967775b3f6cf88f66af69cb29f8a8a2e75cc37ac9cc20f09edda71c95225b81f1a70c1de02768e304b8736a3869bf230a5ed705deb27b188f670546871a186921a2869a7ab46871a19e921a59f611a1c68e1a19e8da5ae96aa4f69bb1e2877e2b5a15da6dce5e3218f323c669b3471a27616740af2368a2643d40ab06e81e9000c0aa00080ad383ce0e24c8e1d947c216947694f265a94da6bc5361488d3e12469ab4848031a69c1de07b69a3397866a3c7699f04fa41322fa411090ca5a1e587161d8909642f90ee0908851a66c5ae118869d06fca321b281bd21dc13e3288875a65ca5686790eea64c9ce90565c3289a5c1385c57e38565ab267a5a99c9c4729c9664328ca64189fc21689f6623035a62188dc99a88d4f7b2678f7985dc99285d51573ce9155a17c626a17613f2b4a13d470cde647066030788251654c4d665465fb0dfa601935cee297e48df3d1a4d505dc8de05d4f7f2378f7da5eca62a5e696f17ca96d682ca16682459b2ba85999e6cb069e66803025a80173ec0ca73e6137147a1351bbc9a61bb698f394861a905698b312a6ee3bb66df21d88721cea6dda61e232229912a45a8cf1a60cdfa37da1fa86c8f213edc8e23ed41bf35881be23e484f223871621362b3377a2b26aa697f1e5a805a5ec8e61af89ba37b8985a5dce529f6697321e88d5a5bcf4a3698ecd792de4a7ba83827f75fa33d486b174fdd3e7e884ca1379cfd7e8df727ff84d27455d3f7e89d3e1309ffda5aca922a18b9ea518b9585fc98e28a8d6285f890180fcd6280f696718286ada58cdee3cf998da57c6621ab695b232a919a55c6ba2a78a8626b891a87381ba371695339c8a0da53cd6267d626f2a48dee3cfa26da52c9ba8c169433948e4a4a76937a4692f9a07e73a711849e6fc654332a887989be5423c65ef73148c4a4955b771ae80161b088e600b802a08f81ea6dda2521ac81c229089ae873822607e8e9a25d8a0d6dddef689b81eaa4d802a2a48a86008823e3cd8f4e2e489b6a4688be232a796055814ea0785f209aa7962a48a9a32993524db92924ca93121718c4a03b9b75a07c6ba005802e2a182aa070833a290a1ce1088eaa1a967a3286a7a1) (ReplayFast.packedGroup 6 0x1b28a36268874207a8192970a17643590e21c487163f590b245a97ea442980e07397d2397823e5c8863a09280fe1d1866e3ca8c3aaf94747328aace81b88791b4c0063cc826602b826a37881ce5f48dbe5fe86ca23689a21d08a5a1b4955207a86fe0649a9e97090d643b87161d197ea230a0211b4cde207389a20998a5a2cfa4b615f918294390361c5a2be5faa9be57f40af0018dbe09986d202b8b29212c57e44c90363ec91821c4aa168c640af0818a5a09a97d218597fa6069722394a16207391c647480ae3f9abcd1b4cb2a26dabf2ad182060018dbe0998a5a09a92ce4b192ca5f497fa603972228d88da265863a0738de2212824a3f68fde3f88b4e42490ca1c481eaae1a0aa064ab42a6e81de240a30e5fa887e00c8d5635a86d21c9872299680b230f8a7611d8f7d212c266ad1826a5c897d228d980e08180fe2128fbeaf8c1ea064a9f705580e2af869cf2cda319212c0fe09989b637881ce0018dbe5fe899623697d2296903643b8712afb9552ae1a0aaad0a9ba5fa887e212aafa055a9ce0388b262fda4eaa7d8ce9afbcde20998b3615fa31a8af919257f916aafb8cf1afcc1d606981edafbc87e22288765fa6b470018dbe08f88d2ad189b625e917a06ca9b9afac1928c36be72fd8ce9af8c5c608e61973978f32865633b3978f3234ea33a3c66bdf038a421452ce5e4526bdb81480f990eca46232a1e21b88d921e08b6690e8729aead0924496983a608f1dae7c44aaea6b6f1c98a75ad5c8a622897a9ab0e27616860d33978f328346a6322397ed33cc45e33c69931b29311166c06a16662d30d1833a2dc82a93eccdde410903e3ec91caa6460d3233a0d28b4510b257a48d400d10a40063532cca3518cdcdde8cd69f301982999d3e0663b64123048a052055652f26da2fe9a0a6e603086d904bc8d28bf816a048812e8c4a2f5949ca428b3807200ca9d2ae3407326d81b601c6513077a8e1908c15605a80fe21f88518ddeb56ad1629b3cc8c8630688ce34961d72e28f61857c2faa0e5a9b1198b36adb48771cb887567de74e8574d3b3cc8e5e8b4497304f8c8a443400709980061e6c26a60540070998a5a001879a2368d622658d3a09a980e0738de225c88b623297ea5ed87162cca51125cc9963588a2a67d97b62cc897167dc9963588a2a26d99f534ec0061e6899628a88da09988ce6a68b2a09a8de234e90d6929a29934ec1ce296a19e43ba2721c4871634e98196a6c006233879a2658d6228a8a5a26d81ce37899f79088b2638281ea4618192a98497338291862d3a1862fca29a08b8e7d1e6c2661e6826a5fe479b001826638099f61e68a3a25c89a202a826a5a7980e35985ea15c8de22fca6751e6c8ca1e659f700182663808a5a233879a28e897226880aa09a969e35985ea15ca2460738de293f981a46091868618e8227390ee1c4871634ee3765fa479b6a381b606e87992cac26625cc26a5ed479b26b8a3e2389a8e1b88d3a06a877e25c86da81487aaae741bf161a245001c266af6826a4b192ca5f497fa06f980e5c88de20738d628758bee26588da28e82062968e4eab0863a94b99f6a7c8fda3eb824a1e68796065819a2ca808600141bfaf6826609a97fa2658d622368a3a29681ce37881be23489b69088b26382a52646086c643b87121df41bf37897fa2658d6223697d25ed86ca06f88fa949857215f90d62c9969e55490ee07a874a0d286fe1479a99af6c26602a826a5a7a67e5c86bd702382d9af4e2ce00c6bcf09287921e580fe90497e98ccca6e2cd8de215fa3318afc1ce193a2bdaf2cae22b7a1cdaf1cd6693f555f15f955daf0c57e5476bbf92d955daeac7160428c528f3605b2248716042aba91b3c6ce29d589330ea4c5610c8b68164643190960d5d8cb322cf95555d0ca8a30957375cd88a622397615cdd736225974160ed83a229888e624583b610889660e6bbb0738249aedcbc681c6bb322697b1869e3ca869aa8daebcbf27ff6bab1908c5295a4dd72f8a90a0e883ba76f46f31c58dd5179c5e61bc6ba71728e85ae8c8ca7bb6b9f23286e2206519b2e2919a983408b0248089ae6d1b644ba231960c99696064b7268a4b5ae5c2160738fd640d9052092856616880fe0ab834e10d6b932338169ae3c122055621b8868819ae2c1fa0d2833a077a57dae1c1b207a6b831fea4dd86fcd6286f6b7f2338829adec7a222d8821addc97e07e46f32fc8e7d01cc6f28faa6fa01c51633f28fd242c91ba45864c7220a4c5aa3ca2aaa36b732248cedadbe3563836b6b28aa1bdad9c7a2abd6b63030816934eca0227aa1e21b88d3a2b78815ad7ca1e96ec99e96e63cf33ba3ce215644324da44145dc91a45da1e5ad6c8d234b6b57260a0a9acbc936acb4e1f2cc89a243e8e1e250a239875c89e8756b33161ab31ad4cb362cc9541ad3c57e55561d728986ca2cca1d5548d5222cd9741ad2c1c682b6b3facfa60a5bd61d7268a1d5452cf324526b473978f32a6d866e3c76b431cb88be)) (q (ReplayFast.packedGroup 6 0xb11c1ea3b78339aa4c8ee23881c1685ca4a28356bbaa49a162cf96b9b10c1ea3b78349b0fc1da8426c3b1e3ac3703d81699c5c216073863a09262ab290a7168aa8ec9b0cc07a9f2c03a0294ff72ac827e1b590823fd5adf9f29add8adc9ae8ad4bd72f583757dedf7a7399f321309f197deec32746849e7de6c3312684aa740669711ca695b0bc5ba0d49de9b0ac47215b9d75b09c56e0ac847275d6c237dcac1f14f9f290a2d0be8678289a85cdf237a8aa2815aa15a3fc9ba38d4dc7374a8fe3716c1b13e8c361238026a776c1702083e20af5be76f984be74067cbb05a7ca0e983aa6dc67cbb059b360efa7c9b05c3c20f183ae6c85adfb059ade6b483ca9f25adf0ed9addb05dcce6ba83b27456c132f5836db03e8f23476c0b2948a1a9395c7371c9faa1339d458afcde215fa2bd0a2c8560a2894290d6c0725f8251b00cc8a9486bab3d0aba9affc1da0976bfb5a7826a4f84c37004800e30d8375711c482121801e2a382dd70fdc3e71184de6f96bf737b8f3a930662b267a62986de1b634e6bef2dd8b5e87e6be75cc8c4a5c96bcf287a439463cdaa26a918d993c88a99369ff188a9fd385c9a2385658f198a58d978c98e978647b263a479a9dc99ea9d65c3264a5c1a69c9b6a69613f340a13d980c21e98040df2f680dd946c9a294664ef268a4ed207ca16207653b290a5397c0c4967c0638b379a389972c99697263ab3cea3a9aeac6629638c869658e6e3498c168996ba71e98bddae7cd725dd5adf0ee9addad1cd72179604b2b6a049ab3cbc63096ac31b086ba2096abb39e84ca3a16a9f3928e85a62cca2948622b2b6833688a50f33bc8942a62484b21290f25ee484b2298849963cf429636a6f2fc8e85a98c9aa87a6a532e08781a85cb6a35f69bb2ab8a7574cc3a674c487722f88751ecc8be1ec669f2dba69d832e0ca0d2699730ea5c59e3ca1e8a8669f2d58aa199ec0fea0156df5b288965b7655f239a55d996c39a77865c72cc8ce9967dffe78b838a7b16557345aab994bcc1a2318815949cc823d9652304fa51322d87a221c650f22395f591fcd6e93f647b28588f991bc8ee23a849190ece4e2fcaba58d8c2c2a7062af297a2ad1bec6fa246628f0198339897c3521129de1889c44a7aa617732888af1e888ae93c60d31e888b29556077230a55574ec9d221351331cb8971411c13e44347472d587811b9cd6e8b7a28e383412f291a25d02bc28674e400704b826609a800660387465a78de215c904688e4007099874609a969e04b89a200197fa35ba4fe09997fa1d186e65a7400702b82661d1826a5a792ce00181ce15ca0d2606a59e5c850f3229aa611d1c00602b8dbe04b89a22918266296826a4b397fa0738de22368a2e08187466038b3207aab8606481a644c887e22d97ea1c5ab9e43c95fe3f4a6c605580e281d51334b3874244c81de07e895a8a595fe6a797ea1e8a69d6a7c892ae74747099800602b826a0818dbe5fe8a2e37881ce04b88ce6a7981a195816a07a874603881923efa07708ea06f1719721808ebaa9fa5f0f9b181554b2cb32a6150e3ab091c52d9cb4e91e4b2b948890104bc266438812e09a969e5fe87ab35b899693f86e74618b4e8b7412f02b8b2a232a95a26d812e43882660018a5aafc826a60397fa0738a2e07a819206c87aa1b995511eac9962368de22cd92c91b9e8ce82a896e25f81de1e286e600c8b661ea80f291380d205652cb15fa9ce94391861c48b4e91f484b22597ad04bd0e202b88ce2ca812e26d81ea82a897e075877e1ba81c104bcb2a26d800602b88ce96290e20998a5aafc9a9e09a981a5fe812e19581ce26595fe21292ca5545a9f34ea196693c51a07a52cbae1a52d44cc0321ea80f288650e302b800638089ae4388b2aa5688ca87886e290ea361438c9ae02b88ce2ca86e2185da4e82a40af099826a5f4826a185826602b969e5fe819e8b782063ecd0ea3f48fe135ac96e077a225185cd6a09a861626880060998fb26038b3237885724118e1935ac26a00182663ec81ce4388d6a60647472688745438c26609a800618589a21d08fb226b8a423978f3294e8d4e93f9047460903698b97213f8c5e29c84fb336f969d185c26609a861660680ae5a781ce35ad0465c84d57312a46e82d4c3f81d82491bbca1aa9b461702b826609a97d25ed969e37885721bb97fa26586151bbc26608f800602b97d28dd980e081969e4b38a428b386ee01c8c3e3558032a749722a94a679355c1ce298a51257f864e91497ea04ca412077aa9e1eba78d30fc00629080728b3826608f80ae8dd980e5a7857237889b64b395522cd81fa0778032a748c3eacc8d4e873969e15c9722120847299e9f0e03f876e0564c3f4b3918240da2be94995fd1b4c8a2a884617067a5c502bc0ae099826a5f4800636f97fa1b489a207a819297090d6867981a185a41a5c847473f5a19ea65824a3bc87121c580fe30e910e5fa46d3099800636f826a5fe80ae5f486d2603889e2cc8206) (ReplayFast.packedGroup 6 0xb4dca623d84dd32a58c31371cede145ad323748dc6242a6f9b4cc51684c6d2fae18031b4ae0f62486a0b09c988916bc5aea826d03b40a5c1b49cf521ab6d23b39acd9af7c7161e5abde8256d1f198aa5d0a2c28a6826d1b394a5d58b8c9ba8b86d17379ad09b44c99e223ad12a0190be432911e4738a6e271a415b44c99e37789d227091bdb43cddeb424623188863a5c9661728e85ee9856d0b9fa8c6244790be867a43790d884d376ca4e9218dda4246d07191ac79b40d0d642fa4c5b3fc9aa36ca305a98cdb2a986cfb06ba1e5b3dca422836cf3442a8fd96bc9a2358a5ad992c1da9926cef26ea07db3ac646b39d1c689dac79b38c1c607c6cdf19889ba3276a7b2868886a9e46eb28189ee23286ea03d8819b36c6463188e522166cd71cb877db34c9b21e26ccf2188cb180ac50684a5ab76ada03a1d5a029ac1c2d2a20ab05b32ca3e1b88815b31c66a0528f2a2808a0a21e897e098646b35ba469b30c1d60699901b2de97a4b9675b83c8bc69d66caf1e58a361f66b9f17cab2f3d286b17d5c49e7d569fb5a0ab9e5e763e3b2dacad8a0c1da09449cb3938d66175858211c8de28a089caa7ea5a246889368f86283378859e8a0ab2e4166cbf4fe84725086cbbb2d93fdb2becae5006cb7b2d94d235c94a9b2dcd6635b94adb2cc622183861e4ef6caf35893f1b2ac3a2722574329e9741b29e9e660a980235c96a5b28d5c618e93c1b27c1da19b65fb2018c2d35ac1d635a5c97725a60697e9dc1725dcba745838a7256387358a31e8e1aa8db26c2220946aef004849170fc31a0c09c7d444dc3e444aaed137c4de73644b312c9f79b25ec9612984d27376c9773b84ba7c14c7331ca4f1b24d98e2b4a94998acd0698a60b742fa19e82d89423b96c8f3778361832c1b20a3a0c9a9bca3a17baa6db22e1669906c87b17a231b19c1dab196c83266889aa89a09b826a70db16ec5a4714c9f3cf8f268c18f1e38f8c9e2b4a1f9b1fcb3e22396dda6cce5218f8472a6ca161b1ec212171aa09b1dce4e172aa09b1cce4e17382121676c577aa86a27a46a7b31887969f5a80998ad11a39aa499941cde298a629f393a5063a045c33938472170a29d0a2c28a44767273b48d7e38d8b0a8d2663f077a0a98cadaae85845bb16ea7257cfe26686b5d1b221a70eb02911d739cdee3c94927a9e8926879880e269a46570dc40e2c4a14d568cad61c244e31f087521b544db2c484af3db82da025898512ac4ae13695a213784aa70d44af7cf84ae74684be73744af12b84e27395f3f6f89bea12c9bf1568c4da70b84ba71444db13984da12d9f31567ca0a0985597320a266953557f2b58b9d55dc9b61b6877d559c65e98f553701a881948ad58a48a826a4eb54ef064a5e148ac1da56295965678a1e48a8272556a65654d94ee393863655f956681faa0e55d895a262866604e95a20948de628191be21f886d55fc1da99594ee54d922a18d959e54484728ca95a2199a70a9a3a7d2120957e3728d727cf632b54dac56471a2768ca5567076a65653b953648a86363938a1e81fa0aa2629566223aa0e199a5d65685597562926e4eb959609c9559a83eb861e35597076a65653b9536b1b95a21918e520849596b1585f2471951289daa0db1bc6669cf6c578589535adbc13a2308165565c1da995a1828a2959653b95360da85c60d4844a77050f386790be312828a09190f1902c1de04a82516a3c9b628f86e26a388ca01c877e06a86da03ca409ad7d7b209c983dacada8a1d59fd52bacaea9196b0b002801e070a9a5355c88a355691fa4790e9061c48284a818607b681305e8225982c26a53247873db82da2c4878596dc26a52a628f09a94d187fd2924d7936a49ca67e4815da709a920d6ace82e000570709a92095c0ca3628e98855b7c99e96d56cb359ab5d545c67e1ab526f09a958949ac45aac24d5f2ac8756354c002a0486d500dc036257a07d1c8c666a9743632678b3288c9ab23824037b1bac6a5c18666076825687f8f42281a73e00d96f65c08a22267836244990faa73a28e545436329ba23222596c287b96d500dec6a199a73eb1b8dca5c181da0958a0a3ca8d329a384823b880365b6a60ab158de28c7863646b9da67cf90fa14fa58100dec6e19981da0958a0a3ca8c3a87f8f42b1a970608080fe995813a8e3878e00d899e28e85ce393ac723548d5e358ab2a49b926a5b296de18d8a6e447905242f85a216788560d8835e11d8722adb6c732678a3a1738e4e8c791b644b81ea4378a6e064a17e60e6c6f07686660958a0a3ca89fe6a4a68e29989ae9f489861b68865b1ac1da3cf8dee87f570707697063d0ac6787f895e07e57070768666b0f96e25bca73e5c196fe04e96d2b18c896682ac5f448ac5b861abcd5c1e07a5c1628f076a68e0958a0a07e895e3ca8d328a381c207a628f8a381e9b15c1da9a396fa49c95be9cfa07a05096f65bca7d298296da8c7ac5346da2ee929aa8d1aac6021aa6c4f14fa2761656c4b0358369)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc92e29fc92c2236898e28593364a9a91aa56a94621fa93e4aa92d22e38796486a976682acb64b9911e44981c68b18e5ea3e8f2e40d90be376860a497894215853374b386ba4cc92e29fc933686799d2076a162b2d53374b3888e4b0911e68253334b393364aaa95a4a9899a22393314cdd2ce08485ce4cd8e4e4b3892a266ac0a4a991a2a51a6424b4533722193332878e4e09a91f2076acb618fa5d54caecee09993294cbce523939385119c576119869d4cac2724815327a4693054bbc1daa5e477b23487794adc6ba4daa7f24cf528b37b8f3a87251ff47f9329499cdb224851ff47f82724ad51ffb7291fe4cdadbe4cc8de27c692664a281da3bd93262658d628e1a31e06491b646b81f244ba2ee43e932a26d9a0a91e8e0a1d392ed47fd32aaba93262859b7647fac6e4ce928a3949f1a49985f28a2add24cb6aeb7c68dbe499681f353892326b89217c6d28a2a7802e125848e125adbe4cc857211ca81e4cdaaea3599f19a07db7647fac6e9989339740e73aa0784a212d9d01b6fedc24caadbe4a2adc64c98a2eae79336393adce3d48f3e4cb933a4caadd3379863e9f381da82a92edb73eb9e4cd928a08486ae182866613bac764cea27637991c69596dcb47f826a4ca6dc71ae89aab708db22486dc34a2932a499a6624ceac6ab6fc26a47f52eb21fa91a4ba6dbbb6e83aa0e49dc5b6edb260df9b05a05cbc6a056d8b09a94d9b16c26a535664759586125e365aba0d945190bca42873635b84ba1d97e6c06614482996bfe0aa26da359597c4faa775627b16a161158c47215b8561587d1c6861a439586cd4eb3c55b76c79ada0df9afd432e3ca358a42d289c23a16883a23a1494f22087162368a261b28fae25390aa432abdd56cec721688e8611b852a53dc192490c3a208e44efb3b95b613b81da82a95b2860865e199860a4908a16263961a53d8de6b4695e246f9a0a392912657990fa17ca4b68a29f9a537adba04a816553dc60a199865e07695b682a84eeb3b924256c8a16263961a86092565979a0a44990fa92d94f607aab8606481a68dc8032598812a17ca2528a2adbd586d61eb4695c9490c1da82a865e199965657696163948de629595b656c821228b865e49188da076a18285891c62d390f61e481eaae181920699242970803258888b69a855b7076a07a56d55c300b81c156dd5b2197866656d95ea57895aa35b8572067a5aa57655b756c865e199860a56d965e3798e525708a162639619570c65e59355b719795b656f95b256d865e28b86665708e523788996182961b13b91bd56de67256cd5b2076865e199860a13b95b6266ac3e59195d63798e5228891bd584c56eb6255b782aa10a58455b3076865e8429635490c65e491acee59386665958992076a0aa860860a06481b2069a1a600c9652902812a17c89ee2828166055a28a235964a2018b323b68d4e2ca44ef076a0aa860865e21fa646490962e49195da585962a059a10a220812a58d962207a81fa26480f606489ba00c964e28b81a656f857235b84ed490c1da860865e991887e059812a05aa0aa490a10a07a81fa064805a26e803258681a656d888e584a5ca56c55b7589a5ca56d664721fa6459f7c95a81f664704e816558bc87e05a524348f888e490561b586888e58b5f9b1979c42076a0aa21f860a46f8a6e3928e5244795e6572a19e842a28a3bc81ea57595de31281928f6a7de22d95cd710c1da26281f910fe7fa71044332998136991a65610c89fe088896226084ae2a28b1a0dd843910cc136991843210f82228ba5db37d39f9a14f9db195fc33a95f8349b6fcf4a076a0aa07a81568608252097816601680fa20189ee28286a23b6a136aa56dbb82a81eaae181a600c8a92b6dc2de8336db3291a2ad961e7ea1c5a585b6bc8963128289b6acb8634b46ef19486edb69c252281a1edb68d1ce432a4c5b67ca06205492306e8921972cd6e37885729726d9b19aad9704dabfda98c1baa9866fb45488d5898ce4a377888a1e5a456312a6fa8986627989a641b64d1a29906b230768256094813619c66fbac891c51c0c70207a61339bea1316e0c6ca6e06d8f15b8472b0aad8b73682e679b665f23ba65db61c0f65686083291a081b58ca2ab586d8307781f9b5fcdf22d48e3db5ec5169de5cf7b5e9e9676082e673d6d7bb5e9cc60bd9c81b5ec2ea0c39d65b5dc65e1ab6d7340da061300ce62300a635b5bca4226a8da2051667335b857299c671b82aa63e07a81d69c66d6b00c812a0556d6717ca289b58c9922406d5f70f9a1d75dc2b215b8472b569d75954cdee739a5523c76cdf37bacdd0fcdd5e6f083f27706d5b298a882aa889fa92a470301a8701b55c8d28bd4dfb0b4a88237ea1adb54c2d2a1f82ce2a4800a0796d4f416903e1566d4b00a802e089a55d86ec60e86e66f72908e5e9bd6d472b38cf63096d4301e8756029a6662d2635f1fea35d453c0624536d3f2b5a465b4eccda381875a0cc8b49068c9ae873405301481a1) (ReplayFast.packedGroup 6 0x48181ce18e8de2a5192f62688a5280f9312253933e6dd8de248186ba4daa1fea07a59180fe92e430936a432933d80ec1da99592461c88636378936e394ad21807e4867e3c6668ec5c9f6dd82294c3d34e35893854bec2b21109d494b8de1e77383a6727507741da1bd45fcd62469422b45f827245f822a09990de48150778a9a58108ad17e15892e245f827280f907629086ba26ba1ce353891a0648dbe158917e08aa79249c8582383918640a911541dc22a41da786235917e930aa76158aada1ae930e4be93524d0931628586ca8fca01e3819f8d4c3c22a41da786235917e930aa76158aada84186ba2cca01e80e930e957a7054c3c01600b802a008930e682a55f44990fa378857a88d648b9c1a48a931603ba64933d41de03e291917e08aa4c2158aada47f85b209ca7929e0935280e8a62397ad4a076857a41d924619aa65180eca9a2a4935247f936e3298f62312a039930c5624b8603f158917e4b88a9e2a1856245f822a3d9a4c2370aada957a7924daa03e4cf655f09c917d49dcd4e2489275930c5624308562ab688d69e1a03209ca791923ce4e29487969896487076aadd909c1368a0422b45f822a841c2724bd422b45f827208a5be778c9eca0e2a00116bc352787422b45f85624d7822a4c4a92e233936a39385b6084a10646890526f9924618485ad6f9c8cea4b936a16da1062a6802a0dd9be5841ca3a39386ba1b0a31e3a18d622f8a1064cf5be7468a19ea63936e0998c86481866a04d8439430ca3ea55422b15891fe45f935e099920622087961c58a9a00a8a9200885b208481da08a9be643091c6214a98e03f936e097866a0de92460b79ab56f9cfc242a9be508ac1da1e58716038822a90890c22d3a5c2842933d6f9ca36220823a82581921b281ee26b933d6adc8821e587169319be621452e309c935d45fd2ce45f856247f92e26ad8a229095ab72239ab5909d2de4b9a38f3778e52267a33318f91bd4b8c5624b7899e45f921a47f92e24b48896288a3314b8d9d24b89ab7a5a92a54b8d21a4b7888e6ad92e29f89d034499c8743ea4b56adca862a487422e7921a4b78b3e008a2da0b69c8648e517f15892de47f92ce6ad917d6f9c3fe0fb83fa7525ab71aea60e4a9888e2679be64479ab6867a1624b95be72888a6d6adc6ba98392a600191f20768a92008911e44890be8619ab64b8a2da48e82de6f95ab72879ab56f9c716a4b8f324aaa486a5f83fe0fb9d716ade2a28c7925e3588ef64b0517f15892de816917e47f85624b392d2225a38e6f992e145fd1fe158917e2a692de4b492ce26786ba2a492e63299d02312aada6ad92a58e3d2d24b7899e287a1cbb178a6d6f9d1fe158917e4b7a1ca257a1aea68a38d45fd2ce4b488964b79be626786bab4d8f623d98e5e87289ae26d92c24a98a1668287164479122449912a42f8fc2427916a1d8a8f6291a55e080a05a07a8192171823a038815645f81363149239872e07e816c00647c6037397ad497c6c2168165d0347f856232f92ce2258a9a4b78a924b98ca63d88e52312a42680d91d2232912e9c392a9469ce8286191a56f9cb262cca93e4a95707263a3f1584db7648155c3740a73a12984ba6f953333d4ad754cbedba72f9c9a0e19ae14cac67e1a944df7de932a137ac954cadf7a132ac95499c63a18f9215498cf5293048e73cf9ce5158e1ca4cc91fe4ca85622399262b3b9f1a5c152631ab8f4a3d48f3e4dd937a4cb863e928826a471920a89d8432b1e9249239e1ca4cc91fe4ca85621ae88e649895c23d49f1a58492664d3ac6a09a9201584c0162a182a6584927ab1a826a47856132a480220b6802e2a7849211ca48e48b9612b0a648f26eac6a198826a00b8a9e12491da75d91dd570d5c24de5263239a1ca4cc89ba9239262a51a07e5c1648f47f92b6872860a3798e52266aae9498c6ba4bca6624999261239e1ca18291fe4ca85629238e523798ee226388f24ad89ba47f8016239802e00aa07e07e81ea0898976070ab9ea548a4aa56826a47daaeb22391bd923e1ca47f932a15889ba81fa90223c801600b81ea0708f3ea52851a1ac62c709a91f5872d1fe4ca85624cc8a9e00b8a9200893523d486b27c684920b6a1ca69391fe4ca85624cc93523d4acf189be2d607e61cb48980162a192720a9ad8d7c6cf5226ea48e93052b72888a3a28b92b54ccdf1a28893317c6e26e872936d4cce26e7c691a24478cbe47f932a158a2328b1a95a4379332a5ec26a47e9212a5dc5ce99062c7570930589bdf1a468911e47f932a158a26e288a1622259a0a312a2329f5879632f826a90ea2c6a5690de4cc94818b1c6ba4bca7f24c0626f9989272ae7936a28ea4397c6e19e7c6a1ca858936d872d1fe4ca856232f95c17c6e5a632f91fe4ca8562570826ab3b9215570cf3ea52a26e39781ea1ac851a180533b18086b14c8c8964c893864cb8212173ac0a990892a82653378b599014ccc6ba0058a9a2a1a7f230aa96e250d5c207a45631ae92ce)) (q (ReplayFast.packedGroup 6 0x10a9945140c502062a0ed1beca3e1be42e74c082e673182fe74a42e70bc82e67b9530376a9d660c59c814bcc136b1252ef4bb92f275a832a0c99a254bcd2ee6869d5a0cb9d854bbd2ee4bc82fa0bf9a694bcd2ee691830a7a652ef0bd83060c09a513eec29e0a68a7e3ee425bb12836a08882594bad4a252f8d6252e52b7513943e35894494a1ca828e4528332881da19a814ab31826225ea3c1493c98e439524b0708032077a10948dd65275d958d158d2ea4da422b08a856247fc26a4a4456308a85624a4468b47f868a1a69ed147fde9e1a39f81158d2f22998562380822a2a78a9249281da49392364a089b6a768dfe08a85623808a6649392364a089b680789ee07691feb1b929ea55928ea519296225a34e8dc524f378856148dc22a476923615891fe22381da2678e022888a6eb42911e44892a242f8b4e8618666b1ba3b2097929e27b80fea55a8064a389d2893524b08a924d47ccc6218b8ef120fc83e4814943177a18d1decc4a3bc4563158822a4a44563158924a1de822a4bb92a11dec56247c924a4a1827247f822a3b888861ae80162a6802e2a4927e4c192b6a50a7f2ae78f4a4a3925a4c092821de81c232989414c1cc4a31892964cc92354c0c19eb40528708a92854bcc22a479524b08a92494adca1a1e5a7d682d8ee6447893229b52772868796392a7d947cd1f215852673799251495cc4a3798ee5494cc4a90d51f308a91f2493c27249f51f34ada95a47f822a4a091f24a892ee492c26a47951f3379826ab4291e64769235250c19e71b483f09c91f1158d29a08ac56220f924a4dc935e08a8942494920eb1b938239491fe476924e288a44a191aa7a474931a44ba95a9fa92fd494dc9e250524b250822a6dd822a250883e15891fe4838a66b1b938239481da4d7924aab7863e26d89ae4bf934649484ee8e2a92e4c652531aea932a43931a03b9b81250c56220f822a47f89424dc935e49489aea5589de27b826a807920d494d37e49285ce28e821239386ba1b09346236898e6829d1a44791224c690528618e862f8826a48391da233924e205ac7627b860a8ec524b223a9464bf4943158883e4df85ce28e821247f8942430935e4c6a64292391b624a8c2344ba705250c56220f91fe4d7937e28e93462638857225a1c920fd1fe20f8c22288899e2258a6e447a19e4929122861856221589424e193228c790c24c34943215883e47f822a3088942288899e2258a6e448a18644790be2a68a9e2a48a86a5e81da476866609780fe90e931e9939251250ca22267889629b9122861911e42f8a9a2a78a922a1a95a09aa43a4c092121c581da4768666494825e314a49d215d1fe08a883e3088a22267889629b911e867924a00a802221589b6a56a796055a07e053826aa849215215d26647f822a250883e3088a22267889629b911e867924a2358a4648f88564c1523f298923d215c83e47f8a2208a89422678c222258a6e2cc8716158aada447a19e492912a45a90be2a68a923298856476a901215ca9a00a837a7bd925633b88560f69e55499c22a47f894220f8c22288899e2258a6e447a19e49285622a68a92a46aada4998b3280c8f3609a8ca6485a02e076a6567bd5267a469326b1ba2c5492ce5290f4c2320f8a2247f822a250899e308924a474912e29ba7ea21fa935492c26a48281dab1b937a377acda4924c2325091fe20f93764998c224c5524b9959249499ce4e084899e1aeaa667469122236a1864d0a78e49da31d308c9424dd85ce393883e15890c24d0a4a685f483f250822a15891fe294935208492664da8e4e28e85ce4bc936e6f58c524918662308933e2368996358a3868c78192468a186419883e37891a63ebab4a9e44c234da93522a68a86430a9564c48c2227ba48e2fba3b2675863a4815bd7499936a1738a3a3938212250935215891fe2949bd64cf90c24c4888aabead916f5d2664da92f7929a3854bcd36a294a45689891c64c4a1864308e824bacd624cf5267250822a4ba936e499933e36fa66249c52eb4d491fe2a6802a2a480223cdac6ea84920632b92460538c520429bd5499ca2e23682122a689424d4822a15891fe2948a92329936e3948c4a90f91c62d390f68b7879649c931217ca95aab6a7921719ff148fec6e80d522f3779935476c1da99549434bd822a47f91da250922e377a90148be946a408a222678e5209a91f6223926646f494308a81da9958a6615892f6476aade26b8de247f8562a51822a4bd8a22476894248b930648f92f218d9936432887e4baa58a4c0522f0088a920b7a946223a03e64d934e48b81ea95f8192144a3728a2938548bca922a18b9e48b603f267925680ece528cc522f64d922e0ac857e2cf9d8564dc99e394aa31250c01625051db1c88f422a48a8600886b2b4782deb11826a2a6802a0dd91de47683524be52f708aa94615891fe4bd8716268a03a80f936e3d0ad1e48181ce37891fe294802a008814e491810a9c58fde64d909180fe03a) (ReplayFast.packedGroup 3 0x1385a5337bac915c1c5729414a1b2869705597cc365974c732eead451ebc7ae31c40532b0805130dc4fa30d57032889701691e54208a518f28f918d689e90608a5a1ba448229675c63aae5424322082412cac9962ca59471629a994e1ca52abe534726ba5391bfeabe1bf5343265a47d4ccca4694b4c9f4cc8c9d48cccee9ee9a09327cf3e37bac92a5889ba7399232328822a327523348ca5514ccc662b1a93274ee826a56f532397382de025a15937ccdf22c4998d4c7cf52866531b076a7d21e3531709a96f94c3ed7ab4a530719c84ee19f5303018870e203a6da94d442b))) (q (ReplayFast.packedGroup 2 0x444995213084ca6fc55b76cf9b29491d5b64919cb60e19c91491c3aa0e49dbd48eca1e267a1a290a51df49191de09c9239477dc82477826a4915c8308a813a13babfd71becb2b285a27689aba93fdc0463fd4d5f0118d5d6f5e92e8ce5b8300ea8716a6c8cab0d5a6ba4ba1b5138cabe) (ReplayFast.packedGroup 1 0x11131349f5525ec9b686244df25e8f1621a44cb44484ca6549bea1349c5112cc4b2b259f7912cc4b213744cb))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,35452375049),(1,50393631),(13,4600474594614998580),(18,54566920),(20,22280832846357),(28,29583839877),(34,8670640303840903),(42,109237),(43,9023164212341289),(55,53304491),(72,8811378329083531),(75,17418427929740),(80,6837815472627332),(81,4566420531505639618),(91,62215821),(93,14816060118673427),(97,56715443),(99,23932512403),(104,32806906564),(107,7507627165947014),(111,4477021453314601),(121,13357121608836),(122,148),(127,11056284949047858),(138,105667),(144,558200063828077570197535),(146,10066995192540174),(148,21381065870),(149,25543128214),(150,25547069087),(151,25543126158),(152,13078081645710),(158,10280715587439108),(159,20217631100425),(162,2291705568852745742),(175,10351220965264902),(185,8177090298945577),(216,2183901962205182025),(252,3392699689545523247),(266,32122162831),(268,13288406339743),(271,4257672156356309045),(281,11266773109733417),(298,8597929985124405),(299,4439649723683000487),(300,16792832002101),(306,16792828323893),(310,4439755276799266983),(311,8989016565060799),(312,11407237869474308),(315,25954172462),(320,32932980379),(323,64317077),(342,21311373992998),(343,31197055017),(344,8881056499690080),(356,6697285596246064),(357,11052161512006698),(358,32935873173),(363,3753621244989175343),(366,8322989446175),(368,2255887531376405018),(377,26130208842293),(389,29045658308),(392,16518473612831),(400,2346201392622937601567),(417,49903681),(418,31725246529),(426,17626059603124),(435,72387552950988692995958288946182),(436,4330716830105901632),(437,11406618723912196),(438,13839362495620),(439,11406619798702596),(441,8329037639733),(442,27567404677),(443,4476537193404975),(444,6020790444393520654),(446,14872049166469),(447,14596634151593),(448,28507738309),(449,15695473642116),(450,15696547383940),(451,31865277069),(456,34288796319),(458,8530729728574633),(463,15833181032070),(465,16592452817604),(473,5912387943879447048),(474,4439755275991616150),(476,16524806543015),(478,13449173378833982),(480,31193141956),(481,7613663336812166),(483,26088128132),(486,17343110479903),(490,31762997),(491,16592989691593),(492,54366859),(494,3848402240003217070618),(499,5984586550283639364),(501,11688643994617868),(504,9023439091300913),(519,1665413207087390405208596),(522,16245767637132),(527,26222869534),(530,4330717392616596032),(531,11759152459977801),(532,11757088458443790),(533,2255782325891669563),(534,13449173917031486),(537,32130567823),(538,16383207118022),(539,14321487285390),(540,16383207117966),(541,34279887535),(542,16383071587470),(555,31998188233),(567,17419511098025),(569,17556949271230),(574,11970670340647492),(575,4406445476190793),(576,11970670340647444),(577,11970670339852308),(580,31182112809),(581,17419511127269),(582,15147331848340),(583,34021157524),(584,32805062837),(585,8601302889474189),(592,8744181217345),(595,1090054355885277614614),(604,32400837807),(606,31193145033),(626,4406370308224565),(630,7786519121491432474),(646,7984500742729),(649,471177762650366129018535425044),(667,24202299093072),(669,276136600307031751799606276),(681,61429389),(686,44912271),(698,16863704746637),(711,8142874722520726),(712,10384342939601924),(714,2183901960995908116),(720,62741675),(722,12674635349135400),(723,213845),(729,14685433269103124),(744,17074703667368),(745,9059457384681640),(746,7009925527627107332),(757,65885834),(768,4620604464796129980),(776,29495847596109),(779,33885903564),(781,13012050987653),(783,13479879285156878),(796,33885641449),(803,8988677133934274),(804,4620675243831819439),(806,17599713004041),(807,8989151983593518),(812,17487022103726),(813,32123737738),(828,12955628209216041),(844,62738063),(846,17557487739597),(850,17212950832818),(852,1804118820300788228),(853,2291988142534986814),(855,7225763713033),(858,4511425702336993924),(862,203625),(863,34425137384),(864,24174422047),(879,66431669),(881,4548265256324004517),(882,17350658468020),(883,17075375286452),(884,17349985290444),(885,22853769784),(886,267254543497694295356508789312534),(892,34425130663),(894,9024756724093095),(899,25854794059832),(900,25854794051649),(901,25854794043945),(903,1990149329748908232970808),(908,32128192134),(912,64317619),(924,34157491941),(927,26130208839740),(931,8777570231616681),(947,17626207213756),(951,30651271829),(953,26267917806702),(954,3405716269398484089868),(955,26267917802558),(956,26267916753982),(957,55929494),(966,17626477227246),(967,17626477227198),(968,17626477223102),(969,17626476174526),(970,17557085609150),(986,32936921749),(987,52252839),(988,16455825723560),(989,16862759955090),(990,4263986241497620),(991,14675322630318099),(992,219983),(995,203529),(997,207625),(999,199439),(1002,207631),(1003,7498148007314492438),(1004,23443690238996),(1005,8670639898856598),(1006,24204103845),(1008,213789),(1011,219933),(1012,221981),(1013,211743),(1016,19526680065044),(1017,219935),(1018,204577),(1019,201509),(1020,32122949258),(1021,1894190812849786377),(1022,203559),(1024,188199),(1027,211759),(1028,217903),(1030,15973979627721),(1034,213813),(1035,215861),(1036,548644650502140644844564),(1037,211767),(1039,215863),(1041,16593392077999),(1042,204601),(1044,211771),(1045,196411),(1048,222011),(1049,7444245549811274778),(1053,1155105404916018214456),(1054,222017),(1055,23398797477),(1056,201541),(1057,16317162541221),(1058,207685),(1059,208709),(1060,7588219999861902358),(1062,491976252709082385125956),(1063,215881),(1064,217929),(1066,213837),(1068,217933),(1069,219981),(1071,211791),(1072,17350650075843),(1074,4477021452532795),(1075,1206236493492571726492822),(1076,208721),(1078,8744182524472),(1079,103071),(1080,6903811391202546714),(1081,8606332267061),(1083,7444104811786046486),(1084,14539888233848351),(1085,7516303143849202714),(1086,215929),(1087,7732475925962986522),(1088,295536007888346133676176406),(1089,208745),(1090,247),(1091,16593392077966),(1092,4403828994703911461),(1093,10844766802307604),(1094,8989158576345794),(1099,220001),(1100,32400839343),(1101,7155734524663464994),(1102,32407392916),(1103,4511953607518925965),(1104,2310120247042841580676),(1106,17557486935744),(1107,4511425704496542861),(1108,17144231334569),(1109,17556950058165),(1110,8989158435554485),(1112,2630916636562431440908),(1114,217969),(1115,1178133293932505732580506),(1117,2328765853883132373140),(1118,126612),(1119,591423245648336684886588),(1122,8599858836490885),(1123,33480354509),(1126,8494029635676841),(1127,17139119786153),(1129,591423245649162930270268),(1130,2310120247737570400922),(1135,1173570163732780195902),(1136,51304522287),(1142,50683551),(1143,51207214),(1148,13449173369913903),(1151,51147807),(1162,33330098216),(1163,2292092597885236783),(1164,2039504472368259120),(1165,162575562015708936425860600198709),(1166,4477021459104336),(1167,17557481424577),(1168,5119930603506775060),(1169,22860077112),(1170,6838157727831172),(1171,8606334626357),(1172,3529349403720036949577),(1173,26267917804111),(1176,17144230544041),(1177,6893260553465405001),(1178,11979762729521),(1179,17065010286623),(1181,4477020381945421),(1184,34279874207),(1185,17075108172456),(1186,17556950048415),(1197,2328764796420014506014),(1202,2183725488440119856),(1208,7331291516149802),(1210,4548368738433679390),(1211,60902441),(1212,44908175),(1213,16808979003),(1214,11704603530281),(1216,8354667072948877),(1217,34141461550),(1218,29583837332),(1219,7614487031007892),(1221,17478939338783),(1222,28639329439),(1223,8777501774025409),(1224,4439649310555856039),(1225,12392901142574),(1226,17480700484766),(1227,13079560656958),(1228,8918235100058308),(1229,34425137300),(1230,34425897652),(1232,50497628725),(1233,4620604877240113352),(1249,3811454284453059009050),(1339,23384650990165),(1341,5121339150920865306),(1349,17626328030366),(1352,4330504077833441338),(1357,3970500136124356741),(1367,4582424182664757305),(1369,14250881662618),(1373,7332188354319492),(1375,8741766838717096),(1381,2365785408599701429954),(1383,17274131786894),(1384,16040144767620),(1388,123516423700254421798788180453914138),(1389,4402419562538360844),(1392,16791486146613),(1412,17412250745952),(1414,67236469),(1415,26336366475323),(1417,8744180433467),(1419,71761),(1431,13012050987658),(1454,4330504908779606580),(1458,2256065244646371381),(1463,2183901135422660664),(1472,66164829),(1473,8606200395317),(1485,8458432382542394),(1488,33885903591),(1496,4330222602856731200),(1550,4330928912239732817),(1552,27836910734),(1572,22984404015689),(1599,31318429327),(1600,65350804),(1613,1173552149334268605999),(1617,2183831380850931753),(1619,29979923620),(1634,15972898995241),(1635,34425138408),(1637,31733938340),(1643,11566103950376),(1652,13426109235776),(1653,1952535676790284430897183),(1657,4511425704497862283),(1660,16868142848189),(1661,4620602260527085700),(1665,32140284620),(1666,47270111824),(1669,2328801178442146092186),(1670,66970307),(1672,8742592823282856),(1673,8988604247671471),(1678,8742248823245992),(1681,17487010552974),(1683,64322229),(1684,17626476956353),(1687,27419548298),(1689,32122949261),(1690,17557489050317),(1699,55941833),(1700,25543126155),(1702,53842565),(1703,3982991493979679),(1704,17625670871253),(1705,196381),(1706,13378805574973500),(1707,196417),(1708,40955301897),(1709,6022801863478645295),(1719,31724750988),(1721,15968194599016),(1727,60924105),(1757,34008302111),(1760,18147314506249),(1781,8989433991109301),(1785,17623910798396),(1797,4402422312391178288),(1802,6626916070092853),(1804,2179927578348851841556),(1805,16034633436815),(1807,3392558803611570697),(1808,81497),(1809,24206204071),(1816,17623373916264),(1819,13217534869038),(1820,9023988857628725),(1825,56537420329),(1827,16241731913778),(1829,16243074091068),(1832,15968196184168),(1840,8317006106363952),(1853,14315974336553),(1854,27425327757),(1856,47410614825),(1862,2201175560589974042),(1868,9021514938612273),(1870,11760047562726985),(1871,8601229862164533),(1872,8811378329081498),(1885,317530380089776102323801841193),(1897,17068644167777),(1899,9021515207040553),(1900,17623371304040),(1935,17617732007471),(1938,8317830741678160),(1984,34406427184),(1987,13355104934020),(1990,2038411621419466262),(1999,4620675451342932162),(2019,34276195994),(2020,8390129521842232),(2022,25411275413),(2023,17477328500264),(2024,33483489980),(2056,285765431635288838400936982),(2058,47008405),(2062,2291987044771078203),(2065,32527967893),(2066,31320001173),(2067,31588436629),(2068,8811378329066123),(2069,8918790232984770),(2070,13426109248064),(2071,10915478741215766),(2072,10915272985438742),(2073,8918308121844418),(2074,8742592823282888),(2075,25795002429),(2076,61429403),(2077,17555867407558),(2078,127638),(2079,110751),(2080,17418428455620),(2081,31998186126),(2082,27836912270),(2083,17143951624361),(2084,16383070510219),(2085,5984022775561750540),(2086,26195162865741),(2087,181021),(2088,174877),(2089,181077),(2090,103062),(2091,52767892),(2092,8425243860378778),(2094,8460704180426383),(2095,2291726770047417608222),(2096,193345),(2097,31855302287),(2098,4548368742477025925),(2099,8742247875039910),(2100,17555867409094),(2101,9024618896928981),(2102,8742248285573317),(2103,8742249091680456),(2104,30648912531),(2105,64317093),(2106,17626477220583),(2107,32930621074),(2108,104107),(2109,51728549),(2110,31193141958),(2111,8318658068945035),(2112,31452649095),(2114,109206),(2115,62215818),(2116,28506688165),(2117,9059458332065983),(2118,27432946341),(2119,23398797479),(2120,56704660),(2121,10387094950403112),(2122,47277717),(2123,8354875116201114),(2124,8635318493604005),(2125,64309909),(2126,30648912525),(2127,17693851636392),(2128,26488164517),(2129,199463),(2130,30914203275),(2131,15828877659791),(2132,24203315853),(2133,8460704588861608),(2135,10351839844781577),(2136,100204091),(2137,196477),(2138,2292234781706976316),(2139,215893),(2140,65355412),(2141,17551303479983),(2142,5552840766824409620),(2143,2256100635178203156),(2144,41757835),(2145,213885),(2148,51304526879),(2149,17557486934716),(2151,211839),(2153,4477021452532756),(2154,17625670869705),(2155,17626478013678),(2156,8988677405264066),(2158,3429362619561047605),(2160,8777776389260469),(2161,8988677133927599),(2163,16797136956100),(2164,72717),(2165,4638654321203183785),(2166,17349582640361),(2167,15146121791628),(2168,32805067465),(2169,16797136956052),(2170,16796599294612),(2171,27836125855),(2172,8460567150432424),(2173,34289608370),(2174,17557215627458),(2176,17144362944706),(2177,9024618089248923),(2178,6838226445208708),(2179,27836912303),(2180,34022468244),(2181,31320002725),(2182,2032968233056112547972),(2183,51734693),(2184,9024618095294652),(2185,34389389359),(2186,16523999661733),(2187,27836912287),(2188,24204447889481),(2189,6777679272678298168),(2190,13237654829437496),(2191,8600680110843048),(2192,21594306541109),(2193,4477021453316149),(2194,6633774846568341583),(2195,13393442825106005),(2196,34426159797),(2197,9024618892720309),(2198,8495681051661452),(2199,17615032710703),(2201,17556679805122),(2202,7444104398663094806),(2203,34425137368),(2204,51304528415),(2205,213819),(2206,161591),(2207,4300816520079903),(2208,41759886),(2209,2292234987865406524),(2210,34020360892),(2211,8883525435584609),(2212,1580334513592206724731974),(2213,54615687),(2214,17557486934703),(2215,1155014416064855172122),(2216,13378667592840757),(2218,1211263844835263740750530),(2219,8811239547181722),(2220,1173624313787094956088),(2221,32806906549),(2222,16593392079502),(2223,21319290475039),(2224,9024618898758332),(2226,11769701490700),(2227,109203),(2228,16585597471876),(2229,34425137303),(2230,17557486919327),(2231,45665790517),(2232,8989434393756850),(2233,1173551972241622196271),(2234,62740106),(2235,219989),(2236,102036),(2237,54630601),(2238,30645766805),(2239,63279758),(2240,3027305320353377849926),(2241,17556950855873),(2242,17557489051864),(2243,11969020535539732),(2244,7226147489518726),(2245,27425315460),(2246,25854790905897),(2247,51035564091),(2248,54615711),(2249,17626208522421),(2250,84213307),(2251,9024618767167669),(2253,2292129433137478712),(2255,11422614445609),(2256,8918308660563138),(2257,17418838702235),(2258,17419776673986),(2260,6633563740602405424),(2261,13268983380734000),(2262,2328621563667356427418),(2263,16039741299332),(2264,13629988871303),(2265,6836714215380100),(2266,13352957451908),(2267,1118157804029904973844),(2268,4406374609231892),(2269,8989433309528222),(2270,9020140812262953),(2271,8460291861991589),(2272,12964304722907216),(2273,8606197249556),(2275,4476743355244603),(2277,14870974401732),(2278,6836714753035396),(2279,8318658069502604),(2280,31195242185),(2281,1211263826925316412376252),(2282,8989158429785269),(2283,52772500),(2284,49888922),(2285,32527967883),(2286,24206204075),(2287,157513921144741622433232223254),(2289,26267918593086),(2290,26267918594622),(2291,1044226288683509637134),(2292,1044226431070402024518),(2293,2183160955518882316),(2294,6677217972756),(2295,17557489016479),(2296,2328764795595381860894),(2297,174925),(2298,15147331820165),(2299,33474581161),(2301,27432131210),(2302,27417975428),(2303,32400052905),(2304,17350254516970),(2305,11757088458445326),(2306,41759879),(2307,2365749485080650286268),(2308,27836125838),(2309,26267917808190),(2310,26267917515835),(2311,8883537140631764),(2312,22971116459078),(2313,45956762),(2315,17418833472196),(2316,7614489589812357),(2318,26130208045115),(2320,25854794035223),(2321,26267918593134),(2322,26267915417135),(2323,1196884210842746260915354),(2324,1043666891110413513750),(2326,5137909820337460236),(2327,8847524772546700),(2328,2365785796453772675276),(2329,15695473642125),(2330,2183900309168876052),(2331,108211),(2332,11694763786934796),(2333,16524814698700),(2334,23380216818244),(2336,15971962424389),(2338,2039503990122388041),(2339,591339711614090814191130),(2340,34022482633),(2341,28507736741),(2342,17557086397166),(2344,51304528446),(2345,21),(2346,17626477228782),(2347,34291970798),(2348,17556950077656),(2349,50497622569),(2350,17625670345385),(2351,14251008269956),(2353,22967089928777),(2354,8918790100596930),(2355,16864778488452),(2356,16864778488461),(2357,23395368511),(2358,8318658068952716),(2359,14595962014349),(2360,17626206425293),(2361,3811453721503374023194),(2362,11689678545656332),(2363,910663148649232209188790345),(2364,16383207118025),(2365,8742592823267527),(2366,17004905996489),(2367,25854794051637),(2368,195387),(2370,17350658477748),(2371,1903479532863327862830),(2372,31998188174),(2373,110615),(2374,3886935003024467726918),(2375,7444350964144305695),(2376,31998188207),(2377,4638689782476414656),(2378,1071499419523797518348),(2380,1163827537165161588665478),(2381,16313948932740),(2383,17625670849193),(2385,23532488839),(2386,31452649103),(2387,4620674970305546434),(2388,4620675175792346302),(2389,8989227832695505),(2390,17144230548161),(2392,32123737741),(2393,26267916727855),(2394,520199608483262426000398),(2395,8744173873717),(2396,8388132652801695),(2397,17626204326588),(2398,32400284812),(2399,23398271110),(2401,1985003053085659662),(2403,17557084275375),(2404,4477021058004511),(2405,9024755802143919),(2406,16590439289513),(2407,8601229863741500),(2408,1155105404916419293237),(2409,108330555),(2410,17480558378048),(2411,1155104243006303408652),(2412,31452649093),(2413,8740314045006420),(2414,2183901960056381496),(2415,12006615063509052),(2416,23376050819604),(2417,6633563740605292617),(2418,8328098114068),(2419,58556078),(2420,31856872068),(2421,2292127782259433534),(2422,34404334117),(2423,7332601490144943),(2424,23380216818196),(2425,1173364702432691474763926),(2426,1173497824663765557310),(2427,54632111),(2428,15696548432533),(2429,34132753967),(2430,17349582627469),(2431,25277581452),(2432,41756302),(2433,16243074032165),(2434,8882975679766625),(2435,32399263913),(2436,3959027674093050436122),(2437,51035567181),(2438,62740111),(2439,17624978221069),(2440,17556534023823),(2442,8989158440018626),(2443,21319293626911),(2444,3429362627613846047),(2445,32677944012),(2446,3958955616224134599190),(2447,103047),(2448,13378666515167291),(2449,8948804636148287),(2450,25949978254),(2451,11759356201950734),(2453,25949978262),(2454,17615019073549),(2455,8811378326978195),(2456,33322549),(2457,185097),(2458,12706511497464836),(2459,529875341137308364835844),(2460,16262657589),(2461,591413968163010435381304),(2462,11761420202710089),(2463,8606190430751),(2464,63279756),(2465,591413967317209095106613),(2466,2861375151289443314198),(2467,49888915),(2468,6890451650890200606),(2469,7331292567860789),(2470,3428728344696873514),(2471,8531210907521730),(2472,27971654791),(2473,1211263736748870799039172),(2474,31191304343),(2475,8847524773337796),(2476,1173497366922792041531),(2477,4620673869442284719),(2478,31864232645),(2479,13378666921752635),(2480,31856872077),(2481,13355104935556),(2482,4620674420012319934),(2483,16317296233636),(2484,6626352332300335),(2485,8742248554809544),(2487,4294759445659458692),(2488,16589498976933),(2489,16590437715113),(2490,8388131031955086),(2491,11760047558270534),(2492,16592588349129),(2493,4620675451740062908),(2494,2301059780717741447337),(2495,8738115021465630),(2496,24202298038857),(2497,24204447887437),(2498,17549555482244),(2499,24202298040397),(2500,9024754724996286),(2501,38401752590),(2502,27029505162),(2503,17488097961193),(2504,19526681900052),(2505,1211263826925866708993212),(2506,14592727393421),(2507,31856873637),(2508,6274522591290410),(2509,12254115292203),(2511,34291942078),(2512,14592727389828),(2513,17066620928051),(2514,5992621180473892),(2515,1197068967218923353507004),(2516,12392884889643),(2517,6696728190803498),(2518,8812409392309419),(2519,8812546831262891),(2520,17623904491556),(2521,8601226634651684),(2522,16799272355956),(2523,62740135),(2524,3429080257003024396),(2525,62740109),(2526,32930615461),(2527,14589760940090),(2530,31853726340),(2533,53577357),(2534,17074570515112),(2535,6625946055496231),(2536,2183901962205174328),(2537,63530645),(2538,16800082389668),(2539,9024618896923324),(2540,17614234483248),(2541,17416687291012),(2543,7048435559879264),(2544,16524545464485),(2545,16524537583269),(2546,9293627405898246),(2547,1173570164832963957310),(2548,55913605),(2549,6903391588219657802),(2551,102047),(2552,24206058496073),(2553,6836439740124292),(2554,24202299088457),(2555,9024343484254936),(2556,34022468292),(2557,8882986581084364),(2558,8315765919869461),(2559,6274095890325525),(2560,17626477186711),(2562,13449173906783279),(2563,3507137474295717975565),(2564,21247109770),(2565,31854513807),(2566,15959188594217),(2568,22590026792),(2569,8878027877433896),(2570,17339898198056),(2571,156425),(2572,13216729563176),(2573,17480549957663),(2574,10351839440555529),(2575,20218434833935),(2576,7261128526208650),(2577,7259959083211398),(2578,6489131755068493864),(2579,6489096157701104168),(2580,16447352950406),(2581,8950045889560639),(2582,17068241514560),(2583,25811287615),(2584,11566095552542),(2585,6766965545009192),(2586,3826102565609973824),(2587,50690111),(2589,16035036089990),(2590,4582417027366936095),(2591,23398010511),(2592,32123736231),(2593,8879677144875584),(2594,13217534869550),(2595,1958964517782580133918),(2596,31316856454),(2597,17063668138554),(2598,9059457927859368),(2599,32122162822),(2600,9059457927827623),(2601,16524544690380),(2602,27836759149572),(2603,4263986241247817),(2604,4620463861109451413),(2605,29979920524),(2606,31318429863),(2607,31733870605),(2608,30645766797),(2609,31316855437),(2610,45700749),(2611,223),(2612,14179607584389),(2613,31853726349),(2614,58554532),(2615,11770662554756),(2616,13836147305607),(2617,8950045889577536),(2618,8457464676663872),(2619,16314620021413),(2620,8531211577296047),(2622,34291970741),(2623,34425138420),(2626,16240650252300),(2629,27970079940),(2630,54629059),(2631,12004201134041100),(2632,31690085925),(2633,31719976997),(2634,16240627443237),(2635,34020367043),(2636,34020361869),(2638,60920516),(2642,34290919617),(2643,4406446555965972),(2645,17350651914947),(2647,34426684079),(2648,34290913473),(2649,67207743),(2651,17419509793461),(2652,2217904083270107237518),(2653,26130208037435),(2656,4620675245585564862),(2657,2039434103625912880),(2658,34279889583),(2659,26267917517371),(2661,6637716046670241865),(2662,11266773109732920),(2663,27836125871),(2665,52766855),(2666,2327141174671534258206),(2667,12943598102674),(2668,8735442102810),(2669,17557488263855),(2670,145115121224402668822580431876),(2671,63282863),(2672,26618698887),(2673,108180),(2674,17074032578728),(2675,25854793265193),(2676,17557479561867),(2677,24204447881801),(2679,12392500368516),(2680,4403832713893959722),(2681,4547100729602796096),(2682,8316453934651440),(2683,8989295878964393),(2684,24203315861),(2685,10002132202435604),(2686,4548368741387266618),(2687,34132755007),(2688,26198391443512),(2689,4566455164511287461),(2690,17482160576577),(2691,26088139423),(2692,34291942063),(2693,4620604808930645186),(2694,8883537127237285),(2695,34276210863),(2696,2217327018047162325568),(2697,51035544123),(2698,26267917514271),(2699,4403346247802394),(2701,9020141349140015),(2702,4263986240721461),(2703,51170310687),(2704,17615018549295),(2705,16589365548207),(2706,17617463625770),(2707,16593392080014),(2708,17143550808772),(2709,16860475116164),(2710,26130208823861),(2711,34288796350),(2712,33476156085),(2713,24202298039885),(2714,62217387),(2715,51035567217),(2716,3030825324059578399),(2717,28506649177),(2719,8811240487490714),(2720,8319469926535209),(2721,17350658479828),(2722,17350658479796),(2723,23381431069204),(2724,28367202948),(2725,8742592814600868),(2726,34116501023),(2727,13378805572876348),(2728,7825802242117799),(2729,31856872085),(2730,54366895),(2731,7296866274841732),(2732,17074704208552),(2733,4620602260527876796),(2734,6849877878410080821),(2736,16247378249356),(2737,26276509053499),(2738,9058972856847502),(2739,17349582637227),(2740,23398271119),(2741,3736101366762655374),(2744,32138972841),(2745,15971962423444),(2747,63530629),(2748,62758540),(2749,17555867407502),(2751,34374442537),(2752,4602590134457166511),(2753,8989220298903719),(2754,28506941575),(2755,6849877880154925628),(2756,16516053500465),(2757,8742248823246024),(2758,9020140543828523),(2759,8495820638884521),(2760,34141716122),(2761,5984762472143557644),(2762,9020693532676668),(2763,34022458044),(2764,13237654560991785),(2765,2365785726222466402504),(2766,8918513877615797),(2767,8881054486424160),(2768,7614420736905860),(2769,26130208041525),(2771,4330222602858561593),(2772,3609646662479565376),(2773,3681987379683697216),(2774,17624594501833),(2775,14595422988360),(2776,54599307),(2777,17555867409038),(2778,13378666919920187),(2779,63282847),(2780,6633282058657239600),(2781,110791),(2782,16247378778764),(2783,16593123117196),(2784,14596633102989),(2785,92805),(2786,29036728996),(2787,45947019),(2788,63281804),(2790,26197312714825),(2791,34022458037),(2792,17619753410608),(2793,8812479994763946),(2795,4403829684195877436),(2796,1958964513591634729536),(2797,62215835),(2798,19662099985422),(2799,3472570310040060465728),(2800,6766960570299449),(2801,25855332233269),(2802,16317309628629),(2803,26130208047675),(2804,14663323028612),(2805,30914203279),(2806,4511425704498371204),(2807,3086590283085056873028),(2808,19535414457882),(2809,4584114679768186938),(2810,11972938083379780),(2811,8989296952709826),(2812,56715923),(2813,34290918057),(2814,13218340175924),(2815,49888910),(2816,32400841391),(2817,26751087758),(2819,2365551221556785546415),(2820,65887403),(2821,10351221367918095),(2822,16655527532197),(2823,4258024956768580135),(2824,8316454993688615),(2825,6274233597713961),(2827,3392981428258235439),(2828,9293627406424585),(2830,14321216748703),(2831,109215),(2832,31198378665),(2833,30651273894),(2834,45700751),(2835,7514189740625908775),(2836,51169784405),(2837,13288242442288),(2838,8953894180286561),(2839,24274782175803),(2840,4405824853417531),(2841,34426684063),(2842,34290893471),(2843,34291942047),(2844,21594709194290),(2845,11056491107474970),(2846,21594306541103),(2847,1118157134700453589033),(2848,8602973934139),(2849,4405824855249467),(2850,13484219631433787),(2851,2292093906378340425),(2854,21380013195),(2855,25819962519),(2857,4548368743013608000),(2858,5992627891619853),(2859,11688643995146764),(2860,23395336767),(2862,2328764795595381598750),(2863,8456640042919454),(2864,65366675),(2866,8318177032639689),(2867,8953355317894287),(2868,17142342849222),(2869,14871378629316),(2870,13449173369910831),(2871,17556937736879),(2872,56698903),(2873,26335950435887),(2874,26336637253167),(2875,127647),(2876,67236596),(2877,4566454200288515226),(2878,2254473559152356824198),(2879,17556942717621),(2881,21594993358383),(2882,2291987044768715311),(2883,2292092597884981807),(2884,2292092596138572814),(2885,4475093413302831),(2886,2291247828820851771),(2887,34288796335),(2889,33483489982),(2891,13355910239366),(2892,32932973188),(2893,17694254546624),(2894,6489307539484996105),(2895,16039071025805),(2896,1108825956161720947204),(2898,17209723291294),(2899,21654971376678),(2900,13080098590367),(2901,63281353),(2902,4620675173496475815),(2903,3392558803611570726),(2904,11971292036370964),(2905,34020360885),(2906,6836714214593668),(2907,17419511114434),(2908,14539263310588438),(2909,34410421919),(2910,32932974757),(2911,17625669553880),(2912,110727),(2913,8212554792929933),(2914,8954169058195553),(2917,49897119),(2918,66936479),(2919,8318658068973723),(2920,26334344288841),(2921,14251951205518),(2922,9024342812893353),(2923,4476193597595150),(2924,8918854247750298),(2925,4476030912021746310)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34446,get4 s34446 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34446 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198999e09a93ba180836ea8d599f07f86aa0248efe19885ce39b8e5e180836e9d49e3147fd6ee175c26a4fe4583634a67e52d409307f86aa1608e6a3978a0a17e809217591fe3bf848698c999e8ec9441667cefe173847298c8efa7cb999e3ce821228e8e6e3978a0a2808e46493a3b2511943e7c59f26856943288c91228618e863329e71856da8e22f943692394397c5d44621f88a62289432866943547fc5d639785fa07f86aa1738e6a11c8f131219f35175c092160aceeafe409317589ea3978e6a45d81b606a89aea558f1207f86aa1608092a169706433c00651040932828a0227e89ea076a3b209490ce024a399175cf1239785fa07f86aa17385822828e46b298dca175a85a001943e510819e85f511b09a94493c4c5823978f12b298dca39785fa07f86aa1738582282abfa175c5d68ec4f13160925e39a8e5e28289ea45d81aa06dabfa1efc1da902a3991aac5821aa81fe1ef8e5e17e9722599972a17a826a502857286e47bf07f85821aa966617a91fe5c98e5e17e8e6e2828f3a5c8826a502a3b226eabf64a281da3c4951eb5695c609482b29529d9a75383de75746ab47f8a0a1aa978209a9f8e50846ab1ef8dee1aa8f4239a9292446998d1efc6aa07fa15a5e18d6617a8a3a2828a0239189ea7e3941e29682067c5976e236819e8b790d643aa16e4198fd246b823a3a280e21ef8be289697517c5ca0a7e389ea50782064a48e6a39789ae45d819237885720739f16576864e862824a3f68fde40a903e13da2be159828254b82ae0ce618b28080fe042aaf65d75f173d08e6e27a86627c546ab07fa15a1aaa1897c5cc863c3a6c91aac26a1aa8e6a4799f15856ca0a86d51ff160a15a47f9666863ac6a4f7618f36091ff160a18e878a18e47fa18e09aa15a39a8e6ea58acde3a3a8ba576952e15ba33d863e15a160a18e5c8ac6a507618f07f85ea07fa15a28e8e46863a1fe479a94aa588d4eafb8e82ae6940d87fec6a856618f160acee502615b07f8a3a1608e46863972a5998d6617a8e8246b90fa8569721878c26a5c8618f282a18e86dd67a7e3826a4f7618f07f8a3a39a8e5e2828e4627a85ea8629f8e5e192925078d660818e8246d91ae3f3a2ee40b90fa8b7ab325db952e45d819206a81b608e80e2055924a9b18572006a57e0a084f5862ca0a7e3a18a17a8a3a3918e82359a895862d1ae43ea896856c99eaf15f17446a9617c2d052468abcd75ec63a085ac756f1e186a89523739a84851aacf3e1998e5e1aa4f0faf2a1e11e6c47215c9f0907fca0a48d9f8e8638582397972e16f85fa48d81da1e68e6a39b8e4627e8a6212184727cb9f161828f0e19a81fe5829bc64169d7a40f8b1e15689ba15c98297c5e18a48de18e1608e5e7c598163978e4648d8f3e86d523739a8e6e3978e46121a1b65e2936aa5889bab378e8e48d5f17863858239a8e5e09a944e7c58efe3c386621218e5e50a84724f58e6a39ba1fe534a15a26e9d764ec61ff15c9f1d7c5e18e397826a50a85825138a221e68e6a23994d2121847215c9f167c761e3347a1cb2b58ad28735f173978de239a84863d094ca7c59e6e3348cd65b761bf09a94291e6cf121e68efa1ab61b75e294be63785be89f479b3c485823978a0a1e6a3b2513479b1608e5e1e6619bb32a402878618f3978a0a866a18e8ec9401866ce5e16096aa1999402863ce5e857c26a5bd4583397858285782725bd615f282a18e8578efe8ec615f397868217e8582177a15e863827256f967a19a860e7f0618f160a18d857c5821778e5e1a085fa8638a0a8ec81da187a15e0f48e6e2828efe80182529529e320f79ec9863c27209993f57c8c2724fd4b1f2c79321217c47254b45d73bfa009160ce5e1a085fa7c8a18e866885e39a8a0a12185d639b8e4609c85828ec8f1219a964e5e1a74615aa2427cb9bc6b534583175858286d868586eca0a8eca1b73bf9f7d868c26609c94b9866ecee217c272099941e7c88e5e1a085fa1758e6a121a1ba11c8efe7cd473f217873d45dc9ae45d618f1828e5e1a085fa1a1618b282a3b1856d2125348e8e6635f237c8a159857cf123be9fc1856ce5e84143fb0fe85a1841c27209994bd82dcae69b35f237c88e5e09c97897c8c27239a848639785d21a085fa11c8e6e3978e4615a860e8909f224168f1219a903e7cb855a5949bc70ff83f66f1a54a77a603f414906916dc56a16d9f0711c9f0580dc416b125c53795807e71460330bf8b4580bcb1a10482d60068cb5014c742014601f108a87d7dee36200c5f57201a7c17bde1467954b472bfac150bccab60bc8afe2d15e570f9a15d3fdc7563fd5d8725b895207e5d6b01e80a574ac05aaa45ce7254aa7d727cb02a0f8c6b4008c69720c3826dc5abb0ed838a6c08ede6ae5c53a2a8ffd6c8dc527209af60e79b21720c3ca0e89dc1714db36775839a7af4dd7375a90a0e19e096cfcdd67a75aeb6ba83aa0ee83867295aeb6b39aea0df9b0d6b3c38a0eb9acd654c3aa0ee9955) (ReplayFast.packedGroup 6 0xa2f9c1265683ba6505c1312783c66685c0f2e3834912de24e7039c1212d9e6d703c4ce1279c0d893dcb69ff9bdd72bded20e59dc571cc00e9d05c4b6bc9cd60e19cad65cc3ba65c5bf70ee9cfd139dc7213984d21359bf5139dc4a1399d05891ca7e2a0a3b60dd61ff0d486469d560132b68edd79dde767a44d9f3618d9e2e1ac0d748e012748837e78e60130e2a69978de0120e29e35878caee84e618f83c836e0da8dce036a18d679d9e60da5cf37a49f820eb9cf179ddeda1299e7586edf02784837e0e283867419fa69b09b5d86dc336885619b12184822a580260dd618f2388a0d862c3967075f0ba489dbd6f6dc066fe83ae6f65ea79d883ae0ea9ba54e7c63e432539b29ea41d4c3c01e060a53149bc06607a522381f81ea26b81c1487c086a0a4bb737b8f1d23ecdee07f8f1d14be162173ac8913cc572891408702193a609c939214b88fa13c93b523ed6264ea44f34ea85ce0849f0a4e593aa28784f218286361ab938a3cf93ae267abce7cb91b623e939913cd3964ea8a1e13c8f3e4eb899e7cb939aaf3ac7646d938a23ed12ea628a6e225939d13cc6ae19884f114bc0864e982724e5939208488fa14b91a123ec0864e982724e5939239da31e35388fa7a9926e4e389ba8c18afb99893b523ee31e35382724e582123938afa471a1624eda94aa97ad1e4eb860a4e288fab1d906243a4afb09c93968c78d4e2878e4e1738e86084a2762d388fa48a8f521aba8fe1ac860a45e9f9a16883960e29cd523ee24e02a93a114bd052867a1624edaa5eb47860a13cec764e2408708fa82239d823e13c826a5629ea6487922202180aa55e40bf26b852d021cde21738a3a18e821639381ce29688da2658d628e1a31e469a29e066819646891b611e8fd6414a51e43ba2ee9c585a22ed80be0218afa23e8ab229d44f308fa82286284f24c3826a564a662542530f18e8e4e09a95923798e8a561a3c64719227861aa6d3a2cf52b3c8f5269386b113cc26aa528d4e3cf9a5218e8e4e489acde53a8e8a54281fe890a4aa4178fe69c5810a55c8c8e362957a06784f13a2d226b3794eaa528d4e173863a393820628e9156561ac762fc90524688e8914bc52a4c3852d862c26a09995517a9dea686299ae5c1a8257a9dea6542618b09a938d7a9d58ea9c93a549bd26e4eb55d326da3a1573ec460ce8ada0d155cb23384eeb0e4c3f21a886e30e80fe30f8859350c4863908d42a3f42e777584ee477878e0b995ce57686ea572acee7a995e1537c0f622d934304e81590b9c4ee0b995d204eabfd0b9c4ee47782e64c695d50b9d34257688861e587b653795aa0b990fa86254df4d087961ed94de862d0c657684ee076ad56097a67a57254df85bacee8b795e10b9c4ee0b9ad2657842e713b91de1e3a17ab5495da26394de92da31a5728b2623482e683d878185ec00a862534357684ee477878e00295de85e95d6263acee578aa6644990faa73934253795aa862c28e95f617b47784ee4c65ea709c95c6477826a4ef84ee076931a1e3825e575813a07a95d206481b22238f7a56a5dd713ba3b1751daea7339dd60e49b35726d2469cb9b3d6d4de027e083a26d45c6f12784a6751485f21795096e1ecb271b863619394096b8db867a99c9a0e89ae17a9c3c60e59b056e1db86748839278e5e878149a5d734dea685e9e861279cd185ec4d21299cb17a9dea672d84ba79b615b3a38d7d828e0a29705f1726ea32d675c50aa95599f29ea8a54cec26a50c524f3618d4948dc22a32ba6b6329502f2b98edd39ace6a39ba1c69b246ab39a8e6e86ca6c907fc1fe0248f423979339160ea028c741ff02481fe1aa8e6a391999e4938582a528d4e121902e92984f145dc8b621a502f26ea9623cf8a0a7e38e6a39b92063a3acde4e99d764f244f3173821228e847218e859e416905e414902e3f391a213c823a0f18e89160c1fe1aa8092667924e16089ea2829f8e39a8e5e391848648d917606485ce0848a3a675a74652e863a1679052468a439675ca3a359a2a246b902e15ca17948dcdca48d8d72067a386173a7461809f3148dd8ae99f94a1160ca0a7e385824d48e6a39b8f3ea5889ba3a3acde48d958675d9649493d99e28280927e386aa07f8e6a39b826a493920a5c194c63cfa96226e8e8eb3792364ea9d764f3524f07f86aa024999e09a8a0a7e38e6a39799d6391924e121970652a84721738a3a7c5a09bb2194657c5da8e51f860230b8bee7ca59d707f86aa024999e3918f3ea528d4e8c791a2414a966890599f07f86aa0249f16675999d7cbc8a2826a641675cf3e3be8a0a7e399d57c9c26a4f959d728e8a0209a93fa4ff899e675a23229b93e621f889693c93ed675ec5e4fe599f0248a0a7e393f61aa863a0249f163cf89ea2829f8e4fd8efa66781fe1aa85ce0848a3a39b8e5e39189fa29896f25bb8de2180a43a2fc91a27ee90528d6a402b1d9fb67ef95be38199d57c5d99e1ab8091667c1fe1aa80922829f8e1738e6e3978efe)) (q (ReplayFast.packedGroup 6 0x4e4d4d650b847215ca67252c89ae702a1e684a891b79b9cda0eb9f11175c25a3cd85f21519405096c25a0a28212175425b3a58eb23d28f4e3aa8eb617c825a99886a2246826a5e1491b169891a4e4865615c9cf27e09cbe66a99a6b159e029d78cca7e1539309a9781096c25a3d3939299894214e4c25a99893916cfc8a65b753933d28eaa17c942679d85725079cae4e48fba6cf5caf86691e607a95ce0648aba972815650680ca72b81aa4925e773d294265078eb217c9e7607a8192972857250690566d55e7717c941e3d294263aa81ea064a12a9729cd2415941978dc64687f844a3138b427b5425b3ac8f4a1a88f4e3aa85f29988259726c142079425bb65a68e09682e6194848279d9c9a112838a5e485727805e0f08a878d488c05a07a429786d92220a5ac41751e64a052822a49b8141748df0a72d491b085864a2465caf016805e57045931649cb61238a8284e5b3f0a1845e72d505726b9c09246ce522469056906491b168859e11b9cad175c5463d385f26cf85d607c9b3d07bc1f215185f20a28212a8493166cf854617c81f207b8a462909e662469e0d6cfc28a15185f24fd864a39485a63aa86a23d28eb25bca41a471a276168834e6ea90ba573a1b67049cbe3819b3d704de367b35bab7489c1107cc54617c9baa4c59cfe17c85466ea93160a28e52288826a08485a607c8f4a4ff8dde26790e29f391be4c99d46225aaaa4fb5bab15185f20a2aa124c99b8f0d4844aa84a73e3cd9de21f7e8ca6e341f30a2a1620a28e52288826a15185f208485a647191d23f0a27644bac7a168a2324c99d4607aaaaa0649aea9c8823a22593ea0e1aba107bc5f215187de49c93f60a2821216981f26a389b66a688ca0599e66ac2816a073863a03f80c228b80e209280323f681d63f081ee137c19208e41f315185f21f78cbe75184de4c581f203886ae05a88b66ba8c4a6ea8156573a03610893269d4acce1129dd96eac5f21ab950a11790ba0e49b8f80d815542edf9a07a44df15185f24fd828a9cfaa124c9a7520739f1a6ba87a222d84de9a8a1ae38c8b4257392fa54241f317c85461f79d4642e887e2249aea1ab81f2058813e19f41f315185f21e8a6a203d927203c8032075828a4fd931619285a61aba10a7998a2e07ca07a5bc41f34c582129068dde47190e23f0932608ea5de064895a07c50bb0a2854617c93f64c5864a49c821216990ba03c80f66e396f290691c63f081ea064924a08e81aa28b9e656e3d27226e81fa07a81d649250bb42e88b66e650bb0a2854617c93f64c5864a6ba8c4a32f9b8e6ea8cb210b81551f7c54617c90ba1f7891b2469df67998bf675180ee1f590ae85b8aeb929a5c1246c8be8bd47d722786ca1f547df17c854677d8bf603b8a5e0a2821216988e226b87de4c9835211283ce4028fce9c88192884a1e62468e9a3afa18e6c3a0528fd47df26b8bf603b8a360a2821217c85a604f8aea879a42e06486c69c88fca42c87de1f58792228889e90496b52bac13e2388a5e3a68aea7a181552bac9ae246813eaaa8aea05550bb15185f277d854617c9aea0a282121698a3642e5e674fc826a5b65e0f28b828a084854617c85a66ba9df642ec88a03b8bf61e587da42e8fd277ee4a69c853174c5940577dd3ea09a96c5751df265ad5aeb5b3826a4fb527b37990e1360c13aa9343976ba8395151ec6e0a285f21518d81496c21237790e1151c4ee0d486a2076865e59b9de278485a64969c4677e854649e808ea1f98fe0b78a7ab105bbf08490e149ec4ee0d481da0949bbe080822208783ee4389e6649e8e3207a800a492566f0daac4a0368251496c3527849de2755853e0f883e677e9bbe79984862a38a9604e8cb9360c1da097925a36050e3394835219190e2959525b04e8229360c1da0958a0627b825e9a385f21e3931a04e90de07aa72a01a86ae3d38eb205a8826235428b17c925a36093deb1b968a59e8a2247681da56a9d465a08dde77d8256097878e4c680fe04e967659cad0a318966a0a286ea221966d77dcdde47695aa18290de59aad0a59c813aadb816659f887e112a2e5751c5f2360acee4f74d8317c8d8173fc63e19593dd702ca42887a13290b5c030ee9db96ffdbfe7009e0e12f9de56ffdbfe70284a277d5bff13584a66ff5b137779b120ee9e5d6afdabe0e183a27075abf6af838a6b15cbf7a4838a0e1a7716cfdeda0e19b3d6e2cede2a0a0456cfdeda6e2838a9b0a015375cdd66cf5c339cba1523ee9c3172bde760e29c9972ae1328735c9b7ce9f82129a01570ccdd67265af706282256b4c37e0ea9b150e4dcd677883926d0439775183960f1aca90e5dad20e59af5704dcae72f5bef7a7a9260f1a2ca0da5b57a499b556bbdaee0e19ca9450c0120629141668c50e6685b57724838a73f59b76f6838a6fb59a3811817e351a72a2908ec965bdc72570590b704996e642443f0eba7fa70c843d65dc3ae6d1849e6d5596f65b83ae668849e66d596f65d849e65b5c13) (ReplayFast.packedGroup 6 0x217557f2918b9e55f8ad29a95b5707aa682b558f4e89480f66a381c2075a0a96c8c47266b5b0f71b9d0612e9fa96bae12a6ba9b039cda7316bcd2466badaea7345aefa1f81556bac49e1299aed69bc22a0a28a5e04ead49684c2fe2d1c3e28498b4566dc00a00680f92bfc07e2bfa66d66ada4a0e39a2965ac046b50428b1b08289659ddd26cc839a7ae595f7ac9b2a0e69dc964cc3860ec9e2164ad92a78c83b26c5592b0e183826df4c9b3269d0673583266844c9b3269a6e0c39a59326c31a326591b4b883827315917787837e7ad590fa92990eac69ec9643e5da0e09cd521ac6be1b0886a08a5393725939264383820ed9ca5643dcce0e79c894e4dc9698183c2a7a538f032816e2f58ed54c9cf4e2338c1a83c8d269dd812d4bec0d605851ff34990c7986a7760585047a9aac123b54fb33ec9cee77f837e7a34fb33ec9dbe0e99c913ecc38e0e09cb53c5cd262c18d2d364ca423988d923b44d3371d9c7a0e09c7d34acd2a753837e7574d2b0e9838e752428b1af828a08a4d07341a7b20e983b26bc4d076df9d1e0ea9ec92d5cc8a08aa8f1253c94e66199160e6995d253c94e65983b2643494f0e1838264a49176c889162538386720494f2459e260ec9b0d245c3b60ee838a6c0455f009801203e454766d9bdd12bc3e27534297238acf50a2c8c221b42430678fb28b741f309685f2169828a1518296394821207b8916192826a07c96f2377824256fac7a417a2763f391c6216acda30e96ce2308d263069dfa77d42430a585f2245826a07b825a15181f25bc8dde29586ae07384ae090898a26b89b65b696b61578b563068d3277d8d2a2538c8a5b34b57349842e059455f23388c277d894e6ba44af245826a17c81ee09681ce0a5854607c96f2377828a0848e522958a8a31f84ae3478d262d68b5623388c254290ba5ad9df66ba857e2688a3603b87161e58c764408aa664644af31f85f23af8e9e3069df612b8d2a8bd8b5a2c48b0e5ad950a42e9cf622090465b344af77d88d223096b64d19aea268894e5b6424307b825a0a585f2245826a15181f25bc8dde0a2864a6dd8e520908d06304a342b1088ea54290ba157891244284ad341e4e277dab5a34b8d1e5ad88c230e9aeab688859090c91609a85f207b825a1ab81ce0a5854607c96f23779b762958d32090842e109841a3418162573a152542857e31ddb56748424317c86ae34c96f20908d2631d88d226896b534ccc1a3048d128bd8b9e57384220594c7734988ce23488c277d96b66ba894e7998a42872a34a8aa42431ab85f25bc8a7e3998c0634988ce23488c277d96b62e79aea26881ea57381fa253842225b897679981562909e8507cc5f209a9b763b886ae07cad6e3eb96da236867e3798c763498d1e23388d22308b2677d96b66ba86ca2648241245c1ee09685f215182964fda966245918244786ae4788ee219f8d324ff81f2b5b93f22638f153ebc9bab5fa056a85a8fd3c5ca2229b887e349931e32293e69fa9ae934cc6ae3b8867e17c93f6288899e29b887e34ca4e23068b26349a31a10995ce4e34d334fd9df6b55889a4f94917867905207b85f215193f628891e20a282120a58e52295825a16985a20d3a41a4ff89bab5fad6e4fc8de6236885a4198c3a1e489168d281f22f7a056a858e3507ccec63afa4c907bc5f215191fe0a285460a58ee207c81ee0f4867e78d41ef17c81ee56f4c9f9cfaa123978a6217c81ea573910aa00a1ae4e48b1d0a5c2969cfaa1239785460a2825a17c855692a8dee2d08c9e0d49d86a52a96226e8ebe83a932234c95ce8788f16110a74a75282ea7c24f174e3826a54245570968556442a1ad155c5f24be85464fd81f24feaa124ee87de0a2835232093ee43193e62238f163eb9e0615585427549c4677b50c79a0a2fe98fa8453ebc5f24be85464fd81f24fe8c824fb8c3aa8493ba1f793fe2678a4e0a283529bfa73e182888e1c58f1665a8fae424a2764319d3ab1e4f1717c92fa15193f607c93fa32093ee31b8c7a9cf8f1609687de4ff91e2397a5562338d328aa9df6038a3d64fc52fb9cfaa1239785460a2825a17c932609a83521f792fa07a95ce442a80286b81fa4e4ce3226b9317007800a07052fb5428dfa4be4d33096839642e95ce055910a34ca1ad1f7ea121f7a73d175e8ca055429715185f24c5425b17c8f36096829608f93160a5826a0a5825a3a58eb23cd8f4a1a88f4e3aa8eb617c85a6638936e63685d64e098b626b9c0a90ba1e60e5806a06a924a03581554e0e6725e345d708180e266a936e23889ae702a1e68fa81aa49280ca81480c203c9baa62282462fd9931164c0caa3742970968eb23cd8f4a1a88f4e3aa8eb617c85d64e482964e0859166ad8b64dec19e28ba91e8b742970a5937a164429715c8295164c1da09792f21e381ea01680660e54297076829607e89ae26d977e5d28b321b94297076825e9a3829699592f26fb85923754297076825e9a382964bc9b550a5dc320a595cd))) (q (q (ReplayFast.packedGroup 6 0x447912244a90523f0916a67c85963958e5a11d81ea82aab8606481a65ec823a00c8b32a6180ea039807633b8bea3118a75418c35212585f677049cf28891fe6028e5237991be267acee60047272738e5a29d81d21c990ed276c8a622597b288b97e520cd28e07b94b251d827208495826c385fe0768a222939806393973a57e8636b1d835249e905e418980a44b928a600899e29b966e78c9e166588f0a2768f1678a88325f9528b4b089ba4a2abf64558f3a57ead5a55385fa8de558309c8212171973a57e927a6028f32865896a17d54b307b8a2547fc63e1839809289c27209a943d07bd28e51d81ee47f81da199825eb1bac6a289821228891da04e966e480899e5298e4e437983a29b911e4489052861a43a67c9639529d8be59086360d4a755480d8ba631963e18d9ae947fd4764a381ee47f8a2609a94a652a899e48094ae3938a22a9b91a246d905244b99f229b93c6225a98a5225203a849b8e4f150474119e3147fca26a52a9622b48f3e0848a2209a94a6480acde95493c618291fe6ba94ad47fc26a480acde3cfa8fa92b8d422d09c31289cf42b198a263d08212288826a52a88ce2179a2652b93c639385ce5c19e661ac99f241790523f391a207a8e8606485122f8823a47f80e20e54a2769aac6a26e826a480915a6fb41ef51d928e07b8a2652c81da0848a22476a18261e98c2632899e378986a29b91224498fc243ea9ce56081ea82a8192612a23615c96ea85e81a64d3812aa7d586b630887e225986a625587b47681da28894f6267a162474912e29b887e61a90de60e586b86087a204ea6a269182525b9c21e537803153dce5228898ba18f8de69f390de61154b351d8a2209a94a652a94b22678dde61a8e5218fa7ce4f1987a46f534b9b18165289d28e2179b5651d8a2253d91da2899646adb863662590de612a7ea4479052b1e4a2721788ce0848a2218fa66285891c63f0a27686181ea064934a1738a254d2c1da860934a5b9816606c81a68d954f709a9b560848a2252b94b218fa16217391c63f0a27686185a23a1931f53d81e907bc1ee4c7acee711534f4d38031711c26a28894ae52994b2587d61e85841ef4c78a4626eacee09a94b2394826a48094a63d28a2218fa6623799e6607ba7ce369a3a6517531f09a9fa2169ad262179b56288acee18288ce19f94b252bac02928948a47191d2861912e3a1a7ea2f8931e5175c33a84826a79993c65298352112847276e5bef1809fa16f7c67eb495b77912a56637798b96d5ce5239398cd6c8c646394ace69055b0f17385b26015aeb90ea502b1d5ad718d8dbb9128e52b39496b34e8d9636e8e5e298a92e3068a466f5a98286c896a899866e1e9aba628382220da5a9304eab6567cc636b1e5507306a96d4a3d5064a3591707fa499541c26a50691da541573b233a3214a3d4764a3950559dc1da6a4ad2d4a3c26a50695d628899165dc991a5dd899e5ce8a6e447912686790fa267928e470977eb1b977aaf19676668eb869c2573b22988965cea22e5d6591b288ac6a5df91c2474912e88c90de5ce591709a941a6459776575991a1c8977d646cde228890deadb973ab429759645c26ab3b941961ed45e225a20e52241472918da605158772b68aee38e5873229a2e561bc8c6ac7586b2678de64808652313a5ea21f88a6225945e522986726dacd61eca71960dc26a52c57cf09a94ad5d3c26a52956ab37b8f2955fc0f28c4550709c971d51dd50661e96aa61c8dde61a899e288957e51d81da5d38e5218f91be21fa0aa60d888e059813a61956ab55facee51d5507541947655fc26a61a550761a950609c97cd541d74eb1b987661a8a1e076ac663d081fa61b89b6b219835540c4228534e7b3928de6073865686491c6472a18640f8e7a3a1aaba9a253272fdaa814b8c1b6492524749185de16c9685491d66617396a9444e6a21e899b5443cc823c5c13a23088724438a06b014dff157a72934dcde25b74c9f542950222695050e3d2e2327838e6454c9f6469d0d301cd3637f485f8a2885e4c981ea3d3a4e28048c1a89483966689c8e74a81f22338f16349a92e2919b561ab8c76129a76a166881682087a63eb957e32795cd217c1ea6d58f4e8948c061ab924607c99f26c39b22476885e2e79ae936dcdb66b583ae4444db712784a69d94b9f0329a5d217e12a0e58c76723a932157805a9caa3fa129885eb5b84369da89122c18db62e75b233d3a25207a8c061ab92466c883961579a5e9ca89aea74a07e19f5b233d38c0649186aea329ae96c3db0e6bb99b60b35b0f109840a347839666da89167ccf4e89481ea30192461ab95ce0d28b122dc9aeaa4c855e697a72a67ca34a03280ce1098bde8aa5aeb055a0360e559f366d82dd491cf4e1ab8c0607aa2528048ede42e80668138d2e3478a7a573aa922308c9f1098c9e32e44d36c39f1e73a84d27d74c0707a8f4e8948c0667c9b563a7934671c9a5e0ddaaa607c9aea4915ad76b59cb20ee9ce1217db22) (ReplayFast.packedGroup 6 0x6d58212ae19202308860a1a883de85891c689d99f10f7db560848a3663398ca61285ceadb899e226a7e2625911e7469386414997a0f785a1308d1daae19202076a1829a3825e1a9812a169934e1918c21480c4ee477878d43bc2121ab86b218284ee1698c21418cde699896e25ac889a64d4cef63398ca5c196e9308d27aa8b98cd239c2e610e8722476821262c98b658d85ce49e443b0b9885e10e95051f7c8c2a91443b10e8ee2553855651d88e609a87de9a448e7528a2721f7dbc6471443b23992be0b9855651d8f42686ad1e10e89baafd8cee37ba962b56a55a09a945e4f193a298a889a76b443b155947610ead561f7a5b6267a70e448a186a8997cd1f7c89a09a945d10ed8b256cad1ea8b96350b9c2e65dc843a1f7ac6e6308e52076a656b3b963ab3a9b751f7c2e65dc98be084843a076855651da65657296390b9c43a155947628d87de418976eb1b977e155947622881da995acee0b99776313899e377a70697a911e18290be308825d418c55651d87de10e977a076976e22890625df92765d6920213b90ee5755203313991a48e9775418d76e076ac6a1999776097899e9c1911e42f8c2303fa65604e82e699397591f7c7de10e855651d9062b3ba16253d91d22678c21418ce52076a65641847df15594761f7843ab1b98b622881da995900659147df10e855651d8a361f7ac6a43798ce17395811f7c43a15594761f7920219998ce58698c9480c1da995821228d966e480961a52947df62d98ae4cfa70aae187dd10ed41a541948a10e855651d8a3652b94a222894a2590a5b6ae7a6624fc56438e394a152bd48a10e826a4af855651d94ae62bab9e99896d952bca36a8a91c64748fc23f9a71603fabe1522d41a541843a1559476522852e52b548b10e855651d826a14b98b110ed506506843a155947652294a24f1963f228900552ccb3634d548b58f948a10e92be09a855651d96429cf860a4cf81ce914988e52c900703b85c62fd835211283ce401900a41490b693a99f152cc55651d887e61994b1590c26a58d548b541843a522563f09a98b5586c5ce2679f2d522d2be1559476522826a52b93c6572c636a8b548b62c963656caa2d10ec43aa8488e760d98b510ed54e155948aaaa813e4af94765418a36173941a39395821988ca210e88e60d3a64246891b6414912e16895b27cba9d6267984556cc63a528558362d984aae6a64152cc8a2227983d522d4b2623826a52254b352c954f5f398b152cd2be51d950652c8a36173941a1e58bee990a48e46891b624e90be42da291541e77e5db54b3221888a62a541b5d398a94b0cdee9fba4614afc20608494194aecde61bb4a032798a023b4528f03bab25456c5ce7cb4cef26e976e4cfacde456abf658d8cee5b649cf0858e521928c3d155c5561ed80ea5db483722d8161155c9ce15587b603a98aa62d821220d86b23d38f5262c98ae1738dde4a394a243884ee1a9528f1ac8f5262b8dde3d398b228e85ce3948212192a592a8a8d4eacf91c63f0a27686195b120dc7b603a89ce62d855662a88363d386a23d498ae4a394a24cf8dde169821243895c94a3cdde62c8a3a1698e52084864aa8aa592471ab3e89da1861688e860d38be26ea904714481e920dc7b603a89ce62d855662a883662ba16299891c65b6a18654198b2586a31d20dc5561ed80ea62a85a608489ce62d8dde43896363948a56233885e8c8ac0262c94a26238a3a192aa2a47191d289da1863f985a23a1a7160e2999a7bb883643d49cf15587b603a98aa21789cd33bcd4275d9579273cf421ed80ea62c8e4eb47ac6658d94a267c905e3f9a71626fc8ce27346ab1aaa9811f7d6da62c8a3a378a67e15c94a2710a5a1155c7b603a933e26f8cee62d8556b378f3e58d863611283524a298b21f79de133bce529989045155c7b603a98ae26f8cee1558f36a848572889963533bc7b603a933e26f98b21808e4ea9b91a241499f258d866233b94a2489c1daae1814133bc7b603a8e4ea9b91a241499f258d866246c916a3f58bf208489be169863a9c585a203f834ea62843a6238c3a33b983e232816543bc14a097504785881f2471922662c4cef224a5c526fc7b603a85c633b98ae26f98b643b94a218eaa1e58d83524a298b22918f36411528b0848a3a6ba50ef62b85c64cf8666b1ba68e62c8e4ea9b91a241499f258d90ee5b68dcaacf848211c9f3126fcde208485c64cf8a5649ea162998963647191d25b68fc23f990ee52881ce9c580fe07a81560648166038823a23288b626f983ea9da63a62350ef0769dd613b814208781b2751a9ad33bc7b603a90ee33b51ffb04a4a943bce52858a6625b691c6861aa6eae798b1418d636b3aa44933bd8b63cf86b120cc60e16a847220c869d276c25a1ab49cf03f816520ce03e16741ef6738985050e68e050825d03ad4b207b928e51d883209c85c6076821228892c24ae92be5ffa18227689ceb6695fa59b86361128352418969ab3b98022678a6e)) (q (ReplayFast.packedGroup 6 0x4fcc99a9224dc72bb8dc5300cc023b353c7220a5ad4e8ce028f849cb18389c90ffc83a0ff9c9d4d6c1da3bd53578728b914d3d57e057404f09c804d39ac8ce83f404f11ba1a2013846eb0f98ad38bc7964d34a772a18a9e29d4c933cca6f52dace6a32446273ce8dee2da8db2362a1b2645446f013846d16de502b1c446f0998272189827209980aab0f93f611b8272099ac3e02a8f7e52f93f61a0941e16d80aa26e818516dc5fa16d4627b3b94a1174c6261744dab92fa0852dac9aa36a8b6a38b534f220a4052d5cb822d546fb06d86f94cfcc52adc435f0d797894c9c9aa36cacf94afcc829265283318ada2a024d8330e8d8148ed64a0ac958547cd6220ac956d462c86e08a51578879189413d78e0d496553dfc9aa368a30939de12e30945d316c85d1294c1ea069ab86a6f81660aec22a9b142b7294a4e5013c2720ad804e5bc82ba9989785013c27201382b616c9785396c2060849425013c2720ada1a20ae935e0138a2e1a09786084a1624718fc2ae181ea1e38192069867236ec23a0389f0d0aec2b6013827263842b70ad82bab3b826609c8d8f4fd8d77998941d2d5c8d2b3445773d19f150adc266b3b82b615da1063d185df4429f1515dc5de39dacee013a9fe1a086760ad88f22d5906215d845a7a44b5732f82e22e1834a17f9fb669c89421d087568449fad29dcb561b0a57208a49432d28933999800120cc62e18695d90adc2b620c48e71a79aae47c42b709c89ba0ad804e0998932b3b93ca18b8dba50742b70ad8833b3b8272239477b9ca81550adc04e0ad8272099acee4fd846f507a66253042b70ad85b209c8266b3b941d0adc9ba0ad804e09c826624cacc2369acee5079206a7f8212394a1621de85d247193a689d8832167910a398846d24ce07e53049030458faa413483304f89baae1a07a442897e0778e3a00c8e8e325a0911dec6263799206523877a475907a11993a6ae1a07a4429f0e9b181de454816655f88d5184ca4687745d38ca84650adc2b6363435f99896f50adc2ba01386823d782b50aec04e09c8266b3b94c10adc9ba28b8942353a26d024e5be240404f024804e86841d31cba915013c272b66923a024964e11180925e1861208493564d685d2067915628ba74615a869e20c893241a906e3968e5635d90364148fc240a855a074859608e84ea0ae82b6252835e0138f7e29d523b455809209c96f1480cc828ae51bb09a94c53b5ca46397a7ae3b58ed2303ab027cf5157024a1a20248272b66915646ead9a593978663781da59b83524808f327785203b66964e5e18352076966e77898d2b66964e5e18352076966e860935e07aab8681f81a61e3895a00c8f0a04aa40a281887a6268c5277651bb0248272b6691561778682b66964e5e18e7607685fe59ba6d1455c44659351172dc834940cc13a7834faf19a92829a3822a7264f273ac8f653c8d92a7b24a273c98a263ca46873c98f22260959d181c96e81440931a18e3e3ce8dee1a080929268c6e3218c82afd998e33d8b6a08a8fae181502700781d694c4607181829e4e4a5626b74e3f686915536bc5b217797891a1c2721a189ba81f88e709994b51a1c2721a186822398dae23eacee19b493727f825124cc4724459032409893624cad7136bc68623989ba37b8e3636b8e3eb3b8682099920619ba551363ecee84148e71a18f2eb3b8a2e099a1064f2941e08486126ba4687118868609c8266b6688e650793f615a84723634e6f709a12a7a24d8f3509e6d239c9ba37b84967c58e3638f8d4e36b8d8e23985b21779201239ca2e0998dee48194be507a1c6239860e3c691ba39b907a3a384664e94687b668f2e1a185de841468709c84623cbad9a8418266507821239386864fd856a20c4687b308f2eb66a106099941e3938212481868228b88da90e8bf217f91a27af8686660906630b8f0aa629ec2523ab86211a6c66f0520359e9f165e248e7ada8e824a48e4623950ef021958d418c0864ec50075cd97825cd973e5cd88925d74cef101853e165446f11b924d308c13a9444ac704e9841271cc5221348e7871a4a9115c4560b997fe09c98a9115c2e6115980209c98ad115c8e609c88e630896361158266528861e15e8de25db85b21a7907243ea23a437983d074c5b2084861e11ca06289084ea445855a16581ca07489c63958e5a2b182ba0d7823a0138a75027c12a0274c232398c220b982725288de215e81dab6698b65dba98e47290fa88ea0aaad74c2309988e5289ce5e3d948e70b98a2660297fa03a899e9c1911e86788e657ea44a5c748e70b997fa03a8a26602899e9c1911e86788e6b65aac65c74a270b997fa28995fa03a88a20b990065c74a27b6688e70b98a265fe427f851827d1bbc9b6ad0455715fa33510eeb6205943df2ce93250b9c43ab3b83de15594760b9843a5db977637887225df91da57586eeadb97590f7c2e6217843ab3b88e60b9843a1c8855651d91dab5583de28d8cee418a66256e43df43b91da) (ReplayFast.packedGroup 6 0x28e9a8e616814216c91863f0903f929823916cc9a293f4143038ab91048d6fa530acee013981a04885b20b94123638804e60694c2076936e9f4814215c978e11c81da413966e5958636165905a40fa05e048a12a77944eb0a084e941ccc9a487506fa6c978141ac5723875003517877d3c9cf263138c4a57d4f275fb8c625804f13af9971936be12a7c74d8f3928e4e5e84c671919281050c65e05049cb638978699896f1239cd923c4460f1619581174ce4e43945b35e396fa99c98e111bc65e559814a9ba444735982bf28ea28509cc572560404f09c804d099e6a24d3404f099804d048c9aeb38404f11b8a560af804e111860e50785b20848e52a6391c617494be36f94a22368a2e43d8792507861aa338ee21a0867615e99a67d89f8a3ad8e9607a812220ce81228345d30af941e11b861a013860e43285d11a7c9ae238861e07e8976048460f11b82be363446f099846e16c82be50744df314933e1c58892457905242fa6eeb1e446f09984de0af804e11b94c2378857a111883236f94a2265941e18388e652d84621a09eaa7a39e921a78f263c290727a79ea243e8cc238648e7442a9b520cc4de0af94c21118e5e298920601393f6507a67252888e22908122187e2ce4b881e9111c04e0af857a1a093ca187866e1119e91137c26613782be01394be378857a5079076174c0aa52844df099804e0af94be50789ca4fd42bf09c82be20c804e15e84de1748136076a18281fab86055895a2ec80fa2b18229174c4de909820227bad961828136176804e29585d236f88e6394a98e47491d641e869ea66845a561957a5ceab6e2368a2e55ba61255c48e7b65860a04d81da86085da013952e5db845a28b869e41b90728bf90fa92d973d174c5da174952e1168dad137c04e15ea42608089eeb65860a04d85da37788e60558166038887e1378c66394a98e99891c6475a27642a907a168869ea66838a5bb973aadb96c6b2b96cd319c13605981561a085f69098a0a27b81da860804e11b929259e95825db89ae9f4974e70280fa0b0a362a38973a201833e93d8ed9137c35e28e84dd174c04ea6391ca43e8c6656385d292d98d68bf9855319c04e377846e28e90da85a8d4e8ad845655ea2fe92d983d239c04e15e81da37790de239a98e99891ca5429c865ad48e7013964a59e44df0138dde8f2a16a4718d4eacf8fc226b84de87948330af8ee2076868220c867286084669a3825e04a813a23995da998967656f48e7176804e377ad2e15e8c6611188e5319c04e15e96ce560a10a623446708a813a0a29a450afc2720af444f182ad950afc2beb6685da013936eb65a42604d860a281844eb0f98b62658a2e2ec959211998da5ce87de8bfaa0a5b698a12ece4260878136076a18281fab862569f79113e426087804e15e978e1a096fa17d84827c142bf09c82bd098c22209842bf506844e0afab1211385da013846e5b881da59b868217d81ea82a85120ce834a2c4ab1615e8c752c7ec3e11542bf0b8941a076966e176804e1a08cbe5ac85f615e909a0af8f327a3992a643a6c26f942bf9d4963a1119eca47c8de215e81da299997e6929eae1a78f0a3c1906a41c9ec240d90fa0af9d5e1598b1e91089aeacf42bf2ec807e2c083f60af9002319509b770844678c95be5768f322729651113c44e49a85da013909a5b851f3183861e576509b11b804e176909a397868217d8dbe1158a2e076926a15ea18247c906e182ab0547cc1da49a857a82a9d5a2e8923a9ef9e99426c68249a9099113c04e176844e076966e5d6910e5678f3237e8dbe013857a49a868282a9d5a25a91f1567c04e15e926a76f444f17681da59b926a1a085fe770804e5d6959e0d4844d567c04e15e95da5948de241d935a58d51f3567804e47c977253a962a58d8e1258557730d482b254b4dafb0f8dae5db575b49a868217d96e1506d656111904e50681da59b868219c9dc55d3e7d2af4573755f81695bace067ae434314483415b8c57a7a356db38498595acc1ea069a07e254ab86076a1822999a1a00ca40a04a89ee282815605988ceaf6509b17f8f667b2506f37889961a7906e41c8b4e43e8e1a2c996b2561909a9ef56b3265846692d984e426c9b68eb819206c81a68c386da9204e132658b3e1b28882426444f4d6976e576952e0ac844e1878dae3cc8dfa75c4daf013899636b978a3588e11592d582842976d591ca3e8ad5643346834958ed65227295d9586c2b215655d7392aa6d572cb4277143cf03b8bf60f355bb342815d56cc12a874559f28b8a3651d4467a73a0c21194e1315ea356384558328b819e91a507728a90754e8d3a2b2e554f21aa6dd39ac0f239a55071419b8953dc3ba6b344331978431452c85e45254af80da62129dc6be29d524f37a924d142c50aa8644e301184e1529cf3e69446fb26b86f922ec0628d747af22e87ad11bce0211b548f31e8c6e320822a2a8548b220abdd458ca32458545f1aea71935ac97635a541b20ca645)))) (q (q (q (ReplayFast.packedGroup 6 0x2afe0027b294a27b2a00212b82e260e8cbe3328ce28019fea2c188ba7f59a8a83387422af9bd24559be52afc0462af9d6a3e290822fd86d560edeca0139d9e8008ffa6f493820178ada60e92d26f9a13a986a00607a83e6069a6c65dd583b8009eca3fe9bd26f9a61a0548d253fec04e0b883e26a29f7e0e29e3211a901e3fe9e56801854a958841a7f0563b58e9dfd60dc3e65ffe1267954f1ba7b8f195dec34612b46871a198255ddc04e58044af767977a12b9ff67b282fe013a00233797755dedeca12b9ff60bfa0022aa8d2e32f9a8a4e0ab5a233a11a7f5ab2a5de4ff73fd9fd512bdeca80083ba0eb9b7ea319d1d0fcc4ae0fc57cf199921d5dec0462bf57771ac95555dcc9eeb67576f01fa7c95d6c3027dc574f0a7829a29fa5b15bec9aa26ca1115bcc9ea91756ef27ba4d9134cbfe13456e3013980d5b6c04e57f56cf2b6a1550bbdd8e78783f67f842eb0baad5e75f42eb0ba82ee70f9ced0bada020ba9a6158ec53e77a432358e83227db82ea74456c75b19fca1d69a755b1c74e1d49a7d5add6b273784a26fa56b312784ce70b43239e796390c6c31a7449a020cc9ced0c6c3220c6831e69f43237db8322698564b0b482ce29e800a0a8563b7649c7e0c79d7d58dc41a2da562b328822a106a551362cd8a6a8465718f865650844af12b9bb60f59bb112bc3da12b56171d59d6956fc05e01b8825567ca960dd55832eb83fd55ed57a69f83267db557b0cb832a698526b0eb9fed31ac75649a4b032c08c6aa0e556711a901e3e380a1374cdd2341554f1ed880ea359fd60b887525538d5e7fd554f01182e20cd9f7e767807e0298f8a42086d62b0a00a14fa0e67cd54a30ee9b7d506caba6f453f7157954d4f2c0d684353837b2a0020eb9d1d4d5cce62d152e36a29fd6aca92694a0ccfe91d526b0118ab275aa666a13523b330a84947ccae291951d70c99f7d45fcb128df516357f82b25545157218a0b9436d7d25fe86ca5ed509baca9ff50d7d09a313835d426d8a2314965541ecd62a80477b50d8bee513469f1a7877a635482383c881620880621c2907729f8aa541bca822a58c25413cdde392917d151c5466f6837e862503fa2394353f8c57e4e549d728baa8e43aa16e3f491ae08e89d6ac34e7b013944614b943537cd71e5ca8d625cb4dd305b990d35dceda2f59391272c0caa77490f29f83751decbf6621469f2fc8bfe61f45e7016ab9116cdadeab3a5fd134c0ee6dc435f3129629050c3aa6fd40af1de814259e821249c80ae858927a47191d256f8fc23f991da4fda71603f81ea0558192038a72208e96c628b82420b9428707c860109cc8ce059414309c877a0509fa202bacee35d86b20818f4a41b8dd20d741431de827226e86023d285b205081ea573a07a37c910a1ab896e07585e64c8414309c877a1808f4a02b90ba050828615b9d05111d26e0a64273134877a02b89ca1a781ea84a86a618284460d7827284daaa6415a04e0b99c720dd8d6e96742731ac86a644281ea09c833a0d284b20b98b122438ea2238932210293911a7cdde15c95820b989ae050828673ba77a4558299134c9ca1de860202b8e7a13490561ea82e5134c60209681ea84a9f021ab910a573885e09c834a13482e62c4890e3b08e9a3afaa9623893227a99a8e9e5869d39ec60209690ba15c9d060a18143050952d374ca3a2fc8e7909ccdde09c491f2a08dd1241c9ae8879ca91dec0ae013969e05097211bdc49e6c6461f745849e7ca461705fa729050c212a6c41235a486ca5a340af013812260696fa02b81423d285b20b9819e1ac96fa16c8f4a26e823e5e3aa9a350847270e9f1e7d0856e19f959207e95ce07585e7108877916ccf4a26e8da27028d421344143013981a02b89ba5be82066398a3a05082e60678d726fb98daad191b63f3a2ee3f88906b58988a1b1985a2328615050d8e602b804e60682060509bee636988a2ff80ee16c988a21f889e8bd985916cca3a458903d050d36e46386fa0aa8142090e10a07581de55f41434db86021878156035a5fd02bd6fa013981a63880ae4e082e502bd6fa6388142090804e60689ae2909c0a02b988a28d80ee16c825a5e3aa9a061857216e8472b15837e73a45b3636988a2fd98e25be85b201c85726d380fa1ec98a222287961f685e642945b326b904e07e834a077833a4d582c695f40af26b9c0a4db96fa02b80f218740af1be9a8e26b936e16c8d4e90b891e1bd81aa41d825a02bac420559f0e63f95cd02bd8e2636985a2cc95922e880ad41ddade1fd8169413d8e2636985a2cc95922e8828674445b36389a8e61685b246085e740da62e5e34243013885e606414363896fa013981a08198e628e8d6605082e6372819e090a2de62290ea85b8fd246b823aad18e7e03898da2f883c6adfa21e9d941435be98e26398d6605098da17991b646b8fce43e85b261681ea6a381929c89889050d6fa63898e63598142622ad56a96985a46b90fa16c41435be98e26398d66) (ReplayFast.packedGroup 6 0x3938a3aaf391a246d905244b8fce88c954e19981da860825e9a390de04a92fe00c554fae18212483946667c89b607a93d2afc954b0648db94a2ce4e0848a3a09285a6634935eae1a70a52e863aa9b928a46891b659390523f38662168834e513c1ea4cbc5a6064851208e80e24cb52e315faafd48dc19206ea17e0b950eb06481baa5382e5092c24a3d081ea06e82e635885a6064851a144a61e27550d759182e5092eb86435824a48685a65088bf248d91d5435c6663f4c1da40c825d092d2e2513826aa97860ab4795da07381ea06481ba0b98206169aa8e43590ea3f58fd2092a72203f810a5d4ab665d7544f02a92e2a97860a08185a60b9a4a651354ab67ca27a8af544f3588e4e28eaa8e43590ea85b90523f491ae168a80e08e53579638b1a27aa9554b8d21a09a97822fc91d61699237358ac5239f521b4bd91d702a82e528cca329234b6b3208d252c6cf42321a58e198a5962da89ea2c651571e5915516ec35216e515728d80ee9c88bf69165067393821241942b722082b6429a095454c04e60a507b01397f53fdc04e6084fab013944d3dce9fe1a14623509862252a4f6b2fc8bfe51e4caf39485a1329c04e50f4ca30139431319d1522e38f6aa4e4b9355f88292d1d55a0019395184d07a1844a733948c65280c64a19193c125eca7e9b5490f61da139218e166aa74687a17a85511bcc3a11b462328aa439024ca2a024461328aab0d12bca2a35889968ac442f581960e58295fa28a83e3265904d0f5c6127b286b26a2804e0f883d6767842a801842e7fd832e334955510bc3e218483d6767841f023a8910f5c3e21849eca1ac9a8a01384ae0be955610b9ff63398cd27faa006054841e53883d68319e3110bc6b201386126a29eca0be83e212b8ace10b88627fa442f12b8ace01395527b2842e801826a0f9939604d94e10f8c6127b286b26a2804e12b83e21889ff60cb9556334a00680b990ea359929188deca6a291d61889fea0f886127b286b201384ae55595523358896801890e552462318484ae2b383e22c48b9a1849eca12b8ca2232a8d69f199290f8da8a6f4807a1849eca1ac804e12b9d9e0be95560f89ff680c8ce63348ffe7faa0063e5983a201a8d691d9d1e2b88042aca80a50f8da8a7b29d9e0be86b201386126f483e2538921a12b8ace2e48bba2c1a79a3dc86861068a722809235184c6121889fea7b29ff633986b20139a8a1d697ba1e0980e12b897a5fb88869ae97d525edfea7b29ff6339804e1d6897a5ee461318484ae2d18336a05990d2d1c4ae2b386227fa86120b89eca6a2804e76788635ff954e801462312b86127b293ca054992910bcbba2c1886210b8cad184deca1ac9a8a01384ae1849ff61889fea339875a60397ba057878220393025f5872ea8846231849ff67b29a8a6f4807a0b886b201384ae188a00633483ee4b8980e11a8ae21fd90163e7984678c80ba09a810d188c6229db84ae2ee9841188c6127fd9eca6a29bd20b8804e12b9d9e82d83e22d193563349fea8018ff691d46136f482e27b286b2013861280183ee2e483366438ca27fa8cd61889601328c4ae6438bc62b38d062018c292e4deca6f4a0060fb84ae2b39a8a01e804e767a83e5b18ffe7fa8f963ea957a2e48bc630a88066e09b7d2e4c4ae78c992a02e880660f46131849d9e0cda76e64346132c184ae2ee8ace6f4861246286862a88c726818c02455a06a0dba08a3288ca51a1cb0612b8bba7b2992a643962a31c46137b28b0612b8bba2b39a8a29c8b9231c9a0629188061fd86861848229611c4ae2f18c29610deca12b992a7d5990d60fc11620b88d560eda8a6df8d06b0ca0f6aca4a034628bba822872e21b8a029fd4a731d082fa12b876e55e9fd63e18f8a011a146420ac1629c86d61ed9a055ffc3e65b1554f7b284ae986a476643954e64a441f1078f213fdc7b61fd8ff55b1ccd65ff557b1d0876e75a80467f54f0f5b195792c6c95e3c34a038158a01243cbba2b38c722c6a79a3dc88be90489b246289e624353834e0889a22197ad58acae69b0962a2a8577b013a83110bc42e48d5637013981d328cca208a963558aeb3a300557b7f69a7a1d59fc5462c6be1b091893c6cace3c650872b38b8642154a3652997e0ea9925506dac26d988f66de53835ed88825fa4f1b8998f19455cd86300490f815a7251a1e05690344af12ba0026f99eca1a1841295894a11a1c6b24e084ae1a183367fda0026f98d1e7b28cde506804e4b483367fda0060b89eca0fb92e25dd8af2102a7127f0982618f97251a1d3826f9a0027b283ba6df80ca243a8c1188c04e103840a7f09726188863e1a194453fed57a7ae9e8e0cc9a492d8ca7a29fa1020b54abf0cc9f7112bc6b25dea0027b294a28009eca3fe8ce27fa8cca80184ae2af8b7a2d88b864e09be673e8bd295888b658a8ca53fedeca12b8abe2e1a0025b894a22e3804e2e197ba7b29d9e80082e23fe9bd26a29be698681528019fea0f98bae2238b01)) (q (ReplayFast.packedGroup 6 0x615899242487121c5871a1c7989e045886e21e8fa221f88b630e91361a78b2e33a4477594936a13b922510bc14a092842e5e3824a052842e11d824a052842e168921a63845a310b824a05298da02a98b60848a3a393936e169aa6e46891b63f590523f3acee530aa9a9c585a203f834eb30944e1a8884661688fe622a07a0778c4f55f815511dc04e606417711d817512bc04e510442f12b814a10b8c4e52d484707aa0aa146a2d5085c1ce2368216264871642491023f788469c54c4f5e08a3a085864a169a1624718fc289da18632b931eaa744af10b814a12b941ea8f95d512bd5d696991a110bc14a10b96e2052842e09297824d698aab3b98d23d5a966432442f10b85fd11bc04e5c8442f052846e575a16610b446f4d682e628a961d10bce4a37991c2495a446576846e5d7414b10b814a12b826a3ea442f092814a12b842e113c04e60c442f05284ae3fd804e05284ae5cb814a12b804e288acee60a8dde394824a169935a43797c22298b329f3922e113842d052c4ae092814ab62814a12ba60a0928c4e3d5814a12ba1be3948a2209a9ad653493d6377899e1ab860a9f391be51a8896aaa9499313c14a12b824ab62814a12ba60a86f80aa0b98a162638c4e394826a48493d6ae18de618facc2320d1be9b1887e059414b12b824a076acee3d5814a63c97a6476966259ba25d052ecee12b85a6052979663a821237790e24769659052c1da3bd82e6320979e05295e6112929e076ab8682a878e5d1860a61c414b992814a03fadae5da4c830769ad613b825e03fadaeb65813a58c4c4f169a44a3138352112864647191ceb15a2764048ced2cdc87e46f48af5ca8df2b239711195d436883943912bd3f609284ae1958b36b3b8e7a41380aa0b9898e3928a1e379826a57591a246da19e44b92563b9a2329c1941630e940e22b94112cdc4ae195acee4a6465712b8b363208cce589865685891c6474a27644b80aa0b99a0a21facc2393826ab1e920a4f3ab864d24ccf28785a6858863e4718fc289da186aa7a17206482124908cad320c24ab3b8cce16980aa0b9898e7cb898e3938a1e09a9486b309216a9b8856ae191b6527912e1e8a4be88ca41251b4b3712b824a3d78b361a1a8e6a3a8e4e28785a6379a1629f391c68619aaa353a2d609aa0aa50c4b37b3b84af12b8b363da8c81413c26a5084f6b0928e7aa2585a6392954d39ec26a50b4c832cd84ae4a64b3712b824a28785a62cd8c8239ea162471a1866aaaa9e0b0826a3da4e7b85891c6861abce46e4c83b168c82333c26a5334c833938bf243a81e92cdc24a12b868628785a6a39a4a2471a1866aa911a0018b3639e44af09285a632085fe333979a5e492960768ef60b98d6212b82be15f865254c8bb25774ccf28785a65558e4a5808dde2678bf2aa791a246da19e44b8ee629b8cce4139579580d5d6468a19e47691c2578555728797a237881da3bda0aa0b9974a3588361320c24a3d585fe1698c825558de616986ae6ef84ed55ed35a0b9555739398ee553d23607a4c83b5d86ae32084ed538e15692a548fae19f0d4fdc68217f424b17f824a693a9494dfdc1e7b788f67be5377112845e5385373263a8694a6c26a502528b23399b548cc44276f51ffaec80e9445cb4247f50d72258c5248c50630139815215ca1e2154c832fc83521129de2a9a9efd2cdcd4e59192b518ecbfe03b8a3a29b912242aa18693aa6150b0cd4e35890d5092c24a0b0937e18e99a2534463b09282c209a98dd0b0c24a18e82c23d08722a57853a86f826a4f583524a6906114ec1ea144aad295f8166055801a2339a5d0b0c63a092ab860b0929e9c2a1bd0b0eb8618e824a44582c214e93769c294c914ec212ae1899e28885a614e81ea0648512ab4815605980e221f823a8278a6d14ec53a1a88b36076825e04e822a9c24b374f5906218d928914ec6ae19993d64b890610b0eb8618e8a22092ad9a19892122cd81ea57382c213f81a6144a9aa7c38c8210e80ca97e8c7614e9c8d2cdcde253290622cd845e15f96de7a688962288ba2526a176520511709a863b092978a4da863a3d0a95e59483524dc81ea57384fe1468512442a57e87d91160b2948e9535373594958e4a6c57e11082b2756a11e76f463b092936a635ab869c294be18e9652112929a07a9652073978a144aad295f8156059801a98f9a5e22d98567c6989d4a6d652563857e0aca81aa2e9d5918ed78aae1936a9c294be18e98d6198928a56381ea0698512320528b117857e7a44c839b195ce0b09f0e0598032032a5fa6ea424b092928a32097861c8a895320d28a3d08a3a09285a60848e4e4a69a1a1c8aa5ea57860a09a93d267c905e414912e468aa2e3a1947e2f888ce4bf8d265198c829fa94954bfc9b69a0a63eafc957d4a6c2123d0872252eab86a97a95e182964eb1d905e3f9a71603f810a62688c2320ab664fd81614a2c24a4a2929a5e1ab869c2a8954a2c24a169928aae1826a4bf93729c294c54bfeb86) (ReplayFast.packedGroup 6 0x4528f3225a95f6a2b95f10b0d5c619c960e097863e03f813ab4495f5039d0deb3b80be17c8dbe0c18a2211580e623697265ca97121128b324b290d62fd971a5c5813a1e88401039ecee02f8dbe11588da288830617c81da59b82c286090de0d580e604e82522818342100840781f81ea25681922b1a3da5f54403293844a88c912644a916a8d48c3a21e895a1c48de2946434308797ba4a9963e5ea8ac6537aaad039c8da28880be17c835236f90de4dc85a62129a0a4479122449912a40390523f08b4e43e916a0d080e618d8de2165a26a15081ea3869a2e06487568c341131128c528d440e708a821228880be17c835236f90de4dc81da860823e16997ee4ac92ae112a3522cc863637899f24b28c463108e1a1658e562fa81eaae1913614f819206980323e8840208e807603981110d0d0de02f85f22129a0a44990fa447900e0d48dbe4dc97ba5eb844aa73863631490d655084062c981ea0ab83410d5ca220d496365ef963e18d88a688c97da447905242fac7a27489c65fc813a22d87a209788723c29e4d0c1c0be17c90de076a182169977647795c657b8a22084a2324488fc207aab8606481a600c95b208e42c33d8867209780fe04e8cb20b0830678f97310c1cf26194a0190b0d77658395fab6b95f5092ca22293835239486460849bbe32b893e377905e89d97be44b90fe471a7ea1e48eee36097f1052c7a222dab7a9a8957d02fc0be0b090620b080be5e2824a639814a0c1835652f864a394936aa6f989e113985602a98b228b8215113d2feb55430705280be09282c2639978a3949652b41a27647186460c19bde90598dd0c1c0be09282c2639978a3949652b41a276471814a3798646394885ab368c3a3c5989d0b0c24a0b080beb62824a0b080be113824a0b080beb3b98f602f824a5e9814a0d596620d481da14e966e569857e48c42c34fd80be0b0a8860b0830611d8a2209a814a02f921250a94d23948dde267a9be526863e46f888e221946a4bf94810c1c2c202fa88602f814a0929bde169826a50a93d649694d10b0c2c24768a2202f972e394ad96437935a8c8860a4dc887e97542c317f81da02f8ef60b98a160b095e637980be05290deadb9746b4297690b0c24a169ab860c182c10f8d1c6b3642c311993061e340bf01382c209280be14598e2606814a0f8a9be628871a622ad5603b985a4f191d51c6c14a0f888ce29443e309282c202f851663883e2530978e59580aa75e98b64148d62468a31d145c2c209280be11d98190f8c2c209280be60682c209280beb3b98e25e38e4e052835659590de4d6853a61698b667c9592358905a43e8e150b0c2c217f421726482150b0c14a02f871a0f88e4a09285a61459786507aa9a8f282be47182c2861a6165d4451705280be1c6921a0f894ba85891c6474a1863f9aa269c589be62043e31698356437935a14e82e628a85165e1973e0f8952d145c5164e7964d1c6c47617f469f01392cd11dc476052461b30e8c623c597e9085c1ce37988da29582168ef45171698307084927902fc24a02f83061458e79168c04e5144517013830602f814a09a8e4a169940a11d954e50943070c1824a02f92a205290deb3b935a5d297a25df8d6228697565ce85fe57aab861e3853a1a892e254f451322397f10c1ecee17f814a0d5853a39285121a88305144c14a0d5824a119aa0d11dcf5211d43e32cf83e10d5c65e0d540bf02f85fd13ec516144933502fc4fa02f8e4e09285a6168847611e45a305284fa476853ab3b8e4e0c1459f07a8512ab444fb0528f5202f8e4e09285a613e847b11e81e913eeb861a8824ab6584661e3447b48dac5902fc14a11080bd0e4c40a0e44443a6f844111dc9ba442a8b207a444308aab863938a1e02a81ea0b981a62638de618f8c810d6d04a3e440bf0d6824a19f80bd0e4c3926b49c490c1c5a607a92361448c9a48a40bf052835ab4986ae935853a021847ab55847602f9aee0588ba6345891241f830502fc14a14e86aeae1824aa3280fa66d80c603382ce110851614484faa30a8c6a7180be39c998a685447714e84761ab43076d49c120c1832a758447b05288ce11d8165110c4426ea4477b12a87e07a92ee1448d0e6ea435b4768359110cd0e244435b052824a14e84660d69a4e076966e4d682e6a8384ee1a8835279a9de2358844248a435b07685a66408f52b49851a182835a13b4263b1282620da442f1868a010d6c3528b58d7e92e966e2d482d28589e12755ac4e4714357b5d813610c8a7607981660a39641052c14a10b978a052842e418814a092842e6398e5229598d60848de618f9ad6594847652f81ce0d598de3d5a41a47191ca4748fe69c586ae47580fe43e88da28b899643da9ce4248792563871221095ceab5989d0d5c14a10b80aa62c8a2e236824a639863e6359ad611d94be0738de60848e5229593664d885a685891c647291ce4748fc289d90f645a8fe632b859e1e4a7160d383560d6847a03f944e1a88846))) (q (q (ReplayFast.packedGroup 5 0x447a29a86794521a1a419100c0be17c88de3d1939613e8c990d9c0be17c826609a929a0848a2267480e6169836650ca2324488fc207aab860f8c1920698db90d9c26609a80be17c8dbe329929a0848a2267480e6169a0aa075836668291223f081eaae195490d9c89622886550d0e5a644742c326ead8202fa8fab308da617ca0aa260a2d607a904638e8676a178e963ad8eb206c84fe2dd8b5e4938d6a00c8aa20d99ae10a2cc8a3c5426701380be03982668b68dbe28885f243781364dc828aa6facee0ad8306b65860a02f85f236f90de4dc82c229b911e449a19e43e83429068bb292d951d0d0cbb2aef430721fa3210b0d7f25ca982e223ad190aded9618297be5c497c6378a3223948b35099c0be36f8a2203985f2b6690de04dad9690993721828a06087acee0ad845637882660c182c25c9927e2cc88a62ecabc25b74307b668de260992e62cc88a62ec955e5b742c302f85f236f90de4dc8e5246fa7ce1018849099d7ba5f192a65c48e5246f887e2128266ad542b75ca981e60b97be229ad19039c04e03941032cc9b3d039c10202f85f2039929a6748dbe09a8ca60ad9452a3e914a3cc944a50e896a50da8ae8dd8ca10adc0be17c93c20d482121698a0232b905e89d8fce471a41a51289ba15d917a05181929c89435040c0be17c80e64a68102a3e8dbe288826a11594464f0944a11283520ada0aa260ac9e6e195ca28942b711294322cc88a64b290d62f88bf650e943622d87a229188228e78816b619e45040c26a51494466b593c1039c0be36f81dab3b90de03981020b085f228882b65c4971e37883064528f3225a971aa2b97150c1c6725cc825eb42813a5c642b707680e686082b60c1825227b834202f8f3239781ea442851a697a1ae3b28cfe056430702f8dbe076acee43780e60b082b659b83050d0c0be3cc85f225a430702f8f32452835228883060d083e222387169fa9e4e447815241490be90889d267c43e302f8f3217c896a5ea434303b88866c58152793430702f8f3217c97e65eb896a5f280ee1b29b169379e410adc0be17c81730768672119825e04aa68e59d41030b080be17c937229385a65ca92d64b698025ef8a220d4821223686360c18e5e4528f3225a97f25f6888e1c5879603b86ca1f482b694a90a642b8e5641490be427a16e376859621388521d8a30e252817231781022ab819a1c943075ca863619c982e0978de632b813a89d83e25fc42c302f85f258195fa57b82c2) (ReplayFast.packedGroup 4 0x5ed428b076a0aa02f85f201380e65b696e25ed80be17c80e601397220518636a3e98122cc844a81f895a2b184de5fa414702f85f2039804e5c8869e6068e5218f82c236f97fa28b828a5108676051a9be5fa844e08597b5051c0e601380be17c81466048dbe5fe8a2e5c8863e39482125b6ad0652a905e5548fce07a932e16785d50a2c2c210180e601380be17c81466048dbe5fe8a2e1a790de5ce828a2ec97b65f497ea3849551101c0e601380be17c814660484fa606414702f85f201380e636f97fa5c882121a785a615d89ba3d1917a051840606497d25eda0a29c842c301380be17c80e660697221a796e26b596da36f97fa0b098122658006858944247290faa738bb255442c302f85f201380e636f97fa28b981a5c896e26b596da18f8e521a78da626eacc2b3b944219d82c2b6097b608597ea04f85165f490da1c08bf68038eb2b3c451755f883513fe7229698fbd13ec04e5b68dde5c88e52b41a2764718646186885911dc0be34e851a45e9bd5101cb828c9440321f934221243670d988a65c4436722588a25c6a22e5c5426757b83525c440e7013826602f85f209a80e60d99446a6f943a674844e50c8dbe3298a224a68402512a8ae9fa9436)) (q (ReplayFast.packedGroup 3 0xa9a81450a2c7a222da6a28ab82225b941470db836aa3280da2098a7e00382961c240e701380e602f85f20518dbe0a282c2a6d8476260a0aa0f397d10b0c14602f828a3cc8e5e17c82c282a80be17c804e03981460a28f3225a97d236f83cf436804e02f85f203980ee0a28dbe5fe8146a3e98122658a2e45297ea4e0a09642b81ea85babe90a2c0be17c80e60138146a3e98120a2ad9a433428b02f85f2039804e051a8fa604828a43342c3260ac9e3c7428b02f85f201380e65c896da0d496e21128dbe5fe8a2e08485a60a297d203b8bf60f3900a3f390b608e87d6064a3ae) (ReplayFast.packedGroup 1 0x44f6ae94f502fc0be832440734a8d310f3c57e586436f03986a50b0c0e61ac4147291a0f2)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(19,65),(20,22292118931989),(33,22590061096),(36,2292234640508090388),(39,13628778294407),(43,34138538044),(47,8883532698309253),(57,96949),(58,28479629388),(64,2183901753897947704),(68,6633563738852856367),(72,1885177543000644157492),(80,16239822922253),(81,4566454199212137643),(82,8318657934754962),(92,17480564432031),(93,14816678593964051),(116,27971654340),(123,2365622609268790340668),(124,34007775796),(127,66975412),(133,600867455033714377520671),(144,28642215053),(146,307592778234881328895008732719),(150,34560377533),(152,13080099372694),(153,7050091930091563),(156,63281806),(159,26745981390345),(161,25953658932),(162,4511354648157062303),(165,8918855859934362),(173,315037343432357571632673361984),(174,14179738656388),(175,4477021460659260),(176,67207861),(185,55673428),(186,12941584791593),(187,2198916166027973785647),(188,12674084645129765),(193,45956689),(198,15968194557993),(200,8175715909400617),(208,92601915),(213,82909717447415137320140537503708719),(214,160521),(215,8951010106334816),(217,3464366607323922490),(219,50691253),(227,14318928742480),(228,9020348206762124),(229,31720032396),(243,10915478738853417),(245,34422749244),(247,8319469918392873),(248,1342944682083781341902874),(252,6626366581143599),(254,1483950328793361601541135),(255,2021525393510518287),(256,2217218934891696398912),(257,12942122240038),(263,31316856463),(267,6767377869733435),(268,25949982879),(270,106635),(271,4257672156341887525),(272,2226315820208665969211),(273,47272101),(275,4113273838786324492),(277,33349019732),(281,34142510239),(283,50380858),(286,615307246628960342205055548),(299,25811271710),(301,12254117390896),(308,8316449897880124),(312,22279761463817),(313,17624978237493),(314,5554244293013824532),(316,8744182526005),(319,4473714723533844),(322,17350658451109),(324,2291113994891756343872),(331,8744180423227),(337,16240656590868),(341,2292129433137478697),(343,53552781),(352,4406377164338744),(356,11770663341188),(360,17480558378014),(364,8882985091811468),(365,26198914135602),(366,8322989448735),(372,8601768064565),(375,34426188469),(377,32400288389),(385,8811378313599627),(387,8330916686377),(388,2256100636117727288),(389,14592735259277),(391,2180108781720246972981),(392,3509356414796535226910),(393,8989158978988738),(398,8602976821325),(423,51216480),(426,9024755127649470),(443,14596365718148),(445,3211492670916545036),(446,55941765),(463,8424898512916102),(478,2327971456855651418142),(486,6697279020365365),(491,32408182473),(495,13352959550596),(501,5984763572326273548),(503,32400839855),(524,2309849960702902086282),(525,27836882060),(533,4405824854203963),(535,66446017),(536,13484358689142844),(538,62496963),(555,312561520096276701788393996346),(558,31327619725),(569,4620602327094556722),(574,17626476936372),(576,11018074760942598),(577,29583829157),(579,8777842679696013),(581,31724754060),(582,16241730285618),(583,33886689996),(588,48471494665),(589,28361698446),(592,4229835343810569),(595,29979923596),(606,17074704208584),(625,6020791612624900655),(626,12392500370052),(627,984165112332262958710294),(629,4406372992034828),(630,34007776445),(649,4602414281461956798),(652,1154960022196118910490),(660,32401091247),(668,4473854447875631),(687,4258020146002547209),(689,27836910751),(698,45656349257),(702,4581579061529432094),(703,1034912703361620644356),(704,1035021001272032513545),(710,8988604915876527),(711,33348992596),(721,8738941007593512),(725,33483494086),(728,15760158970023),(730,9024755129753807),(740,4258730511482561670),(743,27425319565),(748,13355917857439),(749,17626477228734),(768,9024618095304892),(769,17488097962726),(776,31998188191),(783,257992979207228885844251915286),(787,14113569315974),(793,8777841074590357),(794,2003297341852884489),(797,31720032312),(804,8989433312675004),(806,67192873),(807,3681986562427742248),(808,13769706606622),(809,14594340333598),(833,34409105548),(845,4264468891607096),(848,34425104563),(858,8811237384985220),(861,4566244057062393994),(866,17625670870741),(867,17488065918584),(868,17626206939836),(871,1211263826961946575986345),(874,8388132517520516),(875,17616384323634),(877,2254760449147834493489),(881,8883330576644773),(884,34421962916),(885,31720020024),(892,4548368742997065786),(895,14595956746893),(907,22962928652814),(911,34290918069),(918,33327476763),(922,16593127053963),(923,17616358367252),(925,2328621563323759043738),(926,17475986571834),(930,33483489973),(949,2365785828814459333295),(963,8177094331765308),(964,4584115652720885818),(966,1211282129344266468951209),(968,17617463613500),(988,34141715519),(991,34291970773),(1002,17343119423518),(1003,34271477380),(1004,25277581368),(1012,49888900),(1016,3464686362265940510),(1022,31187826729),(1024,14871377054858),(1025,16520375738938),(1033,2273100658525706227859),(1035,31859231381),(1036,25543122564),(1039,1959036859198928617502),(1045,34013014181),(1049,7444351102927541307),(1050,1990149329748908232970805),(1051,33886691565),(1052,17626053036190),(1053,60118669),(1054,17345007384654),(1057,8777501914781349),(1062,9023168529338940),(1070,49631397),(1073,62759083),(1078,3826243865606654528),(1083,17339898183720),(1091,34288803487),(1092,27971623559),(1093,17626476928171),(1094,8738939655471680),(1104,2310120247046198598282),(1108,17350644529272),(1109,2038447220527739924),(1110,4405824854202939),(1112,6767379203784743),(1117,16383072376006),(1119,8460287827070629),(1122,54625934),(1148,16313948932749),(1151,3826102565608661568),(1152,17555867406990),(1158,13287185248827),(1159,33866988584),(1160,72325),(1166,6489096433257451560),(1169,17343125158452),(1178,4259573755798381093),(1179,84613),(1184,16455824417484),(1186,32401332871),(1187,11688989203405386),(1190,13215371395130),(1198,8740413413935),(1199,17557086397135),(1200,2365785796659931099340),(1214,27962185867),(1219,1163827537165161588668051),(1221,28501420679),(1225,4493340454054859910),(1230,7050089789165632),(1231,6633281642983350319),(1234,14319735350404),(1235,7332462963793030),(1237,4602555156516930223),(1238,55929503),(1244,7472856573456960),(1245,6767379208241201),(1246,4263158245241868),(1247,4403830237036587568),(1248,7261750336723520),(1251,9024614859626125),(1252,31724754084),(1254,17350658477780),(1256,4548368741397228062),(1266,62215823),(1276,3983406228347465),(1286,2254040223951671818252),(1303,52791946),(1309,28507678796),(1314,6028496646515757636),(1315,13355917845644),(1320,14525085587516),(1321,34290911937),(1323,34290095759),(1324,2183724731851632681),(1336,1211282291861087170171048),(1344,15831159361167),(1345,25414158997),(1369,1034172316833041091588),(1375,14113569315462),(1376,2021525599668948495),(1383,63788682),(1390,17693314718860),(1391,8318657665518213),(1395,49631910),(1396,60923593),(1397,51036093041),(1413,4759500312589111812),(1422,6626916852323367),(1426,23398010533),(1435,23398792854),(1450,17557086395582),(1452,3392979916565015077),(1453,3392981027888591413),(1459,8460704581505189),(1462,25815466030),(1464,32262643808),(1466,4185963446928437808),(1467,16245767616140),(1468,17280317884556),(1470,33477200549),(1485,14321216726150),(1486,32400301727),(1491,12392904609957),(1494,4258020139957767689),(1499,9293627412716041),(1500,16245767637147),(1502,25813924904),(1523,8989358144966696),(1549,2021522502997528073),(1563,8495820638098089),(1565,17144227410085),(1602,8318860190095413),(1603,34409108644),(1605,17556950080692),(1610,17617463613489),(1612,8175716430537229),(1620,16246159467021),(1623,6909079044786224),(1625,8175716440002608),(1626,2165675695628361225),(1627,4402984716636067381),(1628,28348542989),(1629,4257670494322706956),(1639,32274501324),(1642,12942091241992),(1645,53549703),(1653,16860340898436),(1657,4511425704497863851),(1660,42176378415),(1668,3947873821806095),(1691,33617721539),(1700,17555867409055),(1711,16237697455636),(1717,17075303983),(1723,23398010508),(1724,4401787758904896051),(1725,24066471562),(1728,12254926936114),(1732,8601227439958058),(1736,17077401135),(1761,25815497791),(1783,8953974057426078),(1791,8597241712372266),(1792,6274515185718285),(1794,17415074572453),(1795,33472991908),(1812,3908837935157764),(1820,28501420683),(1844,16791486097968),(1849,17209454072986),(1855,12390745538100),(1866,28367202957),(1882,9293627406422532),(1889,211),(1917,14042973902900),(1941,20218437193225),(1953,4511425704498375309),(1961,17623904491569),(1981,26746787483145),(1992,12390729279518),(1995,2255782325351905339),(2052,31322360469),(2055,25679711887),(2059,32122949799),(2061,50157199),(2086,600573139374241539431626270),(2134,4620463727171962025),(2135,17341499861023),(2150,47277739),(2158,9019592695902261),(2159,17338547094074),(2168,32930613901),(2193,30783137451)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb3b97be600a3da5f64107039acee04440b70398036013937202782120768a2206499024b592da5ef9802236819a06581125f6889a9c38a1a1b2911e448912642fa19e42a909e858982eb66910e58197f21c5a4c67468e2e82587622bd8c5639580b6041a9b9044c03601397be02781da5ce88ce58185c659b824a0d4982e787910e144409f437811200d81da027804e5a885be0d5821284280360138e02115937a06780e21008f79044d0de044459f1678721199c04e1ea9695044c3563808b1e0d5809e00d866626781da288804e23c879a29b911e448912a8678b4e45aa2de497968e85896aeb668e5e07a81fa56b8192254a30e0488a460a281125a5479b00d804e21f884aad5813a1e888722b1895a056473f2828289199ce0216786661c8cf660f5409f437879a1eead9a1c882e2076a1820d58e0207a81ba11581a606c8192039899e0848036288804e171836a0f5873e29b91223f08b4e9c8823a978a30e0388d4e0278d5e3819a61027e07e25681da86080e61f492aa57c8032027835290282ca2aa9e211f4cac608aad691eec35638080e600d8f621e2479b0d58e0203980363d9878b17183d51c8c1da860835607a819238081ba11581a606c80e600d8a220138ba21c8878a1e687ba4b4ab4e37880328db96de9028d4e1cf88591eec04e28880360d580e607a819238081ba11587222e8878a1e6ad9a01385c64dd9eb91e6ce023d8ab22378885a3538b291e2cf661719ff51cfc87e212813a09782523c28a0621c4723ad497625ee466716f92450d5ecee00d804e199ad9a58181da437966e0d5415b0768b162198252087a1229ca93161cf8159199c036288804eb3b981e60b8e52379863e9f390de5ef420304eada500dc2021c88035120c87e1e2900500dc0360768202199825eb1b8a2204e822a1208de21e687aa4c682e51e6c1da097813a08a87ba4c6968659c967e0b988968dc8d6206483628eb9669120c1da0808666097813a08a8036b1aac6e5e497661ee931a22596820b9a9fa0679a0a829a5e100dc202199aa5e0809f8e08787d212081da199825e00dac6ab1b91da04e822a23f8b3648a879a5c1863653c48ff076825e04e822a23f81e91f4c7d208047bb076825eae19031101c5f27e8420308087ba47681da07a81fa26b931695f8066101893e0b7a2d11eec1ea10180e606986a6197ab86076a18211985e700c812a059815623380f9080d1da1018202179885e28045e713b860a07681fa26b81ea27482e6064898a82aacee1018f4e17987ba5e787aa5a147bb1eea1a61ea96891eed68236390e5179ca22adb85e629d8a6e21f816603f87ba1ea96d65c3ad125b047bb617a7ea62945e728885d28e196be5c2ad165b4420307681fa26b81ea27493160b382e6262a0aab3b84068eca68e1ab82029ca81c22a38a323d38a4e179816a21f8d1a68292ee448922a54e95267e787b928cc6ae3d38a22179816a21f8d1a68292ee29d8a327e790e52a3ca8e56a87aa5784a8f3d38a4e179816a21f8d1a68292ee4488a7648a9f9e1ee94e5274c0e61a9865e27481ea06c846602749d3b3b81da07e89ae10180e61ac8f4e1a9865e2744a77447912686790fa85898f6569a4b661844072a3acee07691da860846629d84052cbc06624f4407b3b8a8e1018b2e47684662cdc1da86090de07a8ba24bb800a0b34b2f543959a9989531101d1da11981da8608a8eb3b840629de0aa07a800a95f8066b6d893f29e82a9002c00a007924923fc25e1e38066ab44407b3b90de2e891da076966e2a38a7607e81ea26ba12a24f84ee2cd88fea7ca12a2cb81c200782ce2448406546953eb0b853e3ec4b3713b81da07e89ae0b981eaa7ca12a476966e23f8b2e070801e98082ce03f813a244adae6b595292cbc05a97f48ff1a888fe0a14aff95faad20d2aa960ce82ca0948aabac5a3452a3ca76288ab864768466076a1823bd82e626380e607a81920698032902812a055816621f8a6e4488b4e9788d4e8d1880603e4a77b3b8f562804937299a87e24daaa128cd51a53e9512327922d28ac22e08c9ac9280c5f21ac409f81f895a076a18207a809e88249d359282d22a3939a1a149bf643938e3414993887834925aca3224ac92a7cb494b3cf88f913cc99e13c493f1ab825a1a948ff1129f0121bc5f21a948630139806173971d216c9ee881485321891c1213c04e17b85c65cb48476d78e066eb48230a385351f4c6660db472728e90651c7c57a3f8471b0cda8b91c0c9928c0447727d8475113c3ba1134687039a7a9195c0e6a6b421b039a23d05dc21a05d44c313096b10a1c0e60a1465303980ad192c32e31a46472aa9239186c2e6329460336f905517fcdea36245fb039848d17dc0e68954533039853114ac0e614a45370398535149c0e61494523039852117cc0e618045d703985f5167c0e617e457720391f1150c0e674a453b039a151146c0e6a3645173d18d9d009c02645044fb23b9025137c30a2bf447723b930d) (ReplayFast.packedGroup 6 0x3986a6182a1629ac91d221f912e065920a07b946226d819907be7ea97b9491065c87e377a7ce225819626da91a066ebf24d2419797b945905cce5200d8a225318de618fa6b29f388962289466525947e88394c66b593d1027c26a05c809e0b9898e00d94224f7942e95b942a3d28d425459f021ab845e66ba07a075a2d61ac81ea573840a9ca8ebe84d839505cc26a02782e6263803605c940606785d216f94da3d28d4211c9f3670e9f1e15b93b681e95ce1ab81d68b5867e9caa1360e4417300d817299893f905cce5226e82e62638036288a6623799cfe46f887e9f388964f993ee04bc72e1ec9001048e662500409f0b9809eae7acc2ae180e600d8e7a26ead82263826a00d8a22508942a479803203a911e86786a6182a4a103aca6e88c889650387b2505409fae7809e26eab86b60acc209a82e6263803653694ce48585ce7cb948655fac62527a4be20d409f26e82e6b30809e0d089bab60ab86b30826a0b9898e00d8a2229b887e03a920a92f80321ec9462226934e51e40eb288898e29b887e26ead82b308e5209a82122368036293a706229a16247190f61e480ea04fa99e462816255f945503ac0e600d9329027c22a394826a084898e23680362888a4eae1ad8285891c64748b4e86190f644b879202794925329d1a00c85ce51e80f23a181ea2f88192207409f288898e29b887e08a826a00da706225973651c403704b80ea02780360139732048910e5c6412305c809e00d80ea013973207f9666b3b972a048812e288899e43797129fa912643eabc693f972e3538f3234e934505cd35a048ecee0278036048812e0398172013803602780eab3b972a5cca1965c7971644390de5c6a8ae5c441730278036b3b804e5cb971e03a97325ca812e443971a4379712223a4a68dc415b06c882104bc11202780360139726076a10a288acee0278036013972a267836629b912a45a912643e91222d3ad9a571927e5c7a2de59980e643797122cc8de2382a07e07aab863538df22568192069a3da1ef97168d18ac62f8971a314a5c5044c03603a804e027973103acee2b0f811203a809e00d8123013972a5c787aa59940eb26e811203a809e00d81da288804e49f971e599819eac889ee27f8a0a087a122070a72a04882020a297128f69715048cde6281898e5c681225c486ea5c592baa9995c6447ad969a0a19e1828f123bc41238f6a7ea5c5911e04b90be86792665c94113b3b80e603a809e00d81da288804e49f971e4379712044813a09489ee27f8a06282828a5c58a1a8f68d4e064885a8bcaaca3d841135c6972a49f9712048a7ea2ec9126721951d03aec3e00dacee027804e05c9732027803603a804e5cb972a5c7ad968eb860a064a1a503ac09e00d804e03a927e06540eb08a803601393720278a2237c972a5c7971204480ea5ce8bb2286815905cc036b3b809e01384665cc90de05c81970278036076804e37c971e5c4813a28682525c589ee27f873d05cc04e28880360278123571972a5c4ad0e5c6411322b9725041c89a9f840eb013972e95b966502de1121668525027ec3e43781120278106adb80b62678036288804e05cad9a04891fe5ec80ea5f9969a57e847215c8a6e16f8636447903641490be15685960fda4c5048eb6e2678036288804e1998196a99911e44890be42a8b4e8b7968e0489489065c04e1ea969105cc10600d804e05c969a998980905cc09eadb80b62678e0200d8a220138196b6582b60c18de205c860aa8ea6b25ab4197288804e06597aa5f297e257c888e48b41972678a22013938229b91222d3a2de5a3969656b8a725ab41130278106adb80b63808036076804e233973a17585c659b8112865a9e63729fe678b82660d4a50d044c09e17187b603a88ce04180b608481124de80e205a411302d8e02027803601395ae09296ad041c0e602d899e076a182027821200d8a220138112065ad9a686910e07a819206c81a61e38032182812a902819a04191fe03a97e657e88626018a6e393911e746938641483fa64b4107013a386041419b27b80e63cc885a14789bd056d54615f97aa551815a5f2419704480b62678e020278036288804eac88de227b8a062829a6e07a819206c878e18286721f782b60c181729aca3da60241735ea97ca5f8888e80e411303980b60278036076804e1ed88ce5ce80ea171966e044910e86581ea064a3865f097f6582888e16b415b378ac7d044d73a05c41075f7a3da5f040b7437ac3e0278036013937202d810604497be600819e174a6628f6915260b97da175a195044c5be027ab6e00d804e4dc8a2226e8112056819647f97b203a97e629ba662447980a42f9892645419726e809eadb822a00d804e174a12284a81968f697c2998a2e25f1419701397de998a2e25f8415b064a121044c9baadb822a00d81da29988ce175a1725ce811237b99163ce815a07b4113ac8867227b8a06087878e9ca9535041c0b600d81da013a07a5a940b700d804e02d8106)) (q (ReplayFast.packedGroup 6 0x3cf88fa0a28dee92a8c3a021826a520921250a94024f5a9625298d4205c85fe83a8c8e5329322526ac264eca53e4fc9469021c3060d0809eb3f8f3e23e8dee09aa94a5298d4e0219a1a05c4087027808606d81e90d0c3063cf809eb3f81fe37b828a23e89aa05288e200d826a50491e6a588d4205ca0ea4b094224c88bee7e99f5a14f9db50c1c0360c1a1be0c1814a0b0840600d8a2209a941250b94224f78e4a2fb927617a8e86214941646d93be44baaaa88c940d0c1c26a0c1803602780aa048430709a814a10182c200d83060d0a6625334343173821200d8342998948625a9f2e527899aaaa946d0d0c03699894864f6a97611ca5f616d430700d93ea4fe852e50142c302a809d065cb3e5484173189a949052c26a052809e05c899e00d8a2250a9a8e503819650888ce02a93de17a8d6613c8de215c942e5b2a6763d0888e2f88b6a505419700d809e6a3940e26b899e288a2322cc88a644990fa427a4ee06eabc64f7414b09a809e05c8036288814a06580aa50081223d0857211c8dae07a41976a3946a26b8a3e53281962cc88a64498e1e43e909e93b81ba15c9401052c172052809e3808305052c1720278e4e1738e02430803628880aa6a382a65c186fa26b899e3808a3e4fea0be9bfa23222991a6449912a353909e45a81a287a86c606a876205287164fb42a75c193e5052c7a222d814a92fa38221c417302782a605c80360b0830743088ce09081690b0cf42b3f86faa52abf6a9590710a9c17200d82a6a2580368a3826a027803628894c66a3a0990a9c09eb3f8f3e07fa96283aa94a00d8a3e298ad4a92a809e28f803645b82428b382260348155021c212182803628885ce8a7a31eb2f91b644ba2320b0a53e02182a632642c317093e505cc03605c8406b1681721018036a25809e05c840600d826a02aa6624ff42bf0ee9eb505cc0360afac5a0af826a02780365099a8e519899a05c42bf02782be09a803628894ce50b94daaf391b644b9a8e88c946d0afc26a027803628882be50a942257591b644ba2326a3940d0afc2be02785f246380369988a3e24191e209085b10afea6202742b7a3f8d7e95da2010a2c662252424b53294d2a7393b108bca469d341d3263a56d065d4ca88c946903acd6208b409f0b9809e03a826a2638036217942a06593de0678d729788b4e46181d2af19425074c85e101419700d8196074942d065c036217942a263a56e4f780e6065942635886a6182822f869822e0af419700d885e50a898e95b8e8a4f740eb09a809e217819603a82e62638036092828a1ea94010a2c03626392f6092d3fe17494d1065c26a027ad660278196074cf420b0419703a809e03982e6263803628886a6182867e06594d25368dde39491be21f8a51065c03603986a619f85ce393844211e40eb09a809e0b980ea3d48036065a94aafda77a326885e487419700d81962178121065c98e17482867e8412304894d903ace8a027c2e606580ea027826a00d93de1ea9425027c09e03a81960b9a94a26e8d4e263803628881ea07e819225f81d69788f7609a8b4e508912229ba23221f877e50340eb065809e0b9826a092ab8600d91e65088a2250a80ea5098d62378836250381ea26da63e82a8192069803225fa3722ca87b22c98481065c26a027819607f82e6263803607493fa17485be5328f369cf87aa531a94a26ea9620c1a4a9074c196027828a0748f360b980360ad819e3cdaa121ea84724f4844a39b42b70a186b1074c2120b980364e881d2534940206785be4de8f7a038962d074c98e00d8a22174a31e46d912e8bb8a6e88ca47a21f88964f986c607493ed0a2c09e06581fe0b98f3ea5289baa58894a92a8d4e0a282b6171830719881ea0f581fa2d0a0123af81d69ca83950adc03650085be17c83d50a2e31e46da2ee53b81e9065c09e065826a03a8036531824a00d921a532419709a80e60278196099cf361ac4197065809e099803603985c60db86624f58352112910a770a8ca52b8155099c2e6263921a1739f2e393803651f862221591a25259052a6299f24f4424b3cd82c1065c09e03acf3e0b0409f09a819602782e600d942650b80ea1ea93dd03ac0365098dde47994220b9898e28880e6ae1824a07aa63e069803203a87b244794168678c4aa1b8ef1092eb865098dde4799422503a232b23911e4488d6242fa19e2d3942a4948aea505941229188b61e8a6a2886957e066c1a607a419702782e6065826a00d819a09287aa501424b066803609287aa4fe424b066824a0998dde2638036288aaaa1ea93ee73f88969ac426700da1624718b4e8b79ad64ee424b0668dde3948036288824a18fa7cd092c7aa4f942031ab81ef09685f1066c98e00d8172535419709a803606594ce00dab864858212171819a07b946e26d81ea98faaaaafc819200c949e10e8896232915652141efae180364858a2288c91223f083e207a419b19f836d065c09e0b980e6263803628881724ca8ddeae18e52) (ReplayFast.packedGroup 6 0x9cb88e229089ae643994e97f8e923a8a3eaaf6880e0c1422b00581ea1acaaa684a910a0248eae3a48ea2653a5fe0b18d4a761822e7a1421b07cab2e00a809e08689ae7029391086ea12476802a07c809e26b9c0a6b7999626b8a42032a3ea35d80fa6a3821a03289ae0dd85122a28c0613e421b9488c960dd4217013969d00ac04e5a7802a07c8265068e15e50080365bd400b005801a00240930d1a04a0ce402f394821500ac0ae1719679008c686086aaee0a84017119826a02484d229086ba0688d4e36f846628880361ee923e08a8562005802e00a8022485920a11e8dde15cac8e96e91f621fa919196c5e202b446702484d229087ba48f92921718dbe02b422b134856221780061af822a1b0a07625c8466134885e20f44d3024865a43084d22a68a8630ca7964da931217b8bfe03b85f26dc44d3005802e00a8022134803609aa9a9134c09219684d2430a795134c09208a86ba1b08a9a2a184d228f86d5134c03617b80162a68a8630c86960aa80e609a84d247e469700d85ee28785622679ade039826a47e91e237885729a14563196935e00d9da5024c562024804e1e84563024869d0fece067be40931a5809e4da85ee196935e15882e62a78a86370801600b809203981c249c82aa8b7819e85b9bf227591ae0f18e7d024c0921a5809e4da85ee196935e1588a9e2a18dc22a6a00a3d09352309abad024c696027936a17b865a4d782e626585620fea4a60244697196804e1a5935e02792dd1a5c04e1c8a05a1a587231f4822a0058a9a00b86be00a8a860088ac621787211f4c0361a746fb1be8f211a5c09e58446931a486961a69f711a4debe1a49e9d1c8cc2a9e58721196c7d29e5865a2a68a8630a801600b802a0088723a3787211f4c7ba196822a0058a9a00b8a9222d918a21a82ba32a87d2291923d1f4c7ba08a88b621a865a2a68a92005802e46282ba32a8f3e28047bb013869e1e8c03667446af3c28879196c04e1af822a25c9a1a119865a6f792e5196c04e1af822a25c91de686846623086c21e892064b3865a21786ae4da81ce392820630f47a301386be08a897268684666f799d11e6c99a9c0473f0f09cd51c8c0162a189160e580e60aa46fb64aa65a6d046eb02780ad07fc1fe4af46d7ab0881a22c8c2516dc5b66f99de20e79efd1abcde64db467314181a606e80e619c9eb21aea49602da63e55f467303986727af9e8e1479ec61419e721ab81526929eb61388752422908e4518f9ab4e80027ae82e2a314673039851e7b181ba016870ea359eb20b88ac2692804619c81528fe9eb61ed8752354467303981ba1c39eb2a359a4a011851e7b18ac20b89bc201e80a23e2908219c87b620186d61d49eb519cc0e66f0a8d669282e206e870e7ac9e8e1479ec61419e7201680fa19c80c61ba8cbe3439eba38199691bac0e665f99861ab9ebe30ba7c23aba12d1abde8e6f086aea31833614f9d5d1abda4a7a39eba3fe8e0665a8bf635746730399ec918bc7a684b881518ac62a4ef95ea18c95c518ac62e18aa87918bd42e18b9409199c2ba0554623b1588e517fcf4228045d39498f59170c3b60e29e2278b8e0677f45b76f983820ed9e6116cd6e22fd85af01397d1166d44609a980d165e8624e5455b00d80ad14bca42238a5fe4e4994e03c8ea23a487f220c8925144e0f2032816e0898bd6665829513cec1205144eb0f29efd131c39a77144c36b7a8ca4e4449b88788ceadf8d2e2dca139122cada83744879ef848654b956255ba1624718b4e2ba448715fa9ce8cd91863948b4e5d48aea5cf44830b2833911ed1e200c430728f81a1092c30609242bb04f82b9117c206aee445736a822a22f8869110c7a245d4407390a222121440370a84c2131849a6f843fb027936d0fdcb8e81e9c0e925a6a90f8ccda7ae439312ca12a132436714d817e149436302180ad0d5c3421a9434f02190ed0d0c5a619442c3256ab750acc09e52f42a708c9b390a2df3684a9c55065c2e2065424b02b824a5e285be5bd424b17a85ce59e4187055816a22fa8d105cc09e562414b1ea9509048c48a12c41035ae95125bf8b3a5af408702788e200d814a0218172061810209a948253482c250085be26b857211c812229893564f58636b55946a226824a40e904240aa2763e085960d3828a07aab8a06484e90a2d3d64ecaaa20ac9ab652688c2760424b18da516817412300d8121040c172021814a00d8a2209a948253494ca378899e9c1912643e824a0b0940215c8e1a0408b2651a8992a4e418705c803686f4173052826a05c82c206183420a28036b55ac820a9434326785ce00d828a7cb97064fe428b00d970677d4187027808600d89ae09a82c24ff920e052947e05c8e4e173821206194c6b559466041911e414a66289094d618d8b1a4f441874ff88a225a9f2e525899a51988be06185f29a5417309a8086052803650494260b093de3598de215c96ca9e8889a508ad565034087052809e238803626a8306b3f81fe))) (q (q (ReplayFast.packedGroup 6 0x28b810a314a45295a845e55b892e3f68b6612d42d30d382ce0b5887e0b489b60b0877e0e4c43a51742d300680ea56194ea11295620b4889255c8a5e0e495923cd952e13caa410e4c01a03a83910d3c09e0b5c2ce00680ea36f8102b0f82d612384ba2be99ad0b5ea123df82d64e9952e53a85ba56242d7a8482d609a93890b5e73e1828f7e3cd99ae178847209a93aa4eb844a15c86210b3c86e0b580ea006834e13bac3e0b3839302795866b5952d0b5c01a17c97ce1a942cf027959103ac2ce217801a03a86a60dbaa5e169852e156a82903ac2ce21782e6006860a17c86b27e88f4205c809e56380ea56442cf217ac3e0b342d3558956e22795850b3c01a0d342c70e0a9e1065def20fe9e9d02cc1421a980b2106a56102cc1421ac86a63c280b20658f5605086a61ac8f0a32c91da01782d203e40b3017801a0b389bab6080fa8fe80b2b3b82d220b89ba38081421a986b23c2910a07a890e38c849614182c60f4867d0b4c9ba006834e07e81ea260a1369be84390b3c1421a986b23c28f55065c1421a986b23c28f5605086a630b805e20b801a1a08e0226ead8203ea3fa02c910a07a890e38c849614186720fc81966f39f720b39a81065c38a58e81950b1cc2e0b183b60e79dba76f853e75242c71a082c60e09bba68f9e0a0b3c07a240858d0b1de9e79f853e75b424361da2f9080c202744926a7ae420308083a60f09ef1080dd360ed9cc907bc38267e401b0b88242111ab860a88ada00692ed065c3b60e29d4d007c0162e4401b09082e2592820209082e2111ab860a88ae61a984d62458a7a540a0f62bb89222b6860a07b843219882da006801e98fad823fe816603e8226254895626289ba20087ea2838e4602785c65e1978e0658555090c2021a981ee0b882424e49ade032837629f8a8a0b18b96244840a13042c703282e226ead820b189122e6a0aa51781ea12d9a5d0b1c40a0b5424307b82e209097420b182ce0b489110b3c01630b974268e8ace2e689ba07e88ca98f9a9a075843a00c42c707b824230b974208086a61ac82e21988f5626ead820b689128768ace31c8b9a2f181fa10d9a9a139424308086b23a882420e48101090c20209086b23ab8ea23a481eeae1851a0d985261a182ba91ba6369d682c697f424308086b23ab8e92acb81ee0908102ae1aa6a005820207b82e297f8d6a82a8ba20b38911090c0161ac8ea212584b2132a3ba811a5fe98d824218542030b890ba08086a232644d71028b6107bc2e207b80e60dbab861ac84d60a88ada29e8ae6150854614484260b689164a28d21151c1ee039836e1ac82e2135ab860a88ada4bb402f0b9978a0ac98e6615802e62745430b8964a4bb452f17b86e9144ca7a29fa14a0dd41ef0b8844607b86b213586a5139c1d60ae44d713586a2139939203283762a28512346891210282d1144e03605944e73438d16244a01e05944d71a8a5fe6b78bc634592fa0dd44bb09a848d12dc97e258a395123c496196443f013943510bc42e19094510e8c84a5ed97ea224980d0a7c04ea19429b169809e19441f301397b507bc85e17c414317c801605081ea3b78a8201980e6813829a12d81ee0a181f2096843e8569506a7780fa18082e60a7809e12e429f35b9b120e29f010a6c142039829a004829e2a0853aa7c84b607b828607c8fba1238dd60e89bfd12ed8822fd98d112dc142127e13607a444f0e8849e128844e6fe449f7009af90e8dabe0e283a21289b1910fc60271c43c7375843e12883c510fde7e6d1838677c41ef0a1814207c81ee7e9843e810a1368399c6a1289f5910fc4d61299c6a5419f590f1dabe70143970d6858d050c2860f1839605081f203985f2157825a123a0ee3518eca2908dfe151a76a1358c750f1c3960508aa62a5855e17e4397039814286683950eae8be648439707c8395050c1f2050839605081f20399c8e31da92a12984a29da854637f9a5e17c80c60338e9a0a5993a656838a6504143080814207c85f23b08e9a07a83aa83c8b9e64284ba28380daa04865e0da43ab10f8b9e0ea849e0f186f66c7449f79f849e7a743ab0ea997510fc43e12d44bb64f995264141435708b9e07c9cd236d891a0509b5a12e9ad907cc0e630b825a3a78ec63af81f21398bc69f1abb683ca10e30a9ce6891a0d665b44e730b85423af825a98d81f23b18e9e03984e607c95c209680e6144852e37f897682a9345150d02e07a452f57085121509e85139e04613945136bc9b01100c4025ad44d327aa6ad119c04e119969d11ec73a04ca9c1119c036afe42df013abf90b3c2ce6bb964a02399b64e482c72018165002c00a07a41030b189ae040802a29081f2702a5fe8fa994e4e488e200d990e3a4852eaf642c70278029040c102086974e07ca8ca6b7822f8318155086c1ea002809295f8b2e0b7410307c822e04081ea1a9840a0244103086822e2f181f2acb885e00a809e9cb8a4226babca30a9a8e2e8810205b9ae508bc21a00a81f208a809e) (ReplayFast.packedGroup 6 0x7c893e1130c04e599435713083567b4838278e43570ed8355130dfba785838a7ab447f176a06d11ec04e5c885ce60541e300281e1095c04e095434300285d5095c03600282560d097220478789095c00a047acee3d841a32a287a6068418f291a0f60a8853a134aa05047c272047818e204ab91063c11e233818e2028169063c18e233812a066801d078c04e00d9815063c11e27b88ce887882a84ea15229f8ada0788d21047c11e06380129e2821e23b813a04d88ce299a0f60a8862e29e8ada3488d2e13f8fd1063c8ce04a824a05a411f047812a23384d6063801a01b801d063c4d6233818e3488ada130a0e1063c4e604e8136047812a233847a09580e60a4828e00684f232e802e0278086865847e0638d4913ccb5aab84257233847a13584f228181e304e813604a88ce887849a20a801e84e81e229e825613fcf0a32e44e7135813a04d88ce2e1adaa3488f3a139847a32e8a7a887a13a20a44f3233a21e205447b047812a2f38bca11e44e704e8136047812a299828e00688ee087a0b2ab88cb9135c8ce130a6c205a44c3047812a0a3819a00644bb7ab9b620e19e15063c51e142818d121cf5a1be447b299a65e006824a01b8819117cab21d584dd111db4a6b284be6eb443710f826a16b43fb09a94350c0d81600da885044c3027574093024804e16681120fe443302484235b8826a013841a0249445106c0360fec0925b843f3b2680190e6c22a38e436f232855d0d8c3620ec83826764363677839a68a435f7dc8e067fb43570e79dc50d3c3560d39ef10d5c3820ed9e510b4c2d20d583b20ed9b926e888f66b143574df83ca56d419706583560e7a59e5ba9e8d0d5ddde76f8e06774434f0e79dd10b9c82605042d719789d90b4dc1650683ba7139fce23d9ffd0b3dfde74383ae7ad42cb2f4802d005c0168da42b700582b50acc0163c642a700586250a6c0164c9425b0058ed5092c01655f423b005851508ac016880421b00586a9084c01632441fb0058d69079c01656541cf005a69d071c016a7b41af0058e8d068c0169134173005a7e5052c016079410b0058729040c0168ea40eb005a349038c01687040b300581ad027c0168994087005a1f900cc016819402f0058aa1006c01600c400b005801a07a8192442800a024885e49885fe02791daa6f808602cab8602a836e0698a520b9860a7c388d223380e2071970200b85ee27540b306885ee02b4087024885e021409f005801a024885e17f81ea02786a619f821a076ab86069a182179409f00680e60864093005800a0069d8607a81920a186b21a98092027810a973821aae181a602c80aa9c28f3e3c28efe0b980ea04080e255f80f298fa812021913e130aba684da02a0a4a1f62a882ca11e83462c9814a59482b2635989e6a79855052c5ee96789d64ba964e614989a6a798d1040c16a05589162329742b6d808e83340eb30b8a4aaf6891502cc67eb3b8f55027c016006800a0a186a619880921ac82c23d589ba81ead82075809e30b824aae180aa0ae9f0e00c83f6059859203388d64e480b221e409f005a07a07589bab6080ea55f948d024c016006800a040ab8607a81a60249f0e0b082ba8d880320338dbe059957e1bf80e247682e60a186b23cdab2e1a9860a064809e071814a636978261fa41a171821205c41c75e18e5a638988217184fd05cdaa69c8414b059887e0b08de2052978e5d48bf63ba8172235973ea65887905ce93aaaa8b26892975d052c99628b85c6084823a3ef8fc63f2a19e85b90b2906a30e62286ca2fd87da1e5985aaaa98a1024c00a0a186b23cd86a64c1800a0408dbe02782861ac8f36acb809263698d26c89781024c00a0408dbe02781ea069ab860a186b23cd8092005801a07a800a0a186a604086b23cdab860528166069ab2e19f81da437a1822bf87be697a136201a345052c016069a36a19f4093005816a055acce92f8091042e8cab128155024c44a0d782a67b0400b006800a125821a024ad1e1788361024c00a17c801a00281ea12580921ac86a6198840a10881563d586a6002849644289ba24380ea30b9391002c01a07a8496024800a1ac86a63cd810a102822a4e48602027848d042c21a006400b00681ea125885e05089da03a89ae002825a024910a38ca1ae0a640eb005801a00281ea02481fa08681d61088c4d006c2d60b9801a0b3834e28b80ea56188da04291daa8483564e995920d0860a29682060738de6acb952e05ca41a394899647191ca47490f64248fe61e48712117884255ca99e27388b6121410b00582ce00682d60d382e653a82d204283f205c80ea05281c6ae1860a193878e4e941c70b9817205280e6561a7be2e8956253a844a071a2e65648f3671843f303a8f4aae781021238e5ea5894a653841c7064956256194ea11282e628b81722e8814a9ef8de28b980e62ca95923538f3637e8c029e99db1042c01a03a958626d90de82a81ea0b093a6064810a55c87b222f9001042c20619381c6)) (q (ReplayFast.packedGroup 6 0x1aac3421a446a70d080d67459a827af8312002977a17cc0d617c45fb0d080427f78cbe7fb8d221d68ab61379a6676545f30d088ce4e492f2059444f0d09ade035c3421ed9a82035a0f67f3ab7ea319fee17c8d5d035c3426a088ce7f7a0021ed82e27af80d611385fa7f3875235780027fb8f8634083368519ffa7959d9517ec0f202dc1ea02a945e14180b5035c34280088ce66f99c6245ab7e5bb84ea95e806e348986e03595a228f8515113c34223387b6887844e7f3ab7e6a082e235785f91a8c342800469f0d083521129dc2a9a9ebd1a6c34203280c66539d8644f46970d0990d0a5e8ce0a54683306805e03e80c6a33a8d6304864e2e2a60e234a7b64c0914e1cc80e917ec3421899eba0d0805e189a6c217e467f1a6956517edfee0e289ca78845270d085f912cc34212c8525124d59e124467301a95a1198c3426b7456b0d08915062ca6283c818a28340130d080110c1d7fa5f9888651d41c30c181c10fac3ea091868e4f042df15a94fe15f96a50a7c03601382de09a829e512465f257a4f9196cadeab3463f7a5838278144eb98695b9004c01213a462b3dc804e00d981a18f846d188caa66b7451783c8515178c3b267a45c30ed83ca6774597773839e7ad43e30e09a3d04ac0c204a80190d7c35e33883e10d7dfda3379eb50b1debe7fb8cd27fe4197065859617082c60d7459796783b60e09e5d131c5e264c996512ec4ba1318629161ccda3399ebd15bc05e3f4450b3c2a8827684503228850913bc5020018ca109fc07e1d5804611780a6112827e3e144bf4e4a7766b741b700d916106ac1b606a44a700d9299111c4ae228843d0eacb8e875429f1618595085c04e06b40e713b86220a740137a983aa0ee83b20e1a0027988216004a042039806630d84bd039c3ba0eca002039801281082160e19e620aa8a82b069f5a1299fa50eac3aa6e983b66df80e608580126eb84460aa8a82b069b4a1299b5d111c2160198c3611145234ad943650c943e286944113bc04e554436b41e889213b42cf0b3836a0ed83a674b417f100852216e412305f812216e418f017818d149c52616e456b15a856e15c955912fdf5a12f9c69188c03655444031009c29044da4a0449e8d0efc62252883b20ef993d194cbd22ee9391193c96e82a46430cda8c518bcd129f146272b6a139188c62652844c718884c5178db0a1789b6d18ac4ba1889b25189d9120e9990505fc5fa0d9817e12c85b90b5c0d205c82d608941ef14a83a607b99fd188c3b20e09b05185c1ba4c245ff155a12e39d8c2a3a4913d17ec53613285b9155ceae2048c2d02cc0b2195418b06284910dddfbe1559f61008c37629f8a9600845f37fb8abe6a045e72119b9d178c3826cc45db037ac1267945d75d0ab15166c59a64344eb7b284ea6d045cf00d969d16ec00a11945a722187cd166c5b69b086f9164d90e84e86f9158e5c28f987d5156d15e45c90be44b89c6270a231155ce067ed41a329f81a1151c04ea22445f011845d072c8921bc41770728175150cd3e00b402723b8025096c0e6096453b023816514ad9aa67f450301397bd13bc04e5f044a3245aaa697f444f850a1529cb88290f0c3c264f99560ed99490f0c44e0e983c2664444f66f83ae65f43c7512861a1b993e10dac36a7ba42e70f1844e0b999fd113c3ae0ed9a010f1da5668383a66a0436b0f09cc50b9c3c269242d7062852908edb960ed9b2d050c07e2c89e55004c5f23b08eaa3af8012050ad3200380e6887a1e2b5e821684da0e617583c608ea0f20b9401317c8142b4c800e039a1e2085a1363afa0e600483c5050c2d617c844eb4c800e2f5965e2f8ad7a085a1363aa823a0da8bb605083363fc84a202441431138142b5e436b113ad32003ad7a0da840a050c1420d1444fb4c800e004ad3200380e6aa28375004c36a0dd83d200442d72f882d6039a1e2085a1362bba0e611341af604852e44640133b0ad320038bd600480e62f68dce7029ce6175822613b89d9050cec23aaad320038be2b5e8d8608e81ae2f695be05085d50eadb160e29ba50b5ed3200380e687885023758bd60ea853a0b585f23b09d4114ed91e65c99b108ec23a2e18cb634745033af85f10b5c0e6887a1e227b8a0614082d63afabb6371891e41b881a3458216039a1b90b5c5d6b4c8012003853a0da82260b585f114ec0e68788dd50b2cb060b244c317885c613045131449e8514bc036604451f4f2815d145cbd628345132908dfd128c5121459e9e79f84a27074517145851e1289c223309c19147de9a3309ea1145de823309e79144c5123328cde7179f4a1289f95144df9214484a27168cd271945137d18cd27d442b333d8d0e0ac442f10b8629142c89e5ed44ff1ff91a913cc03609a843d135ccbe01384d50e8c04e0e844e726c8e39135c6d222597c90a1d44250e8896511423f1ea944906ac1aa006412f26e88be04b4217039823e0a1821508fc286135823e13944d700d84d5139c0e60b744d700280e6) (ReplayFast.packedGroup 6 0x50c14207084c9050c342009817a12a4127013842d046c04e17341130d081127fa41170d08dd1044dd327bb410f02680bb0298752690838269640a77b88382790409b7bb8382793408703a80863d640970d08111020c0365b6863611b40530ee801d010c3420c8403f0d082e900ec3424e4401f0d0803e745803a02582c66b79ffa7af8cd67f788ba7f38aca6a083120079bce01e834274580427dc80a23e28fee09e9d3e18784ce1439c4d00fc3427af803e76580a60d0801e6f380827af803a7fea83e3ff8f960268cd60b183427f79a8201488ba7f38046028409b0d0801e6f3803a7fea83e85190167af83ee1a4846900fc03e014c01e055403f0d09ebe1909fee0bc834200e86420b19fee0079bce7af9ffa0fb80526a0864a7f3a11a1fe9fde7dc875a00f405319083421d0803a0b19fee0079bce7af9ffa0fb9a827dc803f250857a6ac846900ec34200e9d96014803e1c68336104a8c6245403f0d09fee0d0805200f803a765809a245805e0079bce78980ba7af83da66e99c26a0816601e832e045811a1099fba052868e091810e3e88fa63e38fea002943a7dc854e154800209d875e1d28a22808411b0d09ebe014803e00e9d960269e266a0801e0598116245805e6f38cb2800800a3c29fba05283e9045c3420cb801e6f3807a02e83da20b88be22d81168468fa27f38f8e0119615026c4121dca562abc40530d0803a76593926b780ca19484120de403b0d09ebe02983426a0834200e801e6f38082059815622e9fce01180a20d0803a007816605588ba7f38b0612f83423e4904a3e290820ab803e189a8c61259f721a4853e026858e7ca9c4e380a0e683380527ff40d72b48541026c342141ac1d00ec34200e93920d09a827af9fee0bf82ae09f9fce0d1a0f500ec3427fb9a820d09ebe0078156059834203282fe09f9fce1fea3f5007c3420078152245a61a0d0801e6a081526dc803a2459ade7af9ffa02582c60268056765409b1038719015c2fa714401f0d0801e0029fde00f84221619fee01583a2049813207a81aa19c40570e4801f0d0801e7f780961619fee7af8cd67fe8b061a8800a00f99be0158f623d9a1163be9fba1a381ae001809a04ea0ba245856e4e4409b0a184465dcadb1015c3427af8b8e10a9f721a49d960bd80e5007c3427f780961619fee7af8cd67fe9fce1a8800a00f99be67188660e8813204e805638a8e2226186920758502007ab565f4405701584ed025c03e10c40570d087526a0403f0d09ebe0d09a820259fce0359fde1d4809a011805600f81426f38196046a001065c3426a0807a7f39fde1d4804632f9fee1e08d220cba85275a83d210984123218f867ee9e2655a8f9e02e85da18c810d046c34201e8cbe340a8767fe83d220e84de75a8f863e68f963e790d2408811a22a826e11a41430d080d6015803e10a8d221179c36a319391035c3420259fce6a0844e8009fee34287562ac9ebe7fe832e24ca84d026c3420259fce6a080560239bce13a844e8009fee34285f27af40970d09a820658142015803e03599c60b6809a025832614e9d1617e939114ee11a925865e3ed432705088d2842ab810b6c062a2782da3488a7a2348705065c3426a0805600f8b120658b827af853aa1d9f720c986a65408136002868a2d146a7113816514ec44e13ac53a01544df0d083267dc41430d08141117c3422459c3605742f30ca9f71015c34276580566a0414300fa0f66b740a70bd9f71015c3425d6834200f80d602980561d081427f3a11a4e49ade41da465065c342035a11ab4f9add050c34232f845e1d49fee1139fdd029c34201180427f3a0f674540570d0807e00f8cbe0298f9a44180567fb845e0bc84de7f39d162ab806e7ff99d6b0840570d0a0020d08d027fe81427af403f0d0803e1a4805500fc34200f81967fb403f0d09a8200f89166dc9ebe0b880d62e283368469d967f3844e7f7815e1d4a61a5db9ffa7bd8f85113c342346a001065c3426a0803e2459ebe0358b260d18aba6f3815e234a00284684ea1a9403f0d09a820d086b27fb8cbe00f9fce11786ba765403f0d086aa1ac80d632fa11a1d088d2348844e0d09fee7af82e26849d966999e2617683da00f846a713901e84d8d7a0658b491aec3421ac9fee7af86ba054a0026f38d0a17c46bb0d080461ac9fee1d586aa7af82e232f8d226999e26176844f1139bcd176c3da17646b30d09ebe0b880d62e28336b4f9a827659fce01f80468008d023469ffa7f79e561d48b21015c3420159fee4e49ade0329ebe03580fa1139a820cf80626f39a661a9dfce17cc64a7fe40570d09ade7459ebe0b880d632f8b722e2a4667f380566a0844e6f386a23408d1a7fe9fde0fb8752176c46aa0b9d69113c342035844e2459392017a3f9113c3427af82e232fa61a7fe8aba76598366a040d70d099be67188ce8009fde0359d166a085f2113800a4e485fa34086a62e18b8a1aa81ae00184ae32887522239fce50e880a94885d9)))) (q (q (q (ReplayFast.packedGroup 6 0x13e807642590be05180fe072813a05241478a0800a0518f2e013852e378821206b89a21068b3201d90a24648e0a35381da4279166b6684fa28186d22f8825e0b086ae10683a20528c5233a407700281b6013ad9a13e81463cb852e06b89a2084841a2cc81f20ad83a2052871631487661d880461ad825a00281ae106852e2cc8076464916a112933d01dc00a06b841a14b8c52980a282076a1821c582e237889a22cca23a382857235381ea046815a1b481920068be201da5c68f480a2459855a1e78f8605d92c62ea42b7051813a076a2820978a063c2a7de21e41b7002804eb6684fa07c80820518f2e14b8de206b89a2084841a2cc80e606d8ba215f84528c6850a46091924659036428916a44b83ce159933e11c8946052811a3088dbe137879a1c097f9096c0fe112a3cd051c00a0848e5e07c81ae0518f7e29085f617e811a101825a16a84721ba425b002841a14b84722cc9f4d051c5c6013800a0848e0217e8e5e07c8a6206b841a2cc82b61aa84c209684fa051835279646ab00286aa809868b00d90d917ece5e1a2ab35171c00a08481f2013852e106a3de13e9116897421300d800a07c86b23cc82121aa804e43685c617e414b002814907cc00a00d846d06bc04e00281f206b933907cc00a07c459f002859d039c04e039468f38f80d5039c00a03946871d087b61b286aa17e46733438d1207f465b0fb83821d485d9191c75619c44fb002803657f41af00281ad126c1d61a3875a07b8341100c68604843fb1988aa600e42a708e82a6974800e84385990a9c59a0049cfa126a15107fc5fa0ab87520af40d726e8f3a37b8a6216e81fe6458c7a31ba1aa92c8e362e18cf60a98e3603584fa88584029ca8661024c38210b801e348853a234815284682da176807a0118756024a66a191426f013800a09b85ae19683f909bc6621ed826d196c66204784de09bc7c609ba6e207044df002803616b43a300283a111fc00a001433312786be06586623a88659061c77e01881850cbc00a11f430b0c282fa0cb9da90c2dee60c29d6509bc7ca0f283ba176423b045814308e814209b84dd050c1421f8423b09e81427bf40931b980920d3833208e43430d08f0d0d7c3420d746230d08621165c34216544c70d084c505fc34205f452b0d0852907bc34207b43bf0d083bd0f0c3420f047070d099f5048c34204846ff0d0894d194c34219443770d083750b9c3420b944a30d084a1164c342164459b0d085991bec34265746f70d0909912ec34212e42cf0d082cd0b4c3420b443570d083551bcc34226f44870d08485080c34208045b70d085b5101c342101428b0d082891bac34223942ef0d082ed0f5c3420f546e70d08ff90c6c3420c646d70d09c151b4c3428d146c30d086f91afc34234146bb0d08d91084c34208446b30d0a195100c34210046ab0d0aab51a9c34273046a30d0a8b51a6c34265346930d09e491a3c342728468b0d0a57519cc3426db465f0d09d11192c3427ed46430d09b6518dc3426f246330d09f65187c3427eb45fb0d09fd517cc34278645db0d09eb1173c34276245870d09fc515bc3423b645530d08ecd153c3427f445430d09fe114ec3427b0451b0d09a85143c3427fc44ef0d09f7513ac34276644e70d09949137c34274744cf0d09d09132c34268044bf0d09ced12ac34265f44830d09fb111ac34263e44670d099c9117c34279c444f0d09a7110bc3427ae442b0d09f6d109c34275744130d09cb90fbc3427ad43eb0d09d8d0f8c34267843db0d09a790e4c342687438f0d09f690e0c342692437b0d09e290d9c34278743270d09d4d0c8c34278842ff0d09a310bdc34267b42f30d09e8d0bac34269842db0d09bc10b1c3426df42bf0d09fe90adc3427fd42af0d09a8909fc342802427b0d09ec909dc3427f040530ec805109bc3ae00742670d09dfe0e29e8d08ec23a0f89a5508ec39e0ed9a2908ac5c269541c3070834208a82be6da422b0f28239070c01e7ba83b26e54093024839e0e09e9d050c3b61cf409376f83b678240330d08a4603a80323658ed100cc34203a80328b0402700283420248026369803a30382b6024802636983660d0a5fe0d0809200e802605088060708e923698536016869a00691120e8838d050cc0e307822a20388063a48da61468a461398b5e14d803201688ea8149575009c03a0508196201880e1e0834202481c200e8c1e1a58ea23a4819600988060e3824b09291120e8402714688ee00985fd091c8ee08785fd075c3420e341af00d97b5052c04e00d97e9050c34200e86963a48ea20708092146a5fe76181d61a6913e009824a0508ba2120ab15050cea203d8e922038141009c51a05e8025050c51a55d81a6009c02614c40930d0814a05081ae02441430d0869697f83424e4834203d8cbe16e8c1e3a88e92203994e761814217f41d70d0a5fe2019391070c34206bcc1a4e441970d0a5fd052c3420998342397a5fe4e49d861a58ea2119834203d880e298913e) (ReplayFast.packedGroup 6 0xafe8006035807206b80ae50f80b21088f3206f85a102cca4226b81ae1e6912622680b241a807502cc1ae22681ca00140af067a3d901cc00a0128072039806a00180d6afe89b602b842211180ee08f80b250f40ef07a910a31940b30028a4212b8a2201d8f6226785723788e5e9c1a7a234d91223538b2642aa42e15ba3a21b18be2169943902bc00a26da492234a6e608f843a1cda2f206a943d012c00a12b8a2201a80ae04b80e6012813204188d22c98b8201d857e02c8d3600288d226d888650e872e1bb877e06c806228a80ee0b140b300289b6afc84ae28881baa69a2f202c8d3600688861ec943904cc00a02b812e039804a10883d6111813217b817504bc00a02b84ae01a80aaae1919a18686ee263828604b40af00280aa01a80ae12b413300284ae36f861a263806a04b80e601285de01d800a2639a0a44990faa73a31a1088b26041412f0028a22ae1919a1bb842250ea7061e5912242a928d012c00a12b8a22012812e01d40af18681ae929a3d901cc00a12b806aafe8006035807202b813101cc00a00182e22888f463cc80760a785a2377860e50f8a4201c96de2c98b3e04181ad01cc00a221889a50e81ae5748072340a2ce115413300284221118131012c0d63cb804904cc00a10882e212b8a2201d829e52c412f00282e212b871eb55842211194b1041c8d26bf40d700284ae01a8176035812e01d8f5a26781c6039810626d8132afc818650e888618e418700288d217491321cb8186115413300289b603984ae01d899eafe829e07a85ea3598192073aa6650ea3a21ec92022c983c604c81a9073d122449902a43e84f638382822c98319041c00a01d84ae01a81ae7408105071c00a12b8076267806a07181ae148810602a9126afe90faaf141c72348b8a6bf412f035868e04b81ae2e0804a442913a31980e504bc00a05d84ae01a889a2668639035c00a05d84ae01a84223d981c6035812e06b940a2669159035c00a01a943a073800a01a87961de817612b8a3607487da42c91b203541d30028a4e08c81d250241cf1e58a3607340d7a5d80d5074c92a1c9404b002804ab3b9441012c00a01a82e200d812e02b943a3d788862e088d22d5804a3db8309072c0362fd80ee07280ae03941cb00281ea442819231981ae1e6a3da448943e42aa4729fc402b0028f2e07281ea064806a3d18422071826a07497ea8fb81ae0028bf612380ee158802a36f97f9074ca361e590f2073d0a64a341cb002a83502bc00a3cbacee96a800a01a8f4610881c63cb862a02b41c70028502228888a04b97e902bc00a3798a5601a8a363d18422b3b80ae1e58c4a3558ef29f5893a471944208190f639480d502bc00ab3b80ae50e826a5fa40af002806a3d180ae10841bf99880d7002929a11b40af379812e06b8b3a2fd80ee3ba8cf101ac00a13c97d1001c00a16e800616f846e00285ba00185be129400706f8a361ed85ba001803609a80d606b80ae07180769fc8da2884806a94d8551071c00a1e6912242a911e42f889a0af83d60ab88c215c943a34d875652240d700287b626d83d623482be221943a1eb95d21cb8b6e07381ea1df86ba97c40af1a18619001c00a02b81c6510800601d80d60f541c700285ba005a3ae11b819211c828906fc00a16e817617a81c606f80ae035807600184ae437801506fc00a07185ba05d85ea28d803609a81be51480d601d899e359827eaa2a50a072aa661e6943a06b81e62b495d1072c00a3599122861a6be50241bf002826a00d85ea074943e26b81ca06b88d20af888629a943a966a6f20398b8206f8075072c00a17a82ae392803647b91ea1198a36226899a1e682be447912223090be42aa18650e8e863a09d1a9318e2e5228be62fe8d5a083820a316807a1b341c716e817617a83d505dc00a0c0415b126878206b414b0028f7219d8355046c00a34b8d223d68f0a3219b860d54103223a58502cc9a690c40770028215005c04e00580e6051807606b81e202c8a1e04081762cf857e34d888e226814a6a484dd040c68e05140b305180b21a3817502cc00a07c807611e81e228e8e4e06b89a200580e62cf857e18497fa37891a635380b2076a2b626b892228fa11ab66893600f40b300280760788016039814607c81ae04680d60b781762cf8d661604017002814601d81f206b801604680d605d89a215c81e23788a3a9684017002807621380b2040814607aab86066a182005815609c9a5d040c00a19aac9d02fc6f6345834102cc1da002807605180b2040ac3e056aa864e681ae02fa4ce07180820d28276192861e0a480861d381ca027a55612041c704080be3eb415b002807605180b2040817605683763eb808102ccb722e181c60868d023438f2a37d8212100803a1988dc20328262951a68e02c42130a38fae072c00a02082620d541b7002884d05dc00a013852d051c04e051ad9a13e414701d81e21068bf20f4814607c869e106414701d81e217281f101dc1ae084804e106ad9a)) (q (ReplayFast.packedGroup 6 0x2b8102161854e1338bae0cd863217383e62c0854a0ff8882223861e18d841658841030b8875201185420b383360e383ea01f83e619f40af0eb9cfa132409306b808a00781e60838d0a0eb809207d408b022801e07c810204d81ae05a801202bab7e09b8d1a191864102bc08a040801e10c8bf204196f20cc813e049804e02b4127022801e2fc81e209a812504fca4615b4107022801e10c8bf605a8136235812e055813a04140df986a4f204f80dd04dc16a2348432022801e2fd88d2232812e437810709a8185040c08a007856a040816a234876e10c81ee9868155040c08a198a11a8448a3e005a21e0cca2b5022c216065816a040a8ee04081ae085808a131820e088875608f410305582161bf816a23481962b988ca30a9d8630b810684b89b602a408b05a821676186fe344808a08688ca1dd8c2e041a12e05580ab06581eab60806605c400b04d824e00284b9022c16a34482160658ae676186fe02a810605581020f58ea23a48e2238a8f2e022818230a88d684b813a05e41832b984fe095817b49b821d040c16a05580fe02a8d1208581962b99d861bf897aac5848a30a8b0a2c384420f5808e3a48f2a13f824e040a5e60608249040c1ae25880db065843207a8076842817a019847e199817e18680da0628a16314810102ac16a344821676186fe30b8c72876974217587fe22d8bbe84b83d602a8e2238a96aa11d8156092c0d2093822508fc3e20e182fd088c6420e185f1087c2d60aa41073ab83d501bc10601b84b9086cace34488ca30a42174f28155084ca462f5856d081c38a337832107bc1ee14e8cde143409373e801e024838a08182fd083c382083842d081c3221d585f107cc3820ee83e1076c34600f418f0e4851a0f695820bd40970258ce23318539025c3ee3328541010c1da073403f039803ea3186e500fc0e6063809607c803a03280fa233803e00e804280b8d2107dc2e60808756133411b0b383ae1d484cd00fc11a00f418f02581f2017831a00f803a346811b70d8165027e31600e409702586e6039409710c80e607c801e0278e2a046809600fad82a2440975b3917e0258cca14682fa13a411b039a63ea24a8c600f409f07d8b2610c80e607caab201d8ba211f808e1678e5e081856e353a13e2b49a220278b12046860a6518006232818e00f420711f817e2848a4606e80061628d3507de8c607d80e607c8206258859e00f8b12688abd61b48251081c0e60848216260820600f4217039821207d928607c803a00f9c36081825e3c1a71d084c4e611a831212a420729984d907dce2a81f41f3081816607d88ba07ca8d6039803ea288b1238aa1f298f8785083c756176420b8c580fa1558c2e1a69d863a4a051081e8d6039831a107803d07de8d60c680e507ccd0e07d81f203941f7a35841210b80e60c782f107ccd0e07c8d0ea35865e0ca84bd07cc0e60c3831610a40bf19c80bd07bccca330842d079c7820d081ad074c35a02841cf98083f1036c04e03641cb17c83661d482fd020c47e001400b0028081071c00a0c141bf0028249021c00a02141bb002844506cc00a0ea41ab0028435067c00a0da419300284c1062c00a1514187002843d05fc00a12b416300284d504cc00a16b412f00285b1049c00a3ea4123002903d046c00a28941070029b85038c00ab4d40db0029439035c00a5fa40b30028f6502bc00a60540ab0028f5d023c00a3d8407300293c101bc00a19b402f14a81ee132837e0bf4023244833e039401701c89ee27f89f6282802220380169d68195005c0223028ae21fda21e83d80162e180ad005c00a0088c1a203801601c8a0a27d89fe27ba75a121402301c80225bb8662231a21e2bc806e02a8709008c02201c89ee282806207e803a00b973a59b402f031a8126bd817d008c07203180b688740171ac8072282801683d802e198803a1fe80c681c8c6e9268d22a7286e2aa18a96008812100bc01683d80722038c0a81c8195005c0722828a0627f89ee00b8a7e2a58c0a31b8bde61b80da062808e19880621c28016089a81212c818224281f5023c02e31b8c0a01c8a0a2818bde036811ea0481e900bc02e305810500bc07281c802e1b0880e16d402f01ca0721ac8f3a02387fa203802e3408c863c283560028082046402f01ca072023880e00ea21e1fe89ee348986e2d6a11200b8d9a8ad408f0278072282856a06587f60ac8cfa01b8f2a0d180b2058808e0348172a10a2f283440b3005821e08886da83e40af5be80b236c80e2406a11101cc8ce05a880a203807239a80ae83d80d502bc80e02b8a7e041caf20fe40af202880e39a807202b80d72f5803902bc00a203880a39a80721fea21e04780d65be80ae34b8d220218efa31f8bd619e81260d540d700289f227e80d602b8d2e348808682c8c7e3be837205240af2f580ad035cb86348a0b20e68db2038a4d22c5a6e502ccb860e640af0028b5a02185b501cdd861fb880aa338a0d012c00a1a24007002806a12b804a) (ReplayFast.packedGroup 6 0x1140130088a42291a496001887e2798012983919e10c807600fa1ee00c401300880022b6802a2908a46925800621f80e6a3182a2004856a05780663a980de0b4801e071947602f845a1f09b3500aceae001802a1b0887e147402b0088ae63ab8a42291a49600189e60179cfa8fe802a1a081ae02e800100ac87e10ca47621c803d008ca4627a89e2277802219881420058ea61448525008ceae04540070018232000401f0ec83ca08d9c1d001ca460078006008802a00780060088a463ab8035008c9ee054a281001c01e01380220018a460129cfa08e404b0008a46290a4de029859a048847e177807500dc2be0269cfa044402b00d80ad001c01e008804e3ab81ae29180a200e806a001847e01d809200a8432039a8c60f74023291801e0138a420088eae028803a92589b6001847e01d910a0fd8242a31aae500dc2ce73e809e0ed8691008c01e0088a4229180621c140230078a46013802273e85b63aea8d6823808201d402304481421a5a3162f1805a086a6aa82b401f02c8a46290804e198a49602f804a10c80ca007832e00d8021032cbf601a40bf6ca9b920ed8641012c09201d8a4202c81c2234804e291804a11f812102cca463ab8eba6e686c21af862e9f180921798075027c5961a440230138021025c04e05d40933d1809236982a5024cf46154823a02486c24218d7d024e6c2237a8d5010c20a1a5401bb3089bab60801900cc43211f81b9005c2e6000801606d402309a8005005c03a19880ca0059a5e1578655005c66200e809200883fa2a28a7e83c80020f0a8ce00580320689772010933234681ae1d58201024c0ca2f58da604f9a5e14d4023008808e0504023198803a0328bd6008813e697855e1248531008c1420fe866200ea8ca0328bd60f0a8ce3a98516008aab225e8092059836e4378225024c40e0ce4023198803aa3280ca8ba80222ae840a3ca898200e8662032825ea049179010c6a60ed8041022c966193a971010c6a60e99d2500bc75a1d39a960e79a35000c08a000802e018880e2b8870e03e80c603380860108439021cc2e66780ea0a54043022800200b88d215d402f022800201083d600b805e2b9a6c2a33807a1559d8606685fe28280c6af681fa006880682aa07a8a581e605981be122a22a83182ee062407b155824604a8166201a5fa66d80fa3a48606073402f000808a05b800201083d600b8e920228556015dd861a680267a181e900fc16204c888a01380d500bc08a01083d600f800297e80b2079919e2de81aeab3802d011c05e10e80f900bc65a00b81d602487520df84cd010c00202280be06b88d21d1aa5203ba60e079a89a08e4003007808a01080560008432025835e2c1808603d80f20118ad6568880a836807a189803a194862101ec01e0d780962c18bf20a68db2444810606783ee0e2a2ea0d94047007804201584320d7800206b807a01181fd021c05610c800206b8042007808a02780ae8468ce219640030158042007808a0f5803e0b8810203d8432025835e2c18b8e2df80e2021859e29180ea07e81b23c080020e28ce20b383668788d960b240031d083ee12a83821da80021768f8a42084e1041c0ea04f4087021813e02c4103022804201583d600f801e10c812e025835e06c80ae05887b221d80fa958805e00e40af00783ee0b3838a73e8365015c042022805600580ae07f823a03b81ad02bc0420158016022803e98380ad015c04202280560408d263488b8a00f4103040803a01090c5040c056010808a03ba3fe83d40ef079a60ea31409f06b808a0b982ce01e875ab4f8201010c04223388d2015c08a027805608e9cfa16d409f018a11a0274043022815200783d600f810223289b603b99b610c80762fd847e0618042016a121040c08a00783d606b810607681021fe843208381ee6998205040c3d604181ae007808a10c810273ea11a081820d041c08a22e804600e80ca02880f62008bd607ea07a25e8aa5040c03a007808a08081ee3379a660768279028c0ca01fd22203e407b0b9801e0468659011c05610c808a189803e0cd805602b810205482e20078bea2fd807e17682da10982f2011807a0288f863e2a146420a83e1b7853a1228e261b5853e141845d01fc08a0078cca01f82669dd84ed01fc01e33284620e2808a189849600f833601581020b8810617c837a0c98046122807e0288e020e541070078cca118808a189849600f833601581020b880ca2a9a2ea25e84ea1538e0201f8046074858d040c08a00783820e282fe0328432332a2ea14640af01581ae007865a02b83da338843102bc08a06b801e196838a02480ca02ba2ea02540af0158431024c5f21d48365015ccbe06b808a00f82e2007809223381e61968d020eb838a0728056132851a0cd811e0ba818e0e483e6152844e1058189015c01e0eb81ae02b875201185420b3833601583e902bc2e215384ce0cd85ce0139835024ccbe06b808a00f82e200780923468d0219683ae0e281ca))) (q (q (ReplayFast.packedGroup 4 0x80063048092345807616480a611f8616008861a1b281a9008c00a03180c28a040130028012203870e0188ae203e80ce031843a2348085004c00a05b802200280123998e623a48696042a8d5004c00a001802a00484b682a402b00180560024023002878220188d2667a6aa05b80223a480ea2b98695008c00a201800600880131938011008c00a001869a7619e8682b400b002856a008800600a849e15bab8e2f5402b001ac12007c49e15b400b008800600a816a0028c1a23287e622d801e06ba8ce00c8e9208b9d86283815603fa8d2034a5d2053801a07780d9002c16a00a80222b9800600b88d21938c2a9f18e662f086fe283806e002815500bc16a00a80222b9800606ba11a00da8ce00c8e92345843230aa7c62f09d86283818a112800205586fa0d8875600b89ba02a403700c8d16235813a0554033a9a86c100bcae69f18c2a25e84c500ac02a00b84a207a402fae1819a199402bae3a10d008c3be1a8866206580069d68e921bc401f0518255004c05ea33abd9001c02a29180060088a42925801221f80021e081ae00c9cfa00b834d004c02a2908a46008a496001801206b801e00cc00200c875208a85c2178403302f80520f29edd007c87e) (ReplayFast.packedGroup 3 0x3c8012005801a1278211006c00a00888ce003801200580f603c800616d801a0238e5e00740230038012005800a03c800602d81ea134a13615b40130648001003c00a05b800a0048576003802230680fa017823a3438d160564023002801215d81ae0008022201810e00481ae10c800e008802600a807611f800a03d8806a3381669b08c1e0008be201e81ea18081a605f81be18682ba285863e4b2857a112807100ac00a03d801a9b04023003807e002400f002800e03c8022010800a03c802210e80c603080ce0018ae6a33a7c24a0808a84b402310e800a03c801215d81ae)) (q (ReplayFast.packedGroup 1 0x1809617b8001001c006002800e004801600e9d8601780fa8fe80c6a33abda397a2820524017003800a0049cfa00080160644013003800a) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z528:=zu 10 0 [8,26,42] (by decide)
  have Z531:=zu 10 0 [14,26,42] (by decide)
  have Z532:=zu 10 0 [2,26,42] (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z625:=zu 12 0 [13,8,44] (by decide)
  have Z627:=zu 12 0 [13,4,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1857:=zu 35 0 [43,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2278:=zu 43 1 [42,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2453:=zu 47 0 [43,39,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2803:=zu 54 0 [52,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3009:=zu 58 0 [59,42,26] (by decide)
  have Z3018:=zu 58 0 [62,42,26] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  intro h14 h16 h22 h27 h64 h68 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34446 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 18 5 (by decide)),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.1⟩,⟨Z1169,(zp true [14,25,61] [] 0 0 (by decide)),Z1169,Z1169⟩,⟨Z1984,(zp true [31,41,59] [] 0 0 (by decide)),Z1984,Z1984⟩,⟨Z2755,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2755,Z2755⟩⟩,⟨⟨Z316,(zb 42 5 (by decide)),Z316,Z316⟩,⟨Z1340,(zp true [19,25,35] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨Z2178,(R (zp false [3,39] [46] 0 1 (by decide)) u68 68),Z2178,Z2178⟩,⟨Z2871,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z618,(zp true [14,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(zp true [22,31,55] [] 0 0 (by decide)),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u68 68),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3052,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z997,(zp true [35,61] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1779,(zp true [25,55,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3242,(R (R (zp false [23,57,63] [] 0 0 (by decide)) u64 64) u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 26 4 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1202 22),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2009,(zp true [35,41,55] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨Z2791,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2791,Z2791⟩⟩,⟨⟨Z340,(zb 51 2 (by decide)),Z340,Z340⟩,⟨(R u27 Z1363 27),(zp true [19,31,35] [] 0 0 (by decide)),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z729 16),(zp true [22,38] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1586,(zp true [22,41,61] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u68 68),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R Z3104 u92 92),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(zp true [41,55] [32] 0 1 (by decide)),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1837,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1837,Z1837⟩,⟨Z2650,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2650,Z2650⟩,⟨Z3299,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(zp true [14,37,61] [] 0 0 (by decide)),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨Z2050,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z2050,Z2050⟩,⟨Z2821,(zp false [17,18,39] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 59 0 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1426,(zp true [19,41,62] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [23,29] [46] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2971,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2971,Z2971⟩⟩,⟨⟨Z883,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z883,Z883⟩,⟨Z1625,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u68 68),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R Z3181 u64 64),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [59,62] [32] 0 1 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1886 u68 68),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨Z2671,(zp false [5,30,33] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3337,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zb 38 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1318,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1318,Z1318⟩,⟨(R u72 Z2085 72),(zp true [41,55,62] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 6 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1526,(zp true [22,25,62] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk45.1.2.2.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2993,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2993,Z2993⟩⟩,⟨⟨Z968,(zp true [31,41] [32] 0 1 (by decide)),Z968,Z968⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,35,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3203,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u22 Z1113 22),(zp true [14,22,31] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1955,(zp true [31,35,61] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3452,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 22 3 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1187,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1187,Z1187⟩,⟨Z1989,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),Z1989,Z1989⟩,⟨Z2771,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R Z322 u8 8),(zb 44 4 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1350,(zp true [19,25,59] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨Z2201,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Z2201,Z2201⟩,⟨Z2878,(zp false [17,29,51] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zp true [14,61] [32] 0 1 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1574,(zp true [22,35,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2329,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u68 68),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1001,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z1001,Z1001⟩,⟨Z1784,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨bk113.2.1.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3252,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 28 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1208,(zp true [14,31,62] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2018,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),Z2018,Z2018⟩,⟨Z2797,(zp false [9,29,57] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z383 72),(zb 53 2 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1367 27),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2947,(zp false [18,20,39] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R Z772 u80 80),(zp true [22,61] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1590 27),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u27 Z1590 27),(R u27 Z1590 27)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [3,23,51] [] 0 0 (by decide)) u68 68) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u22 Z1044 22),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1850,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1850,Z1850⟩,⟨Z2659,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2659,Z2659⟩,⟨Z3308,(zp false [24,53,54] [] 0 0 (by decide)),Z3308,Z3308⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 34 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),(zp true [14,38,55] [] 0 0 (by decide)),(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨Z2055,(zp true [38,41,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2828,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z459,(zb 59 3 (by decide)),Z459,Z459⟩,⟨Z1477,(R (zp true [19,47,62] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2978,(zp false [18,29,51] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z924,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z924,Z924⟩,⟨(R u16 Z1637 16),(zp true [25,31,37] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u68 68),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3186,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u22 Z1101 22),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1890,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z1890,Z1890⟩,⟨Z2675,(zp false [5,33,53] [] 0 0 (by decide)),Z2675,Z2675⟩,⟨Z3355,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(zb 39 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1322,(zp true [14,59,61] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u72 Z2094 72),(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2847,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(zb 62 4 (by decide)),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u14 Z1531 14),(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨bk45.1.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2997,(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R (R Z984 u81 81) u91 91),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z1749,(zp true [25,38,59] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3207,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1148,(zp true [14,22,59] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1965,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3458,(zp false [29,33,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 4 (by decide)),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.1⟩,⟨Z1191,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1191,Z1191⟩,⟨Z1993,(zp true [31,55,61] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2781,(R (zp false [9,23,54] [] 0 0 (by decide)) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z329 72),(zb 47 1 (by decide)),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1354 u92 92),(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2205,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2205,Z2205⟩,⟨(R Z2889 u88 88),(zp false [17,30,53] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [19,47] [32] 0 0 (by decide)) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u27 Z1578 27),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (zp false [3,18,39] [] 0 0 (by decide)) u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3083,(zp false [20,29,51] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z1005,(zp true [37,62] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3261,(zp false [24,29,30] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 28 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1216 22),(zp true [14,35,55] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2032,(zp true [35,61,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2807,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2807,Z2807⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(zb 55 1 (by decide)),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u27 Z1383 27),(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,29] [40] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2958,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z776,(zp true [25,35] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1607,(zp true [22,61,62] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u68 68) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z1057,(R (zp true [47,61] [16] 0 0 (by decide)) u112 112),Z1057,Z1057⟩,⟨Z1858,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z1858,Z1858⟩,⟨Z2663,(zp false [5,29,30] [] 0 0 (by decide)),Z2663,Z2663⟩,⟨(R Z3315 u112 112),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(zb 35 3 (by decide)),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1310,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1310,Z1310⟩,⟨Z2063,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z2063,Z2063⟩,⟨Z2833,(zp false [17,20,51] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R Z483 u12 12),(zb 61 0 (by decide)),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1490,(zp true [19,59,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z2984,(zp false [18,30,51] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1655,(zp true [25,31,55] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [3,39,51] [] 0 0 (by decide)) u68 68),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3195,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u22 Z1105 22),(zp true [14,19,41] [] 0 0 (by decide)),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2679,(zp false [5,53,57] [] 0 0 (by decide)),Z2679,Z2679⟩,⟨Z3385,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z247,(zb 41 3 (by decide)),Z247,Z247⟩,⟨Z1326,(zp true [19,22,31] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2856,(zp false [17,24,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,25] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u22 (R u14 Z1536 14) 22),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R u22 (R u14 Z1536 14) 22),(R u22 (R u14 Z1536 14) 22)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u68 68),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z989,(zp true [31,61] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1768,(zp true [25,41,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3211,(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1154,(zp true [14,25,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z1969,(zp true [31,37,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨Z2734,(zp false [9,17,24] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3464,(zp false [29,39,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 25 4 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1195 u88 88),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,(zp true [31,61,62] [] 0 0 (by decide)),Z1999,Z1999⟩,⟨(R Z2785 u86 86),(zp false [9,24,53] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z333 72),(m.conC 10 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1358,(R (zp true [19,28,55] [] 0 0 (by decide)) u93 93),Z1358,Z1358⟩,⟨bk43.2.1.1.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(zp true [22,25] [32] 0 1 (by decide)),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1582,(zp true [22,38,61] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u68 68),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3100 u92 92),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1009,(zp true [38,59] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2645,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2645,Z2645⟩,⟨Z3292,(zp false [24,29,57] [] 0 0 (by decide)),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(zb 31 2 (by decide)),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u27 Z1255 27),(zp true [14,37,38] [] 0 0 (by decide)),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2046,(zp true [37,41,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2816,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2816,Z2816⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 55 4 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R u27 Z1417 27),(R (zp true [19,38,47] [] 0 0 (by decide)) u112 112),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2965,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (zp true [25,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1620 u91 91) u93 93),(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u68 68),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3153 u93 93),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(zp true [55,59] [32] 0 1 (by decide)),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1877,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z1877,Z1877⟩,⟨Z2667,(zp false [5,29,53] [] 0 0 (by decide)),Z2667,Z2667⟩,⟨Z3322,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z194,(zb 37 3 (by decide)),Z194,Z194⟩,⟨Z1314,(zp true [14,41,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2078,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z2078,Z2078⟩,⟨Z2837,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z499 76),(zb 61 3 (by decide)),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u14 Z1522 14),(zp true [22,25,35] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2988,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u27 Z941 27),(zp true [31,38] [32] 0 0 (by decide)),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(zp true [25,35,41] [] 0 0 (by decide)),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u68 68),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3199,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u22 Z1109 22),(zp true [14,19,61] [] 0 0 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨bk109.1.1.2.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3405,(zp false [29,30,39] [] 0 0 (by decide)),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),(zb 42 1 (by decide)),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1332,(zp true [19,22,61] [] 0 0 (by decide)),Z1332,Z1332⟩,⟨Z2155,(zp true [55,61,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(zp true [14,31] [32] 0 1 (by decide)),(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1558,(zp true [22,31,37] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,9,39] [] 0 0 (by decide)) u68 68),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z993,(zp true [35,41] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1772,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R Z3236 u64 64),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1160,(zp true [14,25,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1979,(zp true [31,38,59] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨(R u22 Z2749 22),(zp false [9,17,57] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3498,(zp false [29,51,54] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 21 0 (by decide)),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨Z1170,(zp true [14,25,62] [] 0 0 (by decide)),Z1170,Z1170⟩,⟨Z1985,(zp true [31,41,61] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2762,(zp false [9,20,53] [] 0 0 (by decide)),Z2762,Z2762⟩⟩,⟨⟨Z319,(zb 44 0 (by decide)),Z319,Z319⟩,⟨Z1341,(zp true [19,25,37] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2180,(zp false [5,17] [40] 1 0 (by decide)),Z2180,Z2180⟩,⟨Z2872,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1571 u78 78) u86 86),(zp true [22,31,59] [] 0 0 (by decide)),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,17,39] [] 0 0 (by decide)) u68 68),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3067,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨Z998,(zp true [35,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨Z1780,(zp true [25,59,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3244,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1203 22),(zp true [14,31,55] [] 0 0 (by decide)),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2012,(zp true [35,41,59] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2794,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2794,Z2794⟩⟩,⟨⟨Z343,(zb 51 4 (by decide)),Z343,Z343⟩,⟨(R u27 Z1364 27),(zp true [19,31,37] [] 0 0 (by decide)),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(zp true [22,41,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.2.1.2.1.2,(R (R (R (zp false [3,23,27] [] 0 0 (by decide)) u68 68) u88 88) u92 92),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3105,(zp false [20,39,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(zp true [41,59] [32] 0 1 (by decide)),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1844,(R (zp true [28,35,61] [] 0 0 (by decide)) u93 93),Z1844,Z1844⟩,⟨Z2651,(zp false [5,24,53] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3301,(zp false [24,51,53] [] 0 0 (by decide)),Z3301,Z3301⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 33 3 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(zp true [14,37,62] [] 0 0 (by decide)),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨Z2051,(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),Z2051,Z2051⟩,⟨Z2822,(zp false [17,18,51] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 59 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1428,(R (zp true [19,47,55] [] 0 0 (by decide)) u112 112),Z1428,Z1428⟩,⟨(R u107 Z2241 107),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u22 Z894 22),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1628 16),(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u68 68),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R Z3182 u64 64),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u22 Z1098 22),(zp true [61,62] [32] 0 1 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1887 u68 68),(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨Z2672,(zp false [5,30,53] [] 0 0 (by decide)),Z2672,Z2672⟩,⟨Z3351,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(zb 38 2 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1319,(zp true [14,55,59] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2087,(zp true [41,59,61] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2843,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z512,(zb 62 1 (by decide)),Z512,Z512⟩,⟨(R u22 (R u14 Z1527 14) 22),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R u22 (R u14 Z1527 14) 22),(R u22 (R u14 Z1527 14) 22)⟩,⟨bk45.2.1.1.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2994,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z969,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),Z969,Z969⟩,⟨Z1731,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3204,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z1114 22),(zp true [14,22,41] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1959,(zp true [31,35,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3454,(zp false [29,33,39] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 23 0 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1188,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1188,Z1188⟩,⟨Z1990,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),Z1990,Z1990⟩,⟨Z2772,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z323 u8 8),(zb 44 5 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1351,(zp true [19,25,61] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨Z2202,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2202,Z2202⟩,⟨Z2880,(zp false [17,29,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1575,(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u68 68) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3076,(zp false [20,29,30] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨Z1002,(zp true [37,55] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3255,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1210,(zp true [14,35,37] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z2020,(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨Z2803,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2803,Z2803⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(m.conC 3 (by decide)),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1368 27),(zp true [19,31,55] [] 0 0 (by decide)),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2949,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z2949,Z2949⟩⟩,⟨⟨(R Z773 u80 80),(zp true [22,62] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1591 27),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [3,23,53] [] 0 0 (by decide)) u68 68) u88 88),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨bk45.2.2.1.2.2.2,(zp false [20,51,54] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R u22 Z1050 22),(R (zp true [47,59] [16] 0 0 (by decide)) u112 112),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1853,(R (zp true [28,37,62] [] 0 0 (by decide)) u93 93),Z1853,Z1853⟩,⟨Z2660,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z2660,Z2660⟩,⟨(R Z3311 u112 112),(zp false [24,53,57] [] 0 0 (by decide)),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1307,(zp true [14,38,59] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2057,(zp true [38,41,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2829,(zp false [17,20,29] [] 0 0 (by decide)),Z2829,Z2829⟩⟩,⟨⟨(R u14 Z466 14),(zb 59 4 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1487,(zp true [19,55,59] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2979,(zp false [18,29,53] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z925,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z925,Z925⟩,⟨(R u16 Z1639 16),(zp true [25,31,38] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,33,53] [] 0 0 (by decide)) u68 68),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3188,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u22 Z1102 22),(zp true [14,19,31] [] 0 0 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨bk45.1.1.2.2.1,(R (zp true [28,55,61] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2676,(zp false [5,39,53] [] 0 0 (by decide)),Z2676,Z2676⟩,⟨Z3357,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(zb 41 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1323,(zp true [14,59,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨(R Z2096 u112 112),(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2850,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(zb 62 5 (by decide)),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1532,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),Z1532,Z1532⟩,⟨bk45.2.1.1.2.2.2,(zp false [30,53] [40] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z2998,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z2998,Z2998⟩⟩,⟨⟨(R Z985 u81 81),(zp true [31,59] [16] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1754,(zp true [25,38,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3208,(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1149,(zp true [14,22,61] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1966,(zp true [31,37,55] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3460,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 25 0 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z1192,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1192,Z1192⟩,⟨Z1994,(zp true [31,55,62] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨(R Z2782 u86 86),(R (R (zp false [9,23,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u72 Z330 72),(zb 47 2 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1355 u92 92),(R (zp true [19,28,37] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2206,(zp false [5,29] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨(R Z2890 u88 88),(zp false [17,33,53] [] 0 0 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [19,47] [32] 0 1 (by decide)) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1579 27),(zp true [22,38,41] [] 0 0 (by decide)),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,18,51] [] 0 0 (by decide)) u68 68),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3089,(zp false [20,29,53] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z1006,(zp true [38,41] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨Z2628,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩,⟨Z3262,(zp false [24,29,39] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1219,(zp true [14,35,59] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2041,(zp true [37,38,41] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2809,(zp false [9,53,54] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(zb 55 2 (by decide)),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1385 27),(zp true [19,35,59] [] 0 0 (by decide)),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2959,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(zp true [25,38] [32] 0 1 (by decide)),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1608,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [3,27,39] [] 0 0 (by decide)) u68 68) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z1084,(R (zp true [47,61] [32] 0 0 (by decide)) u112 112),Z1084,Z1084⟩,⟨Z1862,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),Z1862,Z1862⟩,⟨Z2664,(zp false [5,29,33] [] 0 0 (by decide)),Z2664,Z2664⟩,⟨(R Z3316 u112 112),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 37 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1311,(zp true [14,41,55] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2066,(zp true [38,59,61] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2834,(zp false [17,20,53] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u76 Z488 76),(zb 61 1 (by decide)),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,(zp true [19,61,62] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2985,(zp false [18,30,57] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨(R Z933 u81 81),(zp true [31,35] [32] 0 1 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp true [25,31,59] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2522,(R (zp false [3,39,53] [] 0 0 (by decide)) u68 68),Z2522,Z2522⟩,⟨Z3196,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨bk109.1.1.2.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2680,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩,⟨Z3386,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z255 14) 22),(zb 41 4 (by decide)),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨Z1327,(zp true [19,22,37] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2859,(zp false [17,24,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u22 Z1537 22),(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u68 68),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z990,(zp true [31,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1769,(zp true [25,41,61] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R Z3232 u64 64),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1155,(zp true [14,25,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1972,(zp true [31,38,41] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2742,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2742,Z2742⟩,⟨Z3465,(zp false [29,39,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 26 0 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨(R Z1197 u88 88),(zp true [14,31,37] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2000,(zp true [35,37,41] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨(R Z2786 u86 86),(zp false [9,24,57] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u72 Z334 72),(zb 48 2 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1359 u92 92),(R (zp true [19,28,59] [] 0 0 (by decide)) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,63] [40] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u14 Z688 14),(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u27 Z1583 27),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u27 Z1583 27),(R u27 Z1583 27)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [3,20,33] [] 0 0 (by decide)) u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3101 u92 92),(zp false [20,30,51] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1019,(zp true [38,61] [32] 0 1 (by decide)),Z1019,Z1019⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2646,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2646,Z2646⟩,⟨Z3294,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,(zb 31 3 (by decide)),Z88,Z88⟩,⟨(R u27 Z1266 27),(zp true [14,37,41] [] 0 0 (by decide)),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2047,(zp true [37,41,61] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2817,(zp false [17,18,20] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z429,(zb 57 1 (by decide)),Z429,Z429⟩,⟨(R u27 Z1418 27),(zp true [19,38,59] [] 0 0 (by decide)),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2966,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(zp true [25,55] [32] 0 1 (by decide)),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u49 Z2505 49),(R (zp false [3,29,33] [] 0 0 (by decide)) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(zp true [55,61] [32] 0 1 (by decide)),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1880,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z1880,Z1880⟩,⟨Z2668,(zp false [5,29,54] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3324,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(zb 37 4 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1315,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1315,Z1315⟩,⟨(R u72 Z2079 72),(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2838,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z500 76),(zb 61 4 (by decide)),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1523,(zp true [22,25,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2989,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u27 Z953 27),(zp true [31,38] [32] 0 1 (by decide)),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u68 68),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3200,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u22 Z1110 22),(zp true [14,19,62] [] 0 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1943,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1943,Z1943⟩,⟨bk49.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3413,(zp false [29,30,51] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u72 Z286 72),(zb 42 2 (by decide)),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1333,(zp true [19,22,62] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2175,(zp true [59,61,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2867,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(zp true [14,35] [32] 0 1 (by decide)),(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(zp true [22,31,38] [] 0 0 (by decide)),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,17,18] [] 0 0 (by decide)) u68 68),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk107.2.2.2.1.1,(zp false [20,24,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z994,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z994,Z994⟩,⟨Z1774,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1774,Z1774⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3237,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z1161,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1161,Z1161⟩,⟨Z1981,(zp true [31,38,61] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R u22 Z2750 22),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3500,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 21 4 (by decide)),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨Z1185,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1185,Z1185⟩,⟨Z1987,(zp true [31,41,62] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2763,(zp false [9,20,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z320,(zb 44 1 (by decide)),Z320,Z320⟩,⟨Z1342,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),Z1342,Z1342⟩,⟨Z2195,(zp false [5,17] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2874,(zp false [17,29,33] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(zp true [14,55] [32] 0 1 (by decide)),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1572,(zp true [22,31,61] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u68 68),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3073 u64 64),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z999,(zp true [37,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1781,(zp true [25,59,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3246,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 27 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u22 Z1205 22),(zp true [14,31,59] [] 0 0 (by decide)),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2015,(zp true [35,41,62] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2795,(R (R (zp false [9,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z346,(zb 51 5 (by decide)),Z346,Z346⟩,⟨(R u27 Z1365 27),(zp true [19,31,38] [] 0 0 (by decide)),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,29] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2942,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z750,(zp true [22,55] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1588,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1588,Z1588⟩,⟨(R (R Z2381 u78 78) u112 112),(R (R (zp false [3,23,29] [] 0 0 (by decide)) u68 68) u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(zp true [41,61] [32] 0 1 (by decide)),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1847,(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),Z1847,Z1847⟩,⟨Z2653,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z2653,Z2653⟩,⟨Z3303,(zp false [24,51,54] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R Z1304 u81 81) u91 91),(zp true [14,38,41] [] 0 0 (by decide)),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2052,(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),Z2052,Z2052⟩,⟨Z2823,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z2823,Z2823⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 59 2 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1431,(R (zp true [19,47,59] [] 0 0 (by decide)) u112 112),Z1431,Z1431⟩,⟨Z2242,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2242,Z2242⟩,⟨Z2975,(zp false [18,29,33] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z907,(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),Z907,Z907⟩,⟨(R u16 Z1631 16),(R (zp true [25,28,62] [] 0 0 (by decide)) u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u68 68),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3183,(R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u22 Z1099 22),(zp true [14,19,22] [] 0 0 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z1888 u68 68),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨Z2673,(zp false [5,30,57] [] 0 0 (by decide)),Z2673,Z2673⟩,⟨Z3352,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(zb 38 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1320,(zp true [14,55,61] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R u72 Z2088 72),(zp true [41,59,62] [] 0 0 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2844,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(zb 62 2 (by decide)),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u22 Z1528 22),(R (zp true [22,28,35] [] 0 0 (by decide)) u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z2995,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2995,Z2995⟩⟩,⟨⟨Z972,(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),Z972,Z972⟩,⟨Z1742,(zp true [25,38,41] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3205,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u22 Z1115 22),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1962,(zp true [31,37,38] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3455,(zp false [29,33,51] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 23 1 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.1⟩,⟨Z1189,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1189,Z1189⟩,⟨Z1991,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),Z1991,Z1991⟩,⟨Z2774,(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),Z2774,Z2774⟩⟩,⟨⟨(R Z325 u8 8),(m.conC 4 (by decide)),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1352,(zp true [19,25,62] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨Z2203,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),Z2203,Z2203⟩,⟨Z2883,(zp false [17,29,57] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [19,31] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1576,(zp true [22,35,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u68 68) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3077 u64 64),(zp false [20,29,33] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1003,(zp true [37,59] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3258,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 28 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1212 22),(zp true [14,35,38] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2021,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z2021,Z2021⟩,⟨Z2804,(zp false [9,51,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(zb 54 5 (by decide)),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u27 Z1381 27),(zp true [19,31,59] [] 0 0 (by decide)),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2953,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(zp true [22,55,61] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u68 68) u88 88),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u22 Z1051 22),(R (zp true [47,59] [32] 0 0 (by decide)) u112 112),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1856,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),Z1856,Z1856⟩,⟨Z2661,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2661,Z2661⟩,⟨(R Z3313 u112 112),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1308,(zp true [14,38,61] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2060,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2060,Z2060⟩,⟨Z2830,(zp false [17,20,30] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z477 14),(m.conC 0 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1488,(zp true [19,55,62] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [23,63] [40] 0 0 (by decide)) u64 64) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2982,(zp false [18,29,54] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u16 Z1642 16),(zp true [25,31,41] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,33,57] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3191,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),Z3191,Z3191⟩⟩,⟨⟨(R u22 Z1103 22),(zp true [14,19,37] [] 0 0 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2677,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z2677,Z2677⟩,⟨Z3359,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.2.2.2.2,(zb 41 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1324,(zp true [14,61,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2852,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [14,19] [32] 0 1 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u22 (R u14 Z1533 14) 22),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u22 (R u14 Z1533 14) 22),(R u22 (R u14 Z1533 14) 22)⟩,⟨(R u45 Z2312 45),(R (zp false [3,5,20] [] 0 0 (by decide)) u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z986 u81 81) u91 91),(zp true [31,59] [32] 0 0 (by decide)),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1755,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3209,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1151,(zp true [14,22,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1967,(zp true [31,37,59] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3462,(zp false [29,39,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 25 1 (by decide)),(R (zp false [33,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.1.2⟩,⟨Z1193,(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),Z1193,Z1193⟩,⟨Z1995,(zp true [31,59,61] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R Z2783 u86 86),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u72 Z331 72),(zb 47 3 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1356 u92 92),(R (zp true [19,28,38] [] 0 0 (by decide)) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2891 u88 88),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(zp true [19,59] [32] 0 1 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1580,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u68 68) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3095,(zp false [20,29,54] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z1007,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z1007,Z1007⟩,⟨Z1807,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1807,Z1807⟩,⟨Z2633,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2633,Z2633⟩,⟨Z3263,(zp false [24,29,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 31 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1226 u8 8),(zp true [14,35,61] [] 0 0 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2043,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),Z2043,Z2043⟩,⟨Z2810,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(zb 55 3 (by decide)),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u27 Z1414 27),(zp true [19,35,62] [] 0 0 (by decide)),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,39] [40] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2960,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(zp true [25,41] [16] 0 0 (by decide)),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨Z1618,(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),Z1618,Z1618⟩,⟨(R u16 Z2453 16),(R (R (zp false [3,27,51] [] 0 0 (by decide)) u68 68) u92 92),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1866,(R (zp true [28,38,61] [] 0 0 (by decide)) u93 93),Z1866,Z1866⟩,⟨Z2665,(zp false [5,29,39] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3317,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(zb 37 1 (by decide)),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1312,(zp true [14,41,59] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R Z2074 u8 8),(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2835,(zp false [17,20,57] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z489 76),(m.conC 7 (by decide)),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1520,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),Z1520,Z1520⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2986,(zp false [18,39,51] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(zp true [31,37] [32] 0 1 (by decide)),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R (R Z1674 u80 80) u92 92),(zp true [25,31,61] [] 0 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,39,54] [] 0 0 (by decide)) u68 68),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3197,(R (R (R (zp false [23,27,63] [] 0 0 (by decide)) u64 64) u88 88) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u22 Z1107 22),(zp true [14,19,55] [] 0 0 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨bk109.1.1.2.1.2,(zp true [31,35,37] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2681,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),Z2681,Z2681⟩,⟨Z3388,(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z264 14) 22),(zb 41 5 (by decide)),(R u22 (R u14 Z264 14) 22),(R u22 (R u14 Z264 14) 22)⟩,⟨Z1328,(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),Z1328,Z1328⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [55,59,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2861 u64 64),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(zp true [14,31] [16] 0 0 (by decide)),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u68 68) 76) u80 80) u92 92)⟩,⟨(R u14 Z1538 14),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,5,53] [] 0 0 (by decide)) u68 68),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,24,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z991,(zp true [35,37] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1770,(zp true [25,41,62] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R Z3234 u64 64),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1156,(zp true [14,25,37] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1973,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1973,Z1973⟩,⟨(R u22 Z2747 22),(zp false [9,17,29] [] 0 0 (by decide)),(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3472,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 26 1 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.2⟩,⟨(R Z1198 u88 88),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2006,(zp true [35,38,41] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2787,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z335 72),(zb 48 4 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1361 27),(R (zp true [19,28,61] [] 0 0 (by decide)) u93 93),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u14 Z696 14),(zp true [22,31] [32] 0 1 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u27 Z1584 27),(zp true [22,41,55] [] 0 0 (by decide)),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (zp false [3,20,39] [] 0 0 (by decide)) u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3102 u92 92),(zp false [20,30,53] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(zp true [38,62] [32] 0 1 (by decide)),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2647,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Z2647,Z2647⟩,⟨Z3295,(zp false [24,30,53] [] 0 0 (by decide)),Z3295,Z3295⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u27 Z1267 27),(zp true [14,37,55] [] 0 0 (by decide)),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2048,(zp true [37,41,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2818,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 2 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u27 Z1420 27),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2968,(zp false [18,24,29] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [25,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1622 u93 93),(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u68 68),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3179 u64 64),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(zp true [55,62] [32] 0 1 (by decide)),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1884,(R (zp true [28,41,61] [] 0 0 (by decide)) u93 93),Z1884,Z1884⟩,⟨Z2669,(zp false [5,29,57] [] 0 0 (by decide)),Z2669,Z2669⟩,⟨Z3325,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 37 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1316,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1316,Z1316⟩,⟨Z2081,(zp true [41,55,59] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2839,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z501 76),(zb 61 5 (by decide)),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u22 Z1524 22),(zp true [22,25,41] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u107 (R u76 Z2278 76) 107),(zp false [29,53] [40] 0 0 (by decide)),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2990,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u27 Z954 27),(zp true [31,41] [16] 0 0 (by decide)),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3201,(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u22 Z1111 22),(zp true [14,22,25] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1949,(zp true [31,35,55] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3417,(zp false [29,30,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(zb 42 3 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1338,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1338,Z1338⟩,⟨Z2176,(R (zp false [3,29] [40] 1 0 (by decide)) u68 68),Z2176,Z2176⟩,⟨Z2868,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),(zp true [14,37] [32] 0 1 (by decide)),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [22,31,41] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,17,20] [] 0 0 (by decide)) u68 68),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z995,(zp true [35,55] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1775,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk49.2.1.2.1.1,(zp false [5,20,24] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3239,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3239,Z3239⟩⟩,⟨⟨Z1164,(zp true [14,25,55] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z1982,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1982,Z1982⟩,⟨Z2751,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),Z2751,Z2751⟩,⟨Z3501,(zp false [29,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 22 0 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1186,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z1186,Z1186⟩,⟨Z1988,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z1988,Z1988⟩,⟨Z2768,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u8 8),(zb 44 2 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1343,(zp true [19,25,55] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2197,(zp false [5,20] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z2877,(zp false [17,29,39] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(zp true [14,59] [32] 0 1 (by decide)),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u27 Z1573 27),(zp true [22,31,62] [] 0 0 (by decide)),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2328 109),(R (zp false [3,17,53] [] 0 0 (by decide)) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3074 u64 64),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1000,(zp true [37,41] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1782,(zp true [25,61,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3250,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 27 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1206,(zp true [14,31,61] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2017,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z2017,Z2017⟩,⟨Z2796,(zp false [9,29,53] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z352,(zb 53 1 (by decide)),Z352,Z352⟩,⟨(R u27 Z1366 27),(zp true [19,31,41] [] 0 0 (by decide)),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2225 43),(zp false [17,29] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(zp false [18,20,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z764,(zp true [22,59] [32] 0 1 (by decide)),Z764,Z764⟩,⟨(R u27 Z1589 27),(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),(R u27 Z1589 27),(R u27 Z1589 27)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [3,23,39] [] 0 0 (by decide)) u68 68) u88 88),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨bk45.2.2.2.1.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1042,(zp true [41,62] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1849,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨Z2654,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2654,Z2654⟩,⟨Z3305,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1305 u81 81) u93 93),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2054,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z2054,Z2054⟩,⟨Z2827,(zp false [17,20,24] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z455,(m.conC 8 (by decide)),Z455,Z455⟩,⟨(R Z1439 u12 12),(R (zp true [19,47,61] [] 0 0 (by decide)) u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2976,(zp false [18,29,39] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z923,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z923,Z923⟩,⟨(R u16 Z1633 16),(zp true [25,31,35] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u68 68),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3184 u64 64),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u22 Z1100 22),(zp true [14,19,25] [] 0 0 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1889 u68 68),(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨Z2674,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2674,Z2674⟩,⟨Z3353,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.1,(zb 38 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1321,(zp true [14,55,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R u72 Z2091 72),(zp true [41,61,62] [] 0 0 (by decide)),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2846,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(zb 62 3 (by decide)),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u14 Z1529 14),(R (zp true [22,28,37] [] 0 0 (by decide)) u93 93),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2996,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z2996,Z2996⟩⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1744,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1744,Z1744⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3206,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u22 Z1119 22),(zp true [14,22,55] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1964,(zp true [31,37,41] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3456,(zp false [29,33,53] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 23 2 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1190,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1190,Z1190⟩,⟨Z1992,(zp true [31,55,59] [] 0 0 (by decide)),Z1992,Z1992⟩,⟨Z2777,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z328 72),(zb 47 0 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1353,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1353,Z1353⟩,⟨Z2204,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2204,Z2204⟩,⟨(R Z2888 u88 88),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [19,47] [16] 0 0 (by decide)) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u27 Z1577 27),(zp true [22,35,62] [] 0 0 (by decide)),(R u27 Z1577 27),(R u27 Z1577 27)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u68 68),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R Z3078 u64 64),(zp false [20,29,39] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1004,(zp true [37,61] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3260,(R (R (zp false [24,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 28 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1214 22),(zp true [14,35,41] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2028,(zp true [35,59,61] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2806,(zp false [9,51,54] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),(zb 55 0 (by decide)),(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u27 Z1382 27),(zp true [19,31,62] [] 0 0 (by decide)),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨bk107.2.1.1.1.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2957,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R Z775 u80 80),(zp true [25,31] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,(zp true [22,59,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,24,39] [] 0 0 (by decide)) u68 68),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z1056,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z1056,Z1056⟩,⟨Z1857,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1857,Z1857⟩,⟨Z2662,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2662,Z2662⟩,⟨(R Z3314 u112 112),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(zb 35 2 (by decide)),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1309,(zp true [14,38,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2061,(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),Z2061,Z2061⟩,⟨Z2831,(zp false [17,20,39] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z478 14),(m.conC 1 (by decide)),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1489,(zp true [19,59,61] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.2.2.2,(zp false [24,29] [40] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2983,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),Z2983,Z2983⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R (zp true [28,61] [32] 0 1 (by decide)) u93 93),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R Z1647 u64 64),(R (zp true [25,31,47] [] 0 0 (by decide)) u112 112),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [3,33,63] [] 0 0 (by decide)) u64 64) u68 68),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3193,(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),Z3193,Z3193⟩⟩,⟨⟨(R u22 Z1104 22),(zp true [14,19,38] [] 0 0 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨bk45.1.2.1.1.1,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2678,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2678,Z2678⟩,⟨Z3382,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(zb 41 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1325,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1325,Z1325⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2853,(zp false [17,24,29] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [14,22] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u14 Z1535 14),(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u68 68) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z988 u81 81) u91 91),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1756,(zp true [25,41,55] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3210,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z1152,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1152,Z1152⟩,⟨Z1968,(zp true [31,37,61] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨Z2731,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2731,Z2731⟩,⟨Z3463,(zp false [29,39,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 25 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1194,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1194,Z1194⟩,⟨Z1996,(zp true [31,59,62] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2784 u86 86),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u72 Z332 72),(zb 47 4 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1357 u92 92),(R (R (zp true [19,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,29] [40] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z2892 u88 88),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zp true [19,62] [32] 0 1 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1581,(zp true [22,38,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (zp false [3,20,27] [] 0 0 (by decide)) u68 68) u92 92),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3099,(zp false [20,29,57] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z1008,(zp true [38,55] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2640,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2640,Z2640⟩,⟨Z3291,(zp false [24,29,54] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1254,(zp true [14,35,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2044,(zp true [37,41,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2815,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2815,Z2815⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 9 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u27 Z1415 27),(R (zp true [19,37,47] [] 0 0 (by decide)) u112 112),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2962,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z787 16),(zp true [25,41] [32] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1619 u91 91) u93 93),(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨(R Z2456 u64 64),(R (R (R (zp false [3,27,63] [] 0 0 (by decide)) u64 64) u68 68) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1875,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1875,Z1875⟩,⟨Z2666,(zp false [5,29,51] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3320,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(zb 37 2 (by decide)),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1313,(zp true [14,41,61] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2076,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z2076,Z2076⟩,⟨Z2836,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2836,Z2836⟩⟩,⟨⟨Z495,(zb 61 2 (by decide)),Z495,Z495⟩,⟨(R u22 Z1521 22),(zp true [22,25,31] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2987,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),Z2987,Z2987⟩⟩,⟨⟨Z936,(zp true [31,38] [16] 0 0 (by decide)),Z936,Z936⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp true [25,31,62] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,39,57] [] 0 0 (by decide)) u68 68),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3198,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u22 Z1108 22),(zp true [14,19,59] [] 0 0 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨bk109.1.1.2.2.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3403,(zp false [29,30,33] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u22 (R u14 Z267 14) 22),(zb 42 0 (by decide)),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1330,(zp true [19,22,59] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [55,59,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2865 u64 64),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),(zp true [14,31] [32] 0 0 (by decide)),(R (R u76 (R Z613 u68 68) 76) u80 80),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u22 (R u14 Z1539 14) 22),(zp true [22,31,35] [] 0 0 (by decide)),(R u22 (R u14 Z1539 14) 22),(R u22 (R u14 Z1539 14) 22)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u68 68),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [20,24,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z992,(zp true [35,38] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1771,(R (zp true [25,47,55] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨(R Z3235 u64 64),(R (R (zp false [23,39,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1158,(zp true [14,25,38] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1976,(zp true [31,38,55] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2748,(zp false [9,17,53] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3489,(zp false [29,51,53] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 26 2 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨(R Z1199 u88 88),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2008,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z2008,Z2008⟩,⟨Z2790,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z336 72),(zb 51 1 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1362 27),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(zp true [22,35] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u27 Z1585 27),(zp true [22,41,59] [] 0 0 (by decide)),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,20,53] [] 0 0 (by decide)) u68 68),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3103 u92 92),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1833,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z1833,Z1833⟩,⟨Z2648,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),Z2648,Z2648⟩,⟨Z3297,(zp false [24,30,57] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1290,(zp true [14,37,59] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨Z2049,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z2049,Z2049⟩,⟨Z2820,(zp false [17,18,29] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u27 Z1422 27),(zp true [19,41,59] [] 0 0 (by decide)),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2970,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1624 u91 91) u93 93),(R (zp true [25,28,55] [] 0 0 (by decide)) u93 93),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u68 68),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R Z3180 u64 64),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u22 Z1096 22),(zp true [59,61] [32] 0 1 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1885 u68 68),(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨Z2670,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),Z2670,Z2670⟩,⟨Z3327,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(zb 38 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1317,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1317,Z1317⟩,⟨(R u72 Z2082 72),(zp true [41,55,61] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2840,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z505,(zb 62 0 (by decide)),Z505,Z505⟩,⟨(R u14 Z1525 14),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨bk45.1.2.2.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z2991,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z959,(zp true [31,41] [32] 0 0 (by decide)),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3202,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u22 Z1112 22),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1953,(zp true [31,35,59] [] 0 0 (by decide)),Z1953,Z1953⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3451,(zp false [29,30,57] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z300,(zb 42 4 (by decide)),Z300,Z300⟩,⟨Z1339,(zp true [19,25,31] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨Z2177,(R (zp false [3,39] [40] 1 0 (by decide)) u68 68),Z2177,Z2177⟩,⟨Z2869,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),(zp true [14,38] [32] 0 1 (by decide)),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u68 68) u88 88),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3047 u91 91),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z996,(zp true [35,59] [32] 0 1 (by decide)),Z996,Z996⟩,⟨Z1778,(zp true [25,55,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3241,(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),Z3241,Z3241⟩⟩,⟨⟨Z1167,(zp true [14,25,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1983,(zp true [31,41,55] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R u22 Z2754 22),(zp false [9,20,24] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3505,(zp false [29,53,57] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
