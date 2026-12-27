import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s18867 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 786460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288703013) (lf 81372987424776) (lf 3288703013) (lf 3288703013)) (lf 12765696389844098957338) (lf 3342709)) (node (node (lf 42334217805837) (lf 1080950779504492574) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 1044912086343876620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449960491) (lf 107212987596830)) (node (node (lf 12013707411) (lf 94564443062316) (lf 12013707411) (lf 12013707411)) (node (lf 12953567392) (lf 127554087092280) (lf 12953567392) (lf 12953567392)) (lf 66528306077753) (lf 1080971125838446656)) (node (node (lf 104464343359630) (lf 819754093865517108) (lf 104464343359630) (lf 104464343359630)) (node (lf 100949364644900102929465358) (lf 11811815472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3244337) (lf 10200776728))) (node (node (node (lf 2483101701) (lf 105559559241756) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 8781397851398063046664) (lf 35737416605713) (lf 35737416605713)) (lf 1925351) (lf 13086556195)) (node (node (lf 43432789811215) (lf 900818886352863272) (lf 43432789811215) (lf 43432789811215)) (node (lf 66524279136297) (lf 747685509006147604) (lf 66524279136297) (lf 66524279136297)) (lf 140203907735787) (lf 878301994438541356)) (node (node (lf 98966248267908) (lf 105565196386356) (lf 98966248267908) (lf 98966248267908)) (node (lf 125907571875973) (lf 8560036937906308562980) (lf 125907571875973) (lf 125907571875973)) (lf 14093884496544902398014) (lf 5829855753602429288464)) (node (node (lf 1368227) (lf 7600923349557583544374) (lf 1368227) (lf 1368227)) (lf 53331750395977) (lf 3440961) (lf 774702704428941336))) (node (node (node (lf 4764803079) (lf 774706002426953758) (lf 4764803079) (lf 4764803079)) (node (lf 131954281685136) (lf 6493893502061884063756) (lf 131954281685136) (lf 131954281685136)) (lf 1876133) (lf 107212048171024)) (node (node (lf 1187857) (lf 136347495694376) (lf 1187857) (lf 1187857)) (node (lf 1458346) (lf 104463537258516) (lf 1458346) (lf 1458346)) (lf 1657386792662138928) (lf 12885450816)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (node (lf 57729796874309) (lf 8781695104366632828964) (lf 57729796874309) (lf 57729796874309)) (lf 3211529) (lf 8855211853688846254096)) (node (node (lf 126456052375714) (lf 105558754033728) (lf 126456052375714) (lf 126456052375714)) (lf 729159) (lf 3375445) (lf 9150404799263056248856))) (node (node (node (lf 84122371432581) (lf 6715425577628246376478) (lf 84122371432581) (lf 84122371432581)) (node (lf 7852171315) (lf 10738565132) (lf 7852171315) (lf 7852171315)) (lf 66527500738633) (lf 1597468)) (node (node (lf 88520417992845) (lf 8855247897879028072492) (lf 88520417992845) (lf 88520417992845)) (node (lf 140200686117047) (lf 792727003643379754) (lf 140200686117047) (lf 140200686117047)) (lf 8523817079) (lf 16644595832)) (node (node (lf 972865490711134344) (lf 16107044940) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5302231115) (lf 8560081977201117233194) (lf 5302231115) (lf 5302231115)) (lf 3424537) (lf 7379562399781945344016)) (node (node (lf 31338833158153) (lf 1144024264971288648) (lf 31338833158153) (lf 31338833158153)) (lf 5973385289) (lf 3162467) (lf 86867861291036)))) (node (node (node (node (lf 1335429) (lf 1080962874132037660) (lf 1335429) (lf 1335429)) (node (lf 11879686315) (lf 792721504474628104) (lf 11879686315) (lf 11879686315)) (lf 778271) (lf 3424633)) (node (node (lf 95117487743115) (lf 1116987273641295912) (lf 95117487743115) (lf 95117487743115)) (node (lf 855784546461073558) (lf 9396191244) (lf 855784546461073558) (lf 855784546461073558)) (lf 1974507) (lf 327715)) (node (node (lf 46731190509587) (lf 927836087681400876) (lf 46731190509587) (lf 46731190509587)) (node (lf 1597507) (lf 1044939577892864062) (lf 1597507) (lf 1597507)) (lf 13872496543862660726840) (lf 109964249694280)) (node (node (lf 106113677910161) (lf 864790089602433076) (lf 106113677910161) (lf 106113677910161)) (node (lf 15973605518) (lf 11945836594) (lf 15973605518) (lf 15973605518)) (lf 3326259) (lf 6641539518842936737816))) (node (node (node (lf 9463472261) (lf 136347495530524) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 792708304966385672) (lf 62126769446953) (lf 62126769446953)) (lf 1925315) (lf 734173610343907344)) (node (node (lf 9961593097067773902854) (lf 864791188308672552) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 66524816023605) (lf 1071944682177413140) (lf 66524816023605) (lf 66524816023605)) (lf 140203773485263) (lf 107213927120940)) (node (node (lf 3691192343) (lf 12080283700) (lf 3691192343) (lf 3691192343)) (node (lf 125357547602052) (lf 8560054952304818077732) (lf 125357547602052) (lf 125357547602052)) (lf 17114775742) (lf 819734300642738192)) (node (node (lf 29140078370853) (lf 9371810780636921724982) (lf 29140078370853) (lf 29140078370853)) (lf 53331750395921) (lf 3227973) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 9150359766565317345310) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 6051198665889813790732) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7449927719) (lf 774708756306296856)) (node (node (lf 26939175854089) (lf 100067101294636) (lf 26939175854089) (lf 26939175854089)) (node (lf 3557138461) (lf 765702107344224292) (lf 3557138461) (lf 3557138461)) (lf 16175194289) (lf 1597516)) (node (node (lf 10330573028832560988180) (lf 113262583201856) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 99135754527527676485877828) (lf 792724797640802342) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3244301) (lf 100065222246416)) (node (node (lf 31338833174565) (lf 927847082797678656) (lf 31338833174565) (lf 31338833174565)) (lf 974919) (lf 3539285) (lf 83569326850072))) (node (node (node (lf 900799099506311300) (lf 819741999237611550) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557072917) (lf 90169349013516) (lf 3557072917) (lf 3557072917)) (lf 66527500509225) (lf 107215269134364)) (node (node (lf 97317584773263) (lf 819749695282135084) (lf 97317584773263) (lf 97317584773263)) (node (lf 17114325151) (lf 1044928582776586282) (lf 17114325151) (lf 17114325151)) (lf 16712130803) (lf 878307492533633076)) (node (node (lf 1946378251) (lf 13825212494) (lf 1946378251) (lf 1946378251)) (node (lf 44535388872717) (lf 107763548586026) (lf 44535388872717) (lf 44535388872717)) (lf 3440925) (lf 8855301925681393827856)) (node (node (lf 57728186064937) (lf 131948912312396) (lf 57728186064937) (lf 57728186064937)) (lf 8120967257) (lf 3309923) (lf 105557411561500)))) (node (node (node (node (lf 1597575) (lf 927841584031383580) (lf 1597575) (lf 1597575)) (node (lf 11879686309) (lf 6272631650169745866760) (lf 11879686309) (lf 11879686309)) (lf 193520556818512) (lf 3187075)) (node (node (lf 774698310208405636) (lf 13422362664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220062870) (lf 10738581518) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876141) (lf 13086851112)) (node (node (lf 46731190509573) (lf 1144008871808499756) (lf 46731190509573) (lf 46731190509573)) (node (lf 1630403) (lf 127554087092304) (lf 1630403) (lf 1630403)) (lf 16712122584) (lf 13086916684)) (node (node (lf 105563922088080) (lf 9150449850652492824628) (lf 105563922088080) (lf 105563922088080)) (node (lf 53331750412365) (lf 655416) (lf 53331750412365) (lf 53331750412365)) (lf 3195197) (lf 9150296712871999160344))) (node (node (node (lf 11074117765) (lf 86867056066590) (lf 11074117765) (lf 11074117765)) (node (lf 11216124835161333661712) (lf 1044909887320424456) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 7852597349) (lf 9663963152)) (node (node (lf 113809185431687) (lf 1144014369366392872) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737953443865) (lf 738671710534139924) (lf 35737953443865) (lf 35737953443865)) (lf 1080995317913796814) (lf 12080930868)) (node (node (lf 10671562903) (lf 139650057355316) (lf 10671562903) (lf 10671562903)) (node (lf 4899528711) (lf 8560081973902582349860) (lf 4899528711) (lf 4899528711)) (lf 3162371) (lf 1116971880478375952)) (node (node (lf 810742502000967812) (lf 1144014369366736950) (lf 810742502000967812) (lf 810742502000967812)) (lf 62127843385361) (lf 3342663) (lf 131951596797976))) (node (node (node (lf 22541666230281) (lf 105563719991326) (lf 22541666230281) (lf 22541666230281)) (node (lf 16308936883) (lf 747685508469276684) (lf 16308936883) (lf 16308936883)) (lf 15638257863) (lf 878307490654584856)) (node (node (lf 44531361882121) (lf 113261241024556) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356211743) (lf 1044925284241702948) (lf 35738356211743) (lf 35738356211743)) (lf 7852679219) (lf 1335392)) (node (node (lf 88520954929289) (lf 136352327729216) (lf 88520954929289) (lf 88520954929289)) (node (lf 99135754527527676485861384) (lf 1044926379994841126) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3375377) (lf 9664364560)) (node (node (lf 26940786663433) (lf 9372062987713613070400) (lf 26940786663433) (lf 26940786663433)) (lf 1777863) (lf 3318163) (lf 1080947480969609240))) (node (node (node (lf 5033271307) (lf 864777996316704798) (lf 5033271307) (lf 5033271307)) (node (lf 99517749035156) (lf 792710505600253964) (lf 99517749035156) (lf 99517749035156)) (lf 136904835915977) (lf 10939531292)) (node (node (lf 97317584773257) (lf 8855256905078282829868) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362592313) (lf 96767761317936) (lf 4362592313) (lf 4362592313)) (lf 17114783987) (lf 900827140072210486)) (node (node (lf 1302559) (lf 17046683732) (lf 1302559) (lf 1302559)) (node (lf 1495237412451287052) (lf 8560090987698906873904) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3490079) (lf 927820693310636048)) (node (node (lf 11611234443) (lf 1117024657037197396) (lf 11611234443) (lf 11611234443)) (lf 8120901657) (lf 3285391) (lf 94563100622876)))) (node (node (node (node (lf 1597587) (lf 1144014369366392860) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 90169080578056) (lf 1450033) (lf 1450033)) (lf 1892581) (lf 3383707)) (node (node (lf 1171471) (lf 16107044904) (lf 1171471) (lf 1171471)) (node (lf 35737953558569) (lf 882783597659455502) (lf 35737953558569) (lf 35737953558569)) (lf 69826572574823) (lf 131948912074792)) (node (node (lf 810731505810817156) (lf 9150666019036560490540) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 55531042086981) (lf 6272640672762163413028) (lf 55531042086981) (lf 55531042086981)) (lf 8523833459) (lf 13087014996)) (node (node (lf 319523) (lf 1116991671688134708) (lf 319523) (lf 319523)) (node (lf 62127843434569) (lf 15972810832) (lf 62127843434569) (lf 62127843434569)) (lf 3326269) (lf 83568521183256))) (node (node (node (lf 13221798021) (lf 94568603549726) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833297) (lf 9127460872) (lf 132503030833297) (lf 132503030833297)) (lf 1908965) (lf 878301992559493136)) (node (node (lf 711647915559436422) (lf 1080969471201902632) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819259563) (lf 96766955749396) (lf 12819259563) (lf 12819259563)) (lf 1974385) (lf 12214362166)) (node (node (lf 12282159251) (lf 113261912113206) (lf 12282159251) (lf 12282159251)) (node (lf 13490512007) (lf 90167738564644) (lf 13490512007) (lf 13490512007)) (lf 3293443) (lf 9664004112)) (node (node (lf 8412526040113556504708) (lf 900825484228100160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 64327135043605) (lf 3391821) (lf 7084360455804573614104))) (node (node (node (lf 79791760605864921497911300) (lf 10603986974) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 882793497290637324) (lf 1482805) (lf 1482805)) (lf 15503777959) (lf 1144021517937393688)) (node (node (lf 10035389090457605750796) (lf 136350985551916) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12953575607) (lf 792724804620124198) (lf 12953575607) (lf 12953575607)) (lf 66528306045013) (lf 16107462768)) (node (node (lf 720660063086346376) (lf 13422559304) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1044945627757707400) (lf 8781695105466144456742) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3522833) (lf 139647641436176)) (node (node (lf 57727112241161) (lf 927851480844189768) (lf 57727112241161) (lf 57727112241161)) (lf 1630359) (lf 3473761) (lf 9372062965723380514840))) (node (node (node (lf 15944059559941) (lf 1116979577060163614) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148048020) (lf 9395699724) (lf 12148048020) (lf 12148048020)) (lf 1080992019110461640) (lf 13087522846)) (node (node (lf 792721505079361672) (lf 900814489917128748) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1441187619047669808) (lf 97867272749106) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577781943) (lf 900827140743299136)) (node (node (lf 10551960982613777367054) (lf 136355548954736) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 61028197556239) (lf 11811618864) (lf 61028197556239) (lf 61028197556239)) (lf 3211559) (lf 927820694518611984)) (node (node (lf 3288703019) (lf 6493884492663606050824) (lf 3288703019) (lf 3288703019)) (lf 1007699) (lf 3506545) (lf 13422362652))))) (node (node (node (node (node (lf 1106053) (lf 16107044892) (lf 1106053) (lf 1106053)) (node (lf 3288702989) (lf 738678308946083848) (lf 3288702989) (lf 3288702989)) (lf 794719) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 9372026940224896368670) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841239) (lf 1071933684510752780) (lf 105015642841239) (lf 105015642841239)) (lf 1958123) (lf 1080971123556745246)) (node (node (lf 97866602414227) (lf 1080958476085723180) (lf 97866602414227) (lf 97866602414227)) (node (lf 106115624206496) (lf 130852622024760) (lf 106115624206496) (lf 106115624206496)) (lf 13872496543863466164312) (lf 1116998271643877440)) (node (node (lf 104464276177038) (lf 819754094670823476) (lf 104464276177038) (lf 104464276177038)) (node (lf 100949364644900102929432590) (lf 1044931878358679600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3162419) (lf 810731499300290584))) (node (node (node (lf 4630585349) (lf 109956263641116) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 91268592222216) (lf 62126769446957) (lf 62126769446957)) (lf 1990887) (lf 1597475)) (node (node (lf 43432789794827) (lf 98961684070440) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524279136281) (lf 765699907515662356) (lf 66524279136281) (lf 66524279136281)) (lf 140203907735783) (lf 94568939356204)) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (node (lf 125357748953282) (lf 8781397866791225835556) (lf 125357748953282) (lf 125357748953282)) (lf 14093884496544365527102) (lf 83572547584016)) (node (node (lf 1400995) (lf 864791189650931766) (lf 1400995) (lf 1400995)) (lf 62127843418185) (lf 3506497) (lf 774702705234247704))) (node (node (node (lf 2617368583) (lf 7600833264370896437278) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 639588118269378572) (lf 1466419) (lf 1466419)) (lf 15369543845) (lf 1080971122617221136)) (node (node (lf 9346855575561) (lf 1117024657037197352) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752142506) (lf 882786896194338836) (lf 12752142506) (lf 12752142506)) (lf 13577312605488242360368) (lf 13087801408)) (node (node (lf 31337759301641) (lf 139650191573046) (lf 31337759301641) (lf 31337759301641)) (node (lf 44535120437257) (lf 127554355527716) (lf 44535120437257) (lf 44535120437257)) (lf 3293449) (lf 9150359758868735950864)) (node (node (lf 126455045701766) (lf 105559559340096) (lf 126455045701766) (lf 126455045701766)) (lf 974937) (lf 3391829) (lf 9371765728147973521432))) (node (node (node (lf 110511187370117) (lf 9150395795362336374814) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825639461) (lf 6272631652368769122316) (lf 3825639461) (lf 3825639461)) (lf 66528037642313) (lf 107214463729692)) (node (node (lf 97316511015053) (lf 9150395803058917769260) (lf 97316511015053) (lf 97316511015053)) (node (lf 140200686117023) (lf 93469226237994) (lf 140200686117023) (lf 140200686117023)) (lf 8121147447) (lf 17046683683)) (node (node (lf 972865490711117960) (lf 16643981388) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7181279307) (lf 792727000690589738) (lf 7181279307) (lf 7181279307)) (lf 3490073) (lf 864770298393133072)) (node (node (lf 57728185999397) (lf 1080973869248675912) (lf 57728185999397) (lf 57728185999397)) (lf 8120901717) (lf 3195235) (lf 327708)))) (node (node (node (node (lf 1597573) (lf 1116991671687872540) (lf 1597573) (lf 1597573)) (node (lf 11611234469) (lf 87970057486344) (lf 11611234469) (lf 11611234469)) (lf 1585320401457315920) (lf 3449251)) (node (node (lf 95117487743109) (lf 12080021544) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974220161190) (lf 738678309348737038) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925293) (lf 548904)) (node (node (lf 29139004497941) (lf 94564443127852) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 12751994942) (lf 565315) (lf 565315)) (lf 13872496542763149099064) (lf 109964249792584)) (node (node (lf 106113677861009) (lf 7600923348458071916596) (lf 106113677861009) (lf 106113677861009)) (node (lf 130855776862350) (lf 11946033202) (lf 130855776862350) (lf 130855776862350)) (lf 3359031) (lf 6715326495137909162008))) (node (node (node (lf 10000343173) (lf 1144046255204073500) (lf 10000343173) (lf 10000343173)) (node (lf 62125695639569) (lf 792708306576998408) (lf 62125695639569) (lf 62125695639569)) (lf 1925283) (lf 878288798419763216)) (node (node (lf 87420906365067) (lf 900819985864507432) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638497305) (lf 87970863284244) (lf 31339638497305) (lf 31339638497305)) (lf 140203773452495) (lf 94568939520044)) (node (node (lf 3691241495) (lf 12080382004) (lf 3691241495) (lf 3691241495)) (node (lf 1630279) (lf 93469494558756) (lf 1630279) (lf 1630279)) (lf 17114710206) (lf 900799095143366672)) (node (node (lf 88255274414894044026257412) (lf 900819986669961270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 62127843418129) (lf 3342661) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 9371720695450234617886) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 6493920523659648335884) (lf 12282405043) (lf 12282405043)) (lf 6912794663) (lf 10200834072)) (node (node (lf 44531361898505) (lf 105564659515436) (lf 44531361898505) (lf 44531361898505)) (node (lf 173727132581932) (lf 792723705108496420) (lf 173727132581932) (lf 173727132581932)) (lf 16175145137) (lf 13826023502)) (node (node (lf 10330573028832560988168) (lf 12885590080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135164195684672269221896) (lf 792724799251415078) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 3293453) (lf 105562780467216)) (node (node (lf 22542605918217) (lf 105559559405632) (lf 22542605918217) (lf 22542605918217)) (lf 581655) (lf 3359063) (lf 1080947480969510936))) (node (node (node (lf 900803497552822404) (lf 9150404802561591132190) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852171301) (lf 6494019602851450667020) (lf 7852171301) (lf 7852171301)) (lf 108807751488355205487820840) (lf 13086851100)) (node (node (lf 88520417976457) (lf 7600878308063751618604) (lf 88520417976457) (lf 88520417976457)) (node (lf 140200551833759) (lf 93469226729514) (lf 140200551833759) (lf 140200551833759)) (lf 17114800375) (lf 1144013269854748707)) (node (node (lf 2080595987) (lf 786516) (lf 2080595987) (lf 2080595987)) (node (lf 1495239061920104516) (lf 11409162282) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3359007) (lf 9150449830861283524624)) (node (node (lf 57727649128457) (lf 113256140800078) (lf 57727649128457) (lf 57727649128457)) (lf 6510288921) (lf 3342691) (lf 136347495235612)))) (node (node (node (node (lf 1204363) (lf 100061195714588) (lf 1204363) (lf 1204363)) (node (lf 11879686285) (lf 6493992579054663139336) (lf 11879686285) (lf 11879686285)) (lf 942183) (lf 3219847)) (node (node (lf 94567664820362) (lf 622632) (lf 94567664820362) (lf 94567664820362)) (node (lf 35737953558581) (lf 6272631653468280750094) (lf 35737953558581) (lf 35737953558581)) (lf 131957100675244) (lf 13086916648)) (node (node (lf 46732801187861) (lf 1080958476085887020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 1310800) (lf 1613893) (lf 1613893)) (lf 136905708339416) (lf 13087014988)) (node (node (lf 864779649745617040) (lf 900818887158333492) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 62127843434573) (lf 15570108472) (lf 62127843434573) (lf 62127843434573)) (lf 3244349) (lf 9371657641756916432920))) (node (node (node (lf 13221601413) (lf 86867861372958) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333628944) (lf 9127264264) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 7047258181) (lf 9664225296)) (node (node (lf 113810124972175) (lf 900825483422728232) (lf 113810124972175) (lf 113810124972175)) (node (lf 66524816023593) (lf 90169885884436) (lf 66524816023593) (lf 66524816023593)) (lf 1144046262788374734) (lf 12080144436)) (node (node (lf 10268893319) (lf 105565330604086) (lf 10268893319) (lf 10268893319)) (node (lf 5302181895) (lf 96768029491236) (lf 5302181895) (lf 5302181895)) (lf 3195139) (lf 1143993478645252112)) (node (node (lf 1026919682631049378) (lf 9372062982216054931510) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 62128917192721) (lf 3408201) (lf 136349643374616))) (node (node (node (lf 40133852274697) (lf 109961766567966) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 765699906978791436) (lf 12282388627) (lf 12282388627)) (lf 15638257831) (lf 107212584878104)) (node (node (lf 44533509398541) (lf 11543412780) (lf 44533509398541) (lf 44533509398541)) (node (lf 69823350956087) (lf 1071946882005975076) (lf 69823350956087) (lf 69823350956087)) (lf 16577880243) (lf 786499)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (node (lf 128106595147913) (lf 11140530214) (lf 128106595147913) (lf 128106595147913)) (lf 3440913) (lf 9664462864)) (node (node (lf 57727649128487) (lf 927851479636213832) (lf 57727649128487) (lf 57727649128487)) (lf 2023641) (lf 3375457) (lf 1116976278525444120))) (node (node (node (lf 11476770955) (lf 900806793335734302) (lf 11476770955) (lf 11476770955)) (node (lf 12148162724) (lf 792710508016173068) (lf 12148162724) (lf 12148162724)) (lf 136905372803301) (lf 131954482479132)) (node (node (lf 720655664502898824) (lf 9150404810258172526636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362592305) (lf 1044931881311469616) (lf 4362592305) (lf 4362592305)) (lf 16577880247) (lf 107214598144054)) (node (node (lf 10551960965571011592206) (lf 16107044960) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1495239061920055308) (lf 855780690384846896) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3522847) (lf 79171280273424)) (node (node (lf 15772000427) (lf 1144046255204073556) (lf 15772000427) (lf 15772000427)) (lf 16711885001) (lf 3375473) (lf 12080021532)))) (node (node (node (node (lf 7158066364012550996100) (lf 900825483422728220) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416605737) (lf 6494001586253917896712) (lf 35737416605737) (lf 35737416605737)) (lf 1925349) (lf 3473791)) (node (node (lf 17043571204107) (lf 16643981352) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737953558553) (lf 1044913185855504398) (lf 35737953558553) (lf 35737953558553)) (lf 69826572574799) (lf 139651063988264)) (node (node (lf 83572884127876) (lf 9372026947921477763116) (lf 83572884127876) (lf 83572884127876)) (node (lf 46734412128261) (lf 6494001601647080685604) (lf 46734412128261) (lf 46734412128261)) (lf 8523833451) (lf 139651063988308)) (node (node (lf 352291) (lf 1144013269855010868) (lf 352291) (lf 352291)) (node (lf 62128917192783) (lf 950352) (lf 62128917192783) (lf 62128917192783)) (lf 3350935) (lf 94568200896536))) (node (node (node (lf 7231862348606289805445) (lf 6641602572536254922782) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132504104607889) (lf 8781695088973470040072) (lf 132504104607889) (lf 132504104607889)) (lf 15638241477) (lf 878307490117713936)) (node (node (lf 7600770206283894702214) (lf 131948912214056) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12752142506) (lf 1071938082557067284) (lf 12752142506) (lf 12752142506)) (lf 62129856913457) (lf 13087719478)) (node (node (lf 10671546503) (lf 12214501430) (lf 10671546503) (lf 10671546503)) (node (lf 15503843527) (lf 11006312484) (lf 15503843527) (lf 15503843527)) (lf 3350935) (lf 94567664025616)) (node (node (lf 10847144904496058220550) (lf 900825485033406528) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12544308436063486623812) (lf 3457357) (lf 9150395792063801491480))) (node (node (node (lf 79791760605869319544422404) (lf 131951999451166) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825639475) (lf 87970326118412) (lf 3825639475) (lf 3825639475)) (lf 1908841) (lf 89620801110044)) (node (node (lf 10035389090457605750792) (lf 139649520484396) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953575583) (lf 91270202982438) (lf 12953575583) (lf 12953575583)) (lf 66528305913909) (lf 16107044931)) (node (node (lf 7969714099905612644488) (lf 13825065036) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8560262138234951729288) (lf 792726996664057898) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3391763) (lf 6715425569931664982032)) (node (node (lf 31339370061861) (lf 8855365006862502707272) (lf 31339370061861) (lf 31339370061861)) (lf 2023575) (lf 3490145) (lf 10603446300))) (node (node (node (lf 24740957921293) (lf 9371873817837565493278) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855654) (lf 104463000387596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1117020816129425608) (lf 878307491057238046)) (node (node (lf 3422724115) (lf 8855337969871575646252) (lf 3422724115) (lf 3422724115)) (node (lf 106115691323553) (lf 97867273240626) (lf 106115691323553) (lf 106115691323553)) (lf 9372063017957968363702) (lf 107215269232704)) (node (node (lf 105014166282383) (lf 139654083887216) (lf 105014166282383) (lf 105014166282383)) (node (lf 61028197523471) (lf 882802289357127728) (lf 61028197523471) (lf 61028197523471)) (lf 3227943) (lf 8855364976076177129488)) (node (node (lf 26941055131661) (lf 76974940848136) (lf 26941055131661) (lf 26941055131661)) (lf 1007691) (lf 3178869) (lf 622620))))) (node (node (node (node (node (lf 1138821) (lf 16643981340) (lf 1138821) (lf 1138821)) (node (lf 3020201997) (lf 747685508200841224) (lf 3020201997) (lf 3020201997)) (lf 778319) (lf 3375481)) (node (node (lf 81000833945388945089052676) (lf 9372062969021915398174) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322675) (lf 9395896332) (lf 135802505322675) (lf 135802505322675)) (lf 1925291) (lf 1144003926154002462)) (node (node (lf 1220629) (lf 1116987273641558060) (lf 1220629) (lf 1220629)) (node (lf 106115624206496) (lf 10738368568) (lf 106115624206496) (lf 106115624206496)) (lf 13872496543863466164280) (lf 109964249628744)) (node (node (lf 88521357598865) (lf 9150404814656219037748) (lf 88521357598865) (lf 88521357598865)) (node (lf 15973605574) (lf 127555160834096) (lf 15973605574) (lf 15973605574)) (lf 3195187) (lf 6346391613663047041048))) (node (node (node (lf 4630618117) (lf 6443073564) (lf 4630618117) (lf 4630618117)) (node (lf 62125695672337) (lf 6494019600652427411464) (lf 62125695672337) (lf 62125695672337)) (lf 1892547) (lf 878285499884830736)) (node (node (lf 43432789794823) (lf 98962489376808) (lf 43432789794823) (lf 43432789794823)) (node (lf 35737953542185) (lf 792721505279934484) (lf 35737953542185) (lf 35737953542185)) (lf 132507192058063) (lf 107213927055404)) (node (node (lf 2080579607) (lf 12080218164) (lf 2080579607) (lf 2080579607)) (node (lf 109964384813188) (lf 91270471270436) (lf 109964384813188) (lf 109964384813188)) (lf 14093884494345342271550) (lf 684626314640162832)) (node (node (lf 1466531) (lf 864791190456238134) (lf 1466531) (lf 1466531)) (lf 44535388905489) (lf 3522881) (lf 9371720692151699734552))) (node (node (node (lf 11208302727) (lf 774706003769131038) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158069854242) (lf 78074720927756) (lf 11289920813158069854242) (lf 11289920813158069854242)) (lf 7449944167) (lf 1144021517400522768)) (node (node (lf 26939175854093) (lf 1144046255204073512) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362510365) (lf 107762072190996) (lf 4362510365) (lf 4362510365)) (lf 1657386792259289136) (lf 13423370312)) (node (node (lf 10330428896601853558792) (lf 109964048269376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 57729259970569) (lf 11006804004) (lf 57729259970569) (lf 57729259970569)) (lf 3326217) (lf 9371720687753653223440)) (node (node (lf 1035927981061849222) (lf 1080969471202000960) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 729111) (lf 3424597) (lf 9150449835259330035736))) (node (node (node (lf 110511187435657) (lf 9371756724247253647390) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825639445) (lf 6493992581253686394892) (lf 3825639445) (lf 3825639445)) (lf 66528037642281) (lf 100066497314844)) (node (node (lf 88520417992841) (lf 9371756731943835041836) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819292319) (lf 882798996190953514) (lf 12819292319) (lf 12819292319)) (lf 8523800691) (lf 17046683715)) (node (node (lf 2080612379) (lf 17046683724) (lf 2080612379) (lf 2080612379)) (node (lf 5167996939) (lf 96768432144426) (lf 5167996939) (lf 5167996939)) (lf 3522841) (lf 7600923328666862616592)) (node (node (lf 57727112224777) (lf 113256140750924) (lf 57727112224777) (lf 57727112224777)) (lf 5973385241) (lf 3228003) (lf 98959536488476)))) (node (node (node (node (lf 1138823) (lf 1144013269854748700) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 10738532360) (lf 11611234445) (lf 11611234445)) (lf 1585320401457315920) (lf 3473785)) (node (node (lf 774698310208405636) (lf 12214255656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220161174) (lf 792721504877281294) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1974501) (lf 1597480)) (node (node (lf 46731190542357) (lf 1080958476085788716) (lf 46731190542357) (lf 46731190542357)) (node (lf 581699) (lf 107762877595716) (lf 581699) (lf 581699)) (lf 136905708339416) (lf 1144024269602144328)) (node (node (lf 88521290481808) (lf 864790090139303988) (lf 88521290481808) (lf 88521290481808)) (node (lf 130855776862350) (lf 11946328114) (lf 130855776862350) (lf 130855776862350)) (lf 3424567) (lf 711652309645639704))) (node (node (node (lf 11074084997) (lf 10603528222) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446929) (lf 8560081958509419560968) (lf 62126769446929) (lf 62126769446929)) (lf 1990851) (lf 774708755769425936)) (node (node (lf 113809185431691) (lf 100062001020968) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524279119913) (lf 10738630676) (lf 66524279119913) (lf 66524279119913)) (lf 9372026984762366017742) (lf 107213927219244)) (node (node (lf 3691175943) (lf 131953475846196) (lf 3691175943) (lf 3691175943)) (node (lf 5302198343) (lf 792723698129174564) (lf 5302198343) (lf 5302198343)) (lf 140204243271870) (lf 79169937702928)) (node (node (lf 99517413499013) (lf 100062001201206) (lf 99517413499013) (lf 99517413499013)) (lf 62128917192777) (lf 3162439) (lf 10201235480))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 81373255860236) (lf 133602945179827) (lf 133602945179827)) (lf 16040927463) (lf 10201096216)) (node (node (lf 44533509398543) (lf 109962706092076) (lf 44533509398543) (lf 44533509398543)) (node (lf 173726327210012) (lf 90170691354660) (lf 173726327210012) (lf 173726327210012)) (lf 132507124957360) (lf 1597524)) (node (node (lf 10330573028832560971784) (lf 12885688384) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 99135754527523827993837576) (lf 8560081975002093977638) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 3162383) (lf 109960827043856)) (node (node (lf 57727112241189) (lf 1144019866924777536) (lf 57727112241189) (lf 57727112241189)) (lf 974871) (lf 3424599) (lf 1116976278525345816))) (node (node (node (lf 1006739467) (lf 864777994974527518) (lf 1006739467) (lf 1006739467)) (node (lf 7852171285) (lf 765688910251900940) (lf 7852171285) (lf 7852171285)) (lf 108807456308923179341512744) (lf 10939432988)) (node (node (lf 97316510998665) (lf 819749695819005996) (lf 97316510998665) (lf 97316510998665)) (node (lf 1144019871287656606) (lf 11409817642) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16712130791) (lf 1144021519816441908)) (node (node (lf 1946329101) (lf 16107044948) (lf 1946329101) (lf 1946329101)) (node (lf 12248998395249496195084) (lf 127554758180906) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3408159) (lf 900799095412162576)) (node (node (lf 57728185999369) (lf 1080977167783559246) (lf 57728185999369) (lf 57728185999369)) (lf 8120901705) (lf 3211625) (lf 11543085084)))) (node (node (node (node (lf 1597579) (lf 100062001020956) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 8560027915313891016712) (lf 11611185293) (lf 11611185293)) (lf 843811) (lf 3416479)) (node (node (lf 94567463469188) (lf 688168) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339772813337) (lf 792711605111881742) (lf 31339772813337) (lf 31339772813337)) (lf 1957999) (lf 13087014952)) (node (node (lf 99516071190675) (lf 1116987273641721900) (lf 99516071190675) (lf 99516071190675)) (node (lf 46734412161093) (lf 15570567272) (lf 46734412161093) (lf 46734412161093)) (lf 136905708339416) (lf 131954482479180)) (node (node (lf 105563922038928) (lf 8855337974269622157364) (lf 105563922038928) (lf 105563922038928)) (node (lf 44535523155985) (lf 13153992772) (lf 44535523155985) (lf 44535523155985)) (lf 3277117) (lf 10200875032))) (node (node (node (lf 11074183301) (lf 1116979577059868702) (lf 11074183301) (lf 11074183301)) (node (lf 106114751766673) (lf 107761266884616) (lf 106114751766673) (lf 106114751766673)) (lf 7047258149) (lf 13087408144)) (node (node (lf 113810124955787) (lf 105558753935400) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023577) (lf 6494019607249497178132) (lf 66524816023577) (lf 66524816023577)) (lf 1144046262788341966) (lf 13087703092)) (node (node (lf 12282175639) (lf 109963377180726) (lf 12282175639) (lf 12282175639)) (node (lf 98531217785703672605851654) (lf 97867541135396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3252619) (lf 86871082516496)) (node (node (lf 1026915284114751620) (lf 900825483691229248) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 696403) (lf 3424585) (lf 139648178307096))) (node (node (node (lf 40134926016521) (lf 10603823134) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308953267) (lf 792721504743063564) (lf 16308953267) (lf 16308953267)) (lf 16040911015) (lf 107212584943640)) (node (node (lf 44533509398537) (lf 11543511084) (lf 44533509398537) (lf 44533509398537)) (node (lf 69823350956063) (lf 90170691846180) (lf 69823350956063) (lf 69823350956063)) (lf 16510771378) (lf 1597536)) (node (node (lf 119307817394325) (lf 13422395464) (lf 119307817394325) (lf 119307817394325)) (node (lf 1044953874296258756) (lf 1044926379995037734) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 3457297) (lf 131951059927056)) (node (node (lf 31338833174537) (lf 109957605851208) (lf 31338833174537) (lf 31338833174537)) (lf 1777815) (lf 3408225) (lf 9150666008041444212760))) (node (node (node (lf 11476787339) (lf 9371846796239801221150) (lf 11476787339) (lf 11476787339)) (node (lf 12148162708) (lf 96766418878476) (lf 12148162708) (lf 12148162708)) (lf 136905372803273) (lf 136350381572124)) (node (node (lf 792713258540826760) (lf 9371765739143089799212) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 35738356228145) (lf 96767761612848) (lf 35738356228145) (lf 35738356228145)) (lf 17114783975) (lf 107214598209590)) (node (node (lf 10551960982613777399830) (lf 16643981408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1695823) (lf 96762392412208) (lf 1695823) (lf 1695823)) (lf 3227941) (lf 1080943082922934288)) (node (node (lf 1053936882281627786) (lf 1144050653250650196) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 14564270233) (lf 3457393) (lf 12214255644)))) (node (node (node (node (lf 872488965) (lf 105558217064476) (lf 872488965) (lf 872488965)) (node (lf 26941055115281) (lf 747672308692598792) (lf 26941055115281) (lf 26941055115281)) (lf 1990885) (lf 3506559)) (node (node (lf 43431850270731) (lf 17046683688) (lf 43431850270731) (lf 43431850270731)) (node (lf 66524816023607) (lf 9530114062) (lf 66524816023607) (lf 66524816023607)) (lf 69826438324303) (lf 13087637548)) (node (node (lf 98966248267922) (lf 9372062976718496792620) (lf 98966248267922) (lf 98966248267922)) (node (lf 97926681079912863791333380) (lf 747687701855387684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 2089087) (lf 1144046259834699888)) (node (node (lf 417827) (lf 7379562420672666271798) (lf 417827) (lf 417827)) (lf 53331750412305) (lf 3375425) (lf 6641602569237720039448))) (node (node (node (lf 1006706695) (lf 6715389548831227346974) (lf 1006706695) (lf 1006706695)) (node (lf 105564995944592) (lf 127552476479496) (lf 105564995944592) (lf 105564995944592)) (lf 15638241445) (lf 900827137522073616)) (node (node (lf 927820697673220230) (lf 139646433132584) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1556658) (lf 81371645542420) (lf 1556658) (lf 1556658)) (lf 62129856716849) (lf 12885426211)) (node (node (lf 12282224791) (lf 12214599734) (lf 12282224791) (lf 12282224791)) (node (lf 1646665) (lf 1044925280483409956) (lf 1646665) (lf 1646665)) (lf 3547567) (lf 6715389541134645952528)) (node (node (lf 127005875298439) (lf 8855337980866691924032) (lf 127005875298439) (lf 127005875298439)) (lf 12544182333624451366932) (lf 3359055) (lf 7084369463003828371480))) (node (node (node (lf 84122371432583) (lf 136350046027806) (lf 84122371432583) (lf 84122371432583)) (node (lf 3557187621) (lf 1044923083876270092) (lf 3557187621) (lf 3557187621)) (lf 66528037642343) (lf 107212987154460)) (node (node (lf 10035389090457605734408) (lf 810742496564248620) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 17114341567) (lf 1044926383753330726) (lf 17114341567) (lf 17114341567)) (lf 13724918087124272316468) (lf 16107724912)) (node (node (lf 972865490711134356) (lf 688204) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1044953874296258696) (lf 7231916403891613597738) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3375385) (lf 7084360451406527102992)) (node (node (lf 26940786647049) (lf 109957605916744) (lf 26940786647049) (lf 26940786647049)) (lf 135254427353238) (lf 3514795) (lf 86866519113756))) (node (node (node (lf 42333143965709) (lf 1080950779504394270) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 882782498147827724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1117024664621465800) (lf 900827138461597726)) (node (node (lf 3422740499) (lf 9150485875051465343020) (lf 3422740499) (lf 3422740499)) (node (lf 106115624206496) (lf 11946688562) (lf 106115624206496) (lf 106115624206496)) (lf 2039929) (lf 107215269298240)) (node (node (lf 87971601760398) (lf 139654620758136) (lf 87971601760398) (lf 87971601760398)) (node (lf 100949364644900102929465414) (lf 107763951239216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3162411) (lf 1080943082923098128)) (node (node (lf 3020251173) (lf 720654014831771656) (lf 3020251173) (lf 3020251173)) (lf 614427) (lf 3195253) (lf 13825064988))))) (node (node (node (node (node (lf 1204357) (lf 17046683676) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 765699906710355976) (lf 97318390292645) (lf 97318390292645)) (lf 1040479) (lf 3408249)) (node (node (lf 81000834017446539126980612) (lf 11543085096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322663) (lf 127552744914956) (lf 135802505322663) (lf 135802505322663)) (lf 16040943787) (lf 1144021518340046878)) (node (node (lf 15944596496403) (lf 1144008871808434220) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953452704) (lf 1310776) (lf 12953452704) (lf 12953452704)) (lf 13872496543863466033208) (lf 927851487487967304)) (node (node (lf 106113677910169) (lf 7379562419573154644020) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893157006) (lf 11812110384) (lf 13893157006) (lf 13893157006)) (lf 3277107) (lf 86871619387416))) (node (node (node (lf 4630683653) (lf 131948912148508) (lf 4630683653) (lf 4630683653)) (node (lf 35737416572945) (lf 93467615510536) (lf 35737416572945) (lf 35737416572945)) (lf 1990891) (lf 107212047613968)) (node (node (lf 81605370651179753903570950) (lf 1080962874132037672) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 35737953542169) (lf 87970862792724) (lf 35737953542169) (lf 35737953542169)) (lf 140203907735759) (lf 94568939421740)) (node (node (lf 1677910023) (lf 113261777895476) (lf 1677910023) (lf 1677910023)) (node (lf 1026930679425286276) (lf 6494019616045590200356) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114775790) (lf 9663905808)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (lf 62128917192781) (lf 3547567) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 8855211861385427648542) (lf 11208351879) (lf 11208351879)) (node (lf 11289920812058490978322) (lf 720657313635139596) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 7047274535) (lf 107212584484888)) (node (node (lf 44531361898509) (lf 98967589650476) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362444829) (lf 9932767252) (lf 4362444829) (lf 4362444829)) (lf 16175194345) (lf 622627)) (node (node (lf 10330573011789929414664) (lf 12885524544) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729796874249) (lf 6494019617145101828134) (lf 57729796874249) (lf 57729796874249)) (lf 3178765) (lf 98965710602256)) (node (node (lf 26940786663461) (lf 1144019866924712000) (lf 26940786663461) (lf 26940786663461)) (lf 778263) (lf 3473749) (lf 927825091357147160))) (node (node (node (lf 684626317392527492) (lf 819741998700740638) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7852204085) (lf 738667310071709708) (lf 7852204085) (lf 7852204085)) (lf 62129453998121) (lf 107214597963804)) (node (node (lf 97316511015049) (lf 7379517379178834346028) (lf 97316511015049) (lf 97316511015049)) (node (lf 17114325175) (lf 93469226434602) (lf 17114325175) (lf 17114325175)) (lf 8523800631) (lf 17047249022)) (node (node (lf 1946378259) (lf 13825114190) (lf 1946378259) (lf 1946378259)) (node (lf 42336231399437) (lf 11408965674) (lf 42336231399437) (lf 42336231399437)) (lf 3391773) (lf 864770299735310352)) (node (node (lf 31339370061833) (lf 1080977167783411788) (lf 31339370061833) (lf 31339370061833)) (lf 6510288969) (lf 3260771) (lf 100059182333980)))) (node (node (node (node (lf 1204359) (lf 100060658843676) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 6125057697579801018376) (lf 97318390243469) (lf 97318390243469)) (lf 193520556818520) (lf 3506553)) (node (node (lf 79174300680324) (lf 12885426216) (lf 79174300680324) (lf 79174300680324)) (node (lf 1107986125593821334) (lf 87970460336142) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1974445) (lf 109964249595944)) (node (node (lf 46732801155093) (lf 1116987273641623596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1614019) (lf 13154648132) (lf 1614019) (lf 1614019)) (lf 16712122600) (lf 113262784528460)) (node (node (lf 105563922088088) (lf 8855301945472603127860) (lf 105563922088088) (lf 105563922088088)) (node (lf 44535523156041) (lf 13153894456) (lf 44535523156041) (lf 44535523156041)) (lf 3506487) (lf 8855148807692109463576))) (node (node (node (lf 13221568645) (lf 819741997224230942) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914660876304) (lf 96766150443016) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8929278100447367282850) (lf 878296495001272336)) (node (node (lf 87420906365063) (lf 1080963973643681832) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119897) (lf 738671706507608084) (lf 66524279119897) (lf 66524279119897)) (lf 1144046262788374758) (lf 12080021539)) (node (node (lf 10268893331) (lf 136351522422836) (lf 10268893331) (lf 10268893331)) (node (lf 6912811079) (lf 792723699739787300) (lf 6912811079) (lf 6912811079)) (lf 140204243271870) (lf 79171279880208)) (node (node (lf 125906229502117) (lf 1144014369366638646) (lf 125906229502117) (lf 125906229502117)) (lf 53331750363153) (lf 3211591) (lf 10201333784))) (node (node (node (lf 40133852209157) (lf 100066161770526) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148170899) (lf 738678309214519308) (lf 12148170899) (lf 12148170899)) (lf 16577798375) (lf 13087473688)) (node (node (lf 26939175837705) (lf 11543347244) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564735) (lf 90170691551268) (lf 1564735) (lf 1564735)) (lf 8255348851) (lf 786467)) (node (node (lf 88520954929301) (lf 131954281152576) (lf 88520954929301) (lf 88520954929301)) (node (lf 99135754527527676485877768) (lf 96768163708966) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 3211535) (lf 9664299024)) (node (node (lf 31339370061863) (lf 9150666030031676768320) (lf 31339370061863) (lf 31339370061863)) (lf 103367511432038938879508502) (lf 3391835) (lf 1143997876692221976))) (node (node (node (lf 2885787659) (lf 7600923336363444011038) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 93467883945996) (lf 99517816152213) (lf 99517816152213)) (lf 136905372803303) (lf 13086916636)) (node (node (lf 97317584773261) (lf 819749696624312364) (lf 97317584773261) (lf 97317584773261)) (node (lf 1581121) (lf 96767761121328) (lf 1581121) (lf 1581121)) (lf 16712130743) (lf 878307492667850806)) (node (node (lf 1279038238836817932) (lf 16643981396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1495239061920104460) (lf 11409457194) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3440927) (lf 900799096754339856)) (node (node (lf 10994736873683535806474) (lf 136347495694420) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 5973286937) (lf 3309929) (lf 810742494416699420)))) (node (node (node (node (lf 1335443) (lf 1116992771199516700) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 8781388844198808289288) (lf 792728653582860428) (lf 792728653582860428)) (lf 106994141370981130044981282) (lf 3359103)) (node (node (lf 94567664820356) (lf 786472) (lf 94567664820356) (lf 94567664820356)) (node (lf 66524279136309) (lf 96766553096206) (lf 66524279136309) (lf 66524279136309)) (lf 69826572574827) (lf 131948911853603)) (node (node (lf 99516071190661) (lf 1144008871808598060) (lf 99516071190661) (lf 99516071190661)) (node (lf 55530505183301) (lf 15973220462) (lf 55530505183301) (lf 55530505183301)) (lf 16712007896) (lf 139651063988300)) (node (node (lf 303139) (lf 1080962874132299828) (lf 303139) (lf 303139)) (node (lf 53331750412361) (lf 15570108496) (lf 53331750412361) (lf 53331750412361)) (lf 3309885) (lf 864774695634141208))) (node (node (node (lf 13221666949) (lf 1144001175226744862) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 1044909887320621064) (lf 132504104607917) (lf 132504104607917)) (lf 7852564549) (lf 878300893047848976)) (node (node (lf 113810124955783) (lf 105559559241768) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524279021593) (lf 93468420816916) (lf 66524279021593) (lf 66524279021593)) (lf 1144045712696983758) (lf 12214255651)) (node (node (lf 10671546515) (lf 12214435894) (lf 10671546515) (lf 10671546515)) (node (lf 13893181639) (lf 1044925280483213348) (lf 13893181639) (lf 13893181639)) (lf 3285391) (lf 6641539514444890226704)) (node (node (lf 1026919682161262724) (lf 7600959383852160712768) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 679955) (lf 3457353) (lf 6715425574329711493144))) (node (node (node (lf 40134926082057) (lf 10603888670) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929043885775664726162) (lf 87970325921804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16577781927) (lf 107212585041944)) (node (node (lf 10035389073414974177288) (lf 131952938975276) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 69823216672799) (lf 11007164452) (lf 69823216672799) (lf 69823216672799)) (lf 66528306159701) (lf 16107044899)) (node (node (lf 119307817394313) (lf 13422461000) (lf 119307817394313) (lf 119307817394313)) (node (lf 972888033719779464) (lf 11140726822) (lf 972888033719779464) (lf 972888033719779464)) (lf 3490065) (lf 136349106503696)) (node (node (lf 57728185999399) (lf 1080973869248512072) (lf 57728185999399) (lf 57728185999399)) (lf 2023623) (lf 3440993) (lf 9372026936926361485336))) (node (node (node (lf 1155085) (lf 86867861667870) (lf 1155085) (lf 1155085)) (node (lf 99517749035156) (lf 76971183112204) (lf 99517749035156) (lf 99517749035156)) (lf 1117024664621465828) (lf 139651063988252)) (node (node (lf 792721505079378056) (lf 900814488574951468) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4362543153) (lf 11812470832) (lf 4362543153) (lf 4362543153)) (lf 17114783927) (lf 1144021519950659638)) (node (node (lf 10551960982613777399822) (lf 17046683744) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 61028331806735) (lf 1044931877552980016) (lf 61028331806735) (lf 61028331806735)) (lf 3162407) (lf 1116971880478769168)) (node (node (lf 1417261) (lf 5239505895649074839560) (lf 1417261) (lf 1417261)) (lf 16711884953) (lf 3482023) (lf 12885426204)))) (node (node (node (node (lf 1409359877) (lf 105558753935388) (lf 1409359877) (lf 1409359877)) (node (lf 62125695672361) (lf 8560036922513145774088) (lf 62125695672361) (lf 62125695672361)) (lf 1876163) (lf 3539327)) (node (node (lf 17043571204103) (lf 864790088797028392) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339772715033) (lf 738678309751390228) (lf 31339772715033) (lf 31339772715033)) (lf 69826438291535) (lf 819749701120606252)) (node (node (lf 98966046916740) (lf 100067638165556) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681115943859833552900) (lf 747687703466000420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 14093884496544902529118) (lf 684626310076760080)) (node (node (lf 1351843) (lf 864791189114060854) (lf 1351843) (lf 1351843)) (lf 62127843434513) (lf 3408193) (lf 6715389545532692463640))) (node (node (node (lf 2617319431) (lf 7379472335485979164702) (lf 2617319431) (lf 2617319431)) (node (lf 131953275011216) (lf 9127755784) (lf 131953275011216) (lf 131953275011216)) (lf 1876165) (lf 107212048007184)) (node (node (lf 927828394254614662) (lf 131948912312360) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1556650) (lf 9932570644) (lf 1556650) (lf 1556650)) (lf 1657386792662138960) (lf 12886237248)) (node (node (lf 12282159239) (lf 131953610063926) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 11006509092) (lf 40136939708425) (lf 40136939708425)) (lf 3178761) (lf 774698307187736592)) (node (node (lf 100066766635142) (lf 9371846814931498893376) (lf 100066766635142) (lf 100066766635142)) (lf 12544308436063486623764) (lf 3457359) (lf 819738700702728216))) (node (node (node (lf 110511187370119) (lf 139648580960286) (lf 110511187370119) (lf 110511187370119)) (node (lf 3557187605) (lf 87970326413324) (lf 3557187605) (lf 3557187605)) (lf 66527500755017) (lf 1335324)) (node (node (lf 79724190736521) (lf 810742497369554988) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115691372703) (lf 11141382182) (lf 106115691372703) (lf 106115691372703)) (lf 2023543) (lf 16644333688)) (node (node (lf 972861642219094152) (lf 786508) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1044953874296242312) (lf 792726998274670634) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3408153) (lf 9371756716550672252944)) (node (node (lf 57727649128485) (lf 1080973869248577608) (lf 57727649128485) (lf 57727649128485)) (lf 6510288981) (lf 3539297) (lf 927828389891653660))) (node (node (node (lf 42334217707533) (lf 1144001175227105310) (lf 42334217707533) (lf 42334217707533)) (node (lf 93696104703966975552176150) (lf 107761535320076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1117024664621449416) (lf 107212987531294)) (node (node (lf 82814444134824463330082835) (lf 9371846803936382615596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953567408) (lf 104464342564920) (lf 12953567408) (lf 12953567408)) (lf 66528440393785) (lf 107215269396544)) (node (node (lf 104464343359638) (lf 7084369478396991160372) (lf 104464343359638) (lf 104464343359638)) (node (lf 100948774286038799349235726) (lf 1044931877553176624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3178801) (lf 1143993478645809168)) (node (node (lf 3020251149) (lf 6493893499862860808200) (lf 3020251149) (lf 3020251149)) (lf 1007643) (lf 3228021) (lf 688156))))))
set_option maxRecDepth 524288 in
private def p18867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c30c856b05660fa40b28c6b18aa31b425182cf04fe05d41e6850908d207ac4668065146531b62048bc10bb6177430785d50c2a170c2e986190c2e0acc1f48a2109c20b54292850904fe125422d8219099928864728a21122131ae5d388c898d3221c633c2b3160d31963a2807d120d318e39e807d11d1317e1258272974b102416b8ba498bb07b450c4c2f806a06d25b9c2cf094528861da8b72942f0cdc61145a788fa2c522acc5a70ab116f651d8a17039a28822c3c6190b7905360d18586828b05341e281448beb0e7420183610bea15442aa86190bee16f42ec837f078210325edc3b507c62dce08984db077d17d603e839501b1162e2fb85f48ac30f541ed851084f704a4615417b82f609ec41c448784962f6a13fc40318b909ee46a88cb05d20af40d2827b057e09fc29788d884ff090c24384031782175c30585610bb6177430785d30c32162c44382b307d223243cd84e304fe1422243c1a505d204c40c1807503ea121c295452f89d614a213dc4f704f614ba0bdc8db119605ec41c45eb87ee13bc125827504e630bc289458998be14420bdc17b0bd6162415e48cf8452235a2f5c17b11aa221c2f588cf17b20614443823d11920b4c39d822716e505ee0bd88d498c30f94621417b85ca221c0bd85eb85322322055c131030a05f40b0815d015617aa0bdc17b119f2324203879b025230ac08688d282f70b3c4438c6118c605ec46748d1975a239a467c40711921cec273822705f216742d188cf0c32177446886170bb614946198495175a2332631c23d110e1cec1138aee98c3061458348cf880e168c2ee85db08220e4446744b5969a07b425a4c5f891a122461245eb822a01722c4c24b058a231a07ec41701fa17ac2cd858898bb311c5e0427f825209fc0ec814a97572eac0ba427b85ce09ec62c4163880e058a62dc6070a0d316609e818298af31146154be180fa05ba145c3e90f76136c5f0428985120f6c145416382c605d262ac2e717a9314e0ba8bdd97ba0be2628c2e7180d313e0328bb68c0f1714303405d80c2017400d4c4d84760c1a625c6190b15172e30c85cb079d312627884f5085d311e60882f897fb0ffc5fe45a58b4e16922dfc5f70b7d31160828274988704340a44bc187d2103a13dcbc1057d03f613d828101fa091a620c2e902fd30fe1f684630a1130f6125827488170f9c1d6840a9877114c23c4c3989de144261bc3cb028d30d621e81b298670f9c1d7840c98630b6c0bf4c1b8b3a168c30c85dd0ad6176c60d8174985f10f408b81b48ae72fe409285df02ea169c2b94c2d84d62cd22c6c60b0b1930ae1f58bf9029230a62eb8c278c161582612c4ed09d210ba5f8c61917e1180e2d185dd0bb6103a2ffc6030bfd308e2538384982f305c2b5452f85d214ba610c5dd0bb5307e24184c70b0530765d5814898370f142074c1984960aea251c24b0579128625084a3085d30562038c14982f18642e94bf1880e2fc260ac40f0ba618645f8c56b0c2e2fc25f2c3f717c9304e055817c97eb0f941da8bf49823176c2ee85a2981f0fcc23a8514981b174c605c6190c2d3026277813d180f092c1464c05880e139c1698520980705fc15e8137027a095a600c11317ed2ffe2e987ba97fb101c27382d70a412fee172813d02fd2fe61f5840e8b670d442e186150b652fde1da83df077e2ed43dd4bf5877e05245f9c5c30c2a157a5f8c175079a14825f7c56b0c32174c2074bed89d62fae16e852897d3170c30a856c97cf11342934be5826a05725f1c2cf02e9159e30a856697c3141c5efc5db0bba183a5eec56b0c3216725edc13509ee0a325ecc13102fd116615a83f10295115e22c845707b92f5e24384ae97ab13dc29445638c1e17742b14bd3887211da2c1c4390925025e22985828127024c002809697a304343cd4bcf899610e42298476979b114c2bd45f1911a092c44545958be21652300c44d095d14ee03a81f486730ce400d45178a761802287c50f07a6145a2c1c047038914c629880008a6714cc00042338aee08ca18fc30b086e0ee418f45658c22160a29ec53d0ac90ca618783289797113423b457b808e070a29ac5350af515de2bb86110afd2f160cf8bcb036a106420d8bc49797000c00281c3084207d22c3c48503e914de29b85868afb18442be4bc9890a124a5e3c5790b0b184c2c24bc5838600340fa454b8ba2152a2d4c6030b512f0e0cf8039088606d22bac6030ae9179629a85e5082d2f0603a8bbf890e07d25dec6190ad52eee15082b70f7923f601f844703752226444846711f9129621784a50925285627085090b6f0be4304860b0b4111fe2fb85b688fb11fc20c847c87a3074c0e38a1486bf121c258435986be0f441ac4bb987ea057a5dbc3f502c12ed62ea85c58c2a170a2b4c3bd02de17143058568976705bc2068bb18ace18542ea4baf86c20db21e3c3cd078e14825d6c337071512d650d8a2903ae28b2259c4b5084212ca5d5c56b0c3215722b8c3f702c1058e29085710bba18720acc16307aa05625d4c22d075601f406c4ba7881205943e2499189161244217498587e20a8c28347c585a22e923ddc40307be103a149c293130a269c14a899085271f143e082930f752616153829b13092e96095817497470ea41b64ba188060ecc5cfc3eb081510ae215841b006a06e25cec10104ad) (ReplayFast.packedGroup 6 0xf6c0ae4c9b865a182a5e0c3df07420c545e04bf397e60efa1b2c46911d90d8e1b2836300013266275852684ab095426a4c9780fa29f264ac3f702bd110e221832899270f6c0b04c918b7e1762647c3cb06fd32361c8860a991711d41ae83d7181d322624d838307020f2c643c3fd02e5321616784950a59320e24184929903159c0b74c7f82520a8c63045b3862a16cc1de4c5b98b60efa63ec033064d31ee174852898f3051c1e5850f08b60d3a63bcbdb09b6316a63ac4f3049a1352639c3fb0a3d31c61ff852098df2ef46058bfd97fa2e922f6c4e10a3d158e2f6856311d5233e03a88ce98db138429048eb854623aa619c337070d17b609482a3029511ae23585ad8b5a17b22f4c13f0bd130ae092816502e530a65da83ba9837103c0b285d3177a05ca5f9c5c50baa103a301c4db0c052f061de85c5177717542064bb3859e1492561c315158523f61b0837e91cb0ff41bf4603881a2ed41df4137826e040a2d8c10d18c20c543014001800216c230acc270b720fc42f58c608c272ef4308c5d30819182e1b0837c8c13092c144460397e60ef22fec5330a8117de14f8c288bd304e400d44a5890612922f3c4031855178e20186028bc3100c60d4569876a15a22eec403176517461f088e48813100c61943d188062f0218ec2b3177509260e883d0848f076447e4177881205da0cec19d049109160ce824483df067412341bb833206ea0cdc19b03dd06ae185831c832f065c0d5437f880a0dfa1dfc3b5077d0eee1da83ba8823100c2084521880e14820b9c40902e505e620481788a47101c291451f880e147a1c1c40507050df6202837c870310141c045578bba155a2d6c6130b5914ce30985328b9f184c2fe45918c2616422ddc5f70b7515562fb8554879f182c1e745b98c161822200c615080103fe30a80fe8b3718542dc455b8b36156a2d5c59b0b55150e2e885428b9b18442e643358c220cd2298c6110a611536308854c882f179c20b45cd8bc2105a2d8c5e9082d16b62f184168803173c20043cf8b9a0f3a19ac5ad066916be2d783348ab716c419a40ff8ab603fa205c403081531ae0958175881205d2634c3eb081b100c2064525880e14924c2c4e313091f1620487c48c330fdc47d431f87ea1862013c027063d025e0d080968a77068c29d457b834215ea62cc45506bd06e60cf81b8836f067c0db4323861e0c8a0d9c19f036506d60cf81b48363067c0d841c5834207120e1c1a1038507060d081c0837f06840df4325861e0c92193c30f064d07d60d181f484af069412b4b9d834a2e722b8c1350ae12f561728c5885c30b845ea4bcd89e213525e2c1a11799081e1038bc491cb0e944724c57859e2f8a614c129173f0fac201814b18522e7a5f3c4f517cd314e2448c489887113c23d427b88060a7c13d4c358456130a617c13502bd2fe62018bf8982b04c4620440f8806103a5f7c5630a112f8e204812502e914e61cb853897bb067c61a456b88ca15aa2dac60b0b692eae263850e944330a40a2461982620614032815a8c2f186420386170a4124365ef850882c730541e283c302c523ee277851491db0a84475c4e30a1123962348055062a0d42468c2eb17a91e7606c81e701ad0ef61da83bc8d4f01f41d48a848c9304345fa45a18812314a2b5c40905f216742d086190c1615ac30481750bd70f3428445538b6a182c2a945db88ca11a447d4539865a0d3a0bdc17b110e232c2ed85390f460ac409286490ad618642ae85eb07ca242a324c16508122e9c0ba88ef05aa315448b45eb9886242a29cc5db0a720f7c1f587a08a73221c0bd88cb0bb60b14204853918aa17ac47287a504960ac40928c568bd70b1416a88e10c921e74125827304ea00d422081b48a7305ec29c88cb0bb617ac35388d10a5e0b3c47087a091a31e9447a82d111c11a9e0bd88cb0bb617ac0b28539110e1024353852f059e17e41f98a210812239c3cf8057056204945d5814a8d4f059420487a511ea0ac4092810d183a1f122f5c16508120b5420788e10ba61e7c30c856b0f89176e0bd88cb0a720594204888707ee176c35586ad058a237c2f5858911de244c14c87c505a208a45ee45db8a720fdc61c85390bb60f7c35386a109d62442353c5390bb60f7c443817b1196059420482d518361a9c476890d0d530a6411482f88d4f0fdc35486a70b111a861fb85108bb714e40bd88cb110e176c16288c7049617ac34fc19f04e5176e0b2840914420fdc2ed88f50bf313ac28845db88121a7c350858911e2103c2ed85dd0bf2174c30c86170ad608a40b282d502ea05dc1e680990a4a125424d88eb11a22f8c1eb838a97c71a7c350858911e2144c22d84c491a30eb44684bbf862a0d22510cbef0f89170e1398c2f04e914e62e188d4800300042e88538890f0b9c24345c38b862362470c1650ae710242b948cf83462efa466c40917c5170e465817b08122f042e986190ad62e9c2ed85dd0c1e221c4668c6b18d2233c25185c2919f0acc16788cf04fd170e2048bc10bb6177430785d50c2a170c15983e9144213844704c6b85660fa462a88f10452119413f8509059e137c29448e18a120b1423288e098d310245e085d30c3215ac5d382b311e223d411482d504fd23360bd88cb110e05c4634818f119a06425f1c4df079a2f8c14648cd88122f042ed85dd0c1e)) (q (ReplayFast.packedGroup 6 0x2c9a3e4c1f90406298a3d2ca7303fe2d8a3a1c3e90e851e860928c1d17c51d162928c0d08191d0e1f183f10f91113e228844f07b91d061d185b28e7f1f341f589ee8c0f181c1df473d8b360dba39dc1fd04022d9212ec25d04c230b212ec25d16891ab6273824384861032355c12902911a9626d8c5a8d470b5c49d45c989c2138c4d745c78a0e16c65ef840c8b230fc42dc8c270a120f340a4453d800a07d2106c20d0299097612e8b8c894b0ecc208447f826a2eda029c05311a50d3608585e6852b042c14a405380a61e6a170c4ef181d090e30b85d282432ed45ed40538f421fb4465824305c20484029414580a20512090c5910242245408684a503120b7c39f8887056e01440a2855f0b8a2f6c25188de824304343d084ef181e23e4287845b110e015c4808315077a171c2e4847f0a7a30dc1a6411d8242001c08e4591894a06242c8810d0b62221c39d805114421eea2d8c887056e024c48286a70e85164628784a505be132c17f44a5831a0cae11d8cde80a7101c08683b51196014c35686ab11de04a42738591122a0a8c63f8bf50aba157c26d8bbd0b96159c2cd88df19660cac4228189091a1cfc480807d02de0ff41b7839505b60af44848251094a0e122c8c12919ae143c23a88f90b622402029c8cb00a616440c486a502521a8c0498c6314f11a963d284a08d4723cc15b88868c5b0b6c17f45f7875201f42ee45919196014c0c680c104761cf42508cd317d22124151883c894304342f3405389420624086873b00a6143c23a888711ce01442fb83a911ed12860c680c10e7a0434287845b08ea221c250829f11ce015c47483a10b6512860868c610aba157c2e283bd0942239c18a88e889432ef4659883885c3164446b42438fda1e842c888cb0e82211c12182e1122e2474250818905be0b843a288870d460adc6328093075229da250c917031a212c11d88e2848718b435686ab11de245448b81290546138c63f855d1896123462985290a4e0b3c250827d04862f32316c6a5108218b441f82e319c2309c2eb87ba907f18bc47a891d054620fa317c52b09920bfa316c1890c5a18bc3a282e311fd210609488c8907f318461385d7081a0ea435146a5821a063411d88e31096212441e8c7f0abe309c2e285d7077a10344208315072220fc50b88428d47241c35186a511ff314c294484791961fb42c887a10e82211c6668916908f232c3f685910f421d040868847031233443a2805311fe23c623a850e908f232c3f687a10b221d040c6823b11c633344254741821a244c48d82e111e2320c48c8c7f0abe309c2b385c50bae0ef4206890307520da43a0816f03120594423405380a610241d78c7897fb0fcc23a835497d3059408683bf0b822ef45e4cc5705fd238e66288e090770b6411f82fe8f4705d45f483be8b231644469478582160abc2f345918f36235446587ed0f0a16443dd85d50b8a1e8c5ed8cd5118d1e8e3f6810d0f421eec2ea85c5077e232c5e487850b221e8c41d826711c520ee66a88ca8f470b7c0868cd5057a094c08e8abe8b231fb43c28bc90f42063446a80c1021a232c1da87bb0ba617542eb85c5184e0efc1de87a317b62ff427f82b70b22049441d8ce385b2128a2c8c403028e172c011833f008216425fec3130f76175c613810d0bce051430a8125009a116c2318359107d1e8e424812511c2179c16782670946238a3c2cbc90f421fb43c287a30f352f4603a801a8f47232c46a87a30f4b232415188d88f471eec2eb8c27021a052409182db057e060c3cfc4850a751e1625c88cb031a1e143d1884511de245463f855d177a302c5fe8ce3122d1e163dd85d50b8a1e145e883be8f0b1eec2e98c0b177a12e44658ce50f0a1e7c5fe8ce30f4933963dd85d7184e0304465873d19a63384671c2dd05fe14a429580e9057e0f5c27a838706bd334e3dd85d7184e04340a385d50b8a0ef401185e70ba62ef420183b519c623cc41e8bdb056e13fc0b281730b9600f46694ce398162ef41518bfd1091338648e8c7f11e9337e16c82fe9907143c21c84eb1906149a5e4c7ed0f422f225f5c3f317d52f264658bc9097230ee2778c3a99bb32e461c4c3b8a1e14441ea83f305b20a445f5c43918752f265f584b91792336e21c850e99b3116c10c84c499a30b8c2974bc985b62f2415f4beb97d61e8c42288ef021a04940b28cd10ade309c0a48cd7853e221a668cba517da245a5f5cbeb0f0a334441e4beb8f76174c66b8c0b177a1e7c5fe8beb09d61e9266bc10d024a179c443829f1191335616f84a299a304346684cd3867e164602c85410b220b2a668c27b110d333e157828a999b13ac5d5852698f3175c2da8c2718f10a5614a814899971eec664cc6f0ba5331e265850e998b0b3c17f4cc380aa036a660c123051932fe2ef855901b532f660b87ba9977116c2614beb97fa2fac3d24cb987aa0f4c16c8c06996f13842834cb5840e0aea643c0a1190e0e02485c1dd16f11cf609481250e7a062441e47a1996a1e841f5890a996b0f941ef87a296fb01442fb44ab96fa0ee455c44a9895612a42174cb382ca2e92658c16502e9323e647817297632ec42074caf8c1e32b6610840e99570a5c2834ca9826a0582653c337070932961fd836e994730842084c53891a314a650c4e909a9327e1e983db02b53276019832482bb) (ReplayFast.packedGroup 6 0x10e41aa43b789c60a7428340fb856a16e4613858d076e261447a845904fa0a0426880fb0b0926c616a82d1136134f64b98229112d16160f78bc7033115e62bc858503dd33961608ce5057d33f6168893c96732ef46058cfc84d309a459c44fb883e109423b442d884a10b427d8b8e9683109418884291681316e1f18c5a9a77119458a44439816149201cc03908850c8e21f83229a732f9c5e94d37806a06da69ac4d7082d34ce1308b88809306fc0e0804908ad20f620e883c9a63067c0d182168ac7014423285629a5f12e423288a09a5b11040db4d2b846e0c1a142c3d307aa0a32141c28505060f724eec3e307da27721bec37d0a4934a61c8840c9a4f07c415f4b2b96ca08045954d2587d2136c6144d23846e0bfa67ac33719e932ae2718caa9a430c545ca402980520bf414880ed008a01a2614c3a1062a30a42064cb585b2092c17f8289196a09c268fc19f04e1347626d83be9a3715cc2904a158006001405c43c585aa185c1e28a148c0b049427086051a332ef46058d188c0b0ad41f886050aba141c13688f48c2f138416a82f90b4216741ff86169a330b5467ecc6d07fe2f8a5c7c31107b90226044808b0035040e127812f020505761e9815c88f70ee45c7435b80ca11ec1ad4c8186ba0d5c5fac43b06511de61d583a707261de2337c3b5080119b6336866f0035142e33386650035141628283c30a1506860d08c80804f074c01349ef89c627ba14ac12905291d061f087408ac70fc42b1460387d2180a2d9c3e10b65276e2428cfc91d7274c4ed473f87362fd22adc7430e7d0ede1f888ea81ff0edc07f430d861a156a19ac30d066916be18685ae94d711345354d17805a06c268ac2e50945343e0988d0e9a27126c47785229a23162c2624d0f830e30c2628c4f718a116ee1d483730b7630b2686c36106fd341618883f709d60f7223dc425083e341c23d4b2388520c442128b588b7b020431f4249849216f40ec81e516452d662578384968312bc1c64a3b8dba245e24d86e6849328ec5ac81cb1681077648b8d0504922c840ee8a1e86b70c3c18883f506b5342e1e681748e1f08d418347078016005404a47058e0a0e441d087068e0b1c3c1cb87049a130e441b0873d185916ee2dd85d89a0f0c3c188806507ea0d5a611c3111845341648b8a2d1662072c5a64bfd861e0c445fe4d0387ee30e2680c3f7062213bc09a83dc8f47044c0b287a299ff04f41484cfd8412124a67dc11b04e933e61fb85f899ef1c5c38683150e3523d615a88f4999f13846674cf5815a0e1a2b9c3ff0ae500ce0198cf3887e0ca2123c04d01b908360d281a3058101ce039820c833306641234cf1884207d2532c03114c933be21e8031036933b6075819099d700340fa48e387da238a674c43d19cf00b40da4ce584960bb2670c4210925335e22980450389335622a81c099a7126c3fe4047808e06fa26ac25109a9334616a82d71265333602281c2999301140df4cbd808a114c0e14c8387ce26e2640c1c3002210ba0dec1bd051d112601f8448890311540e1419b8902066a63cc043089131de446882d05ae2272632c5350375112622481ba98c7010c22381ba98af05940b74c378ba630b61ef840c983b12e425945ab87ee14522bbc3f307ee01aa29dc485041214ea013c043088e08bc2bb81ba803f007c1a1802700b216ac2a24c0d81420e74309817686ff0cb41cb837e93b7276c4eb839713cd274e1d389d297eb0e4c1cc89d493a70e6c1d689d293b70e441d089da97d30f9c1cb840c8c370f9c20645bf808e24121e0c3c10796103460b817486fb186c30e85bf18420df41e0840c97bf1214220820b092518be10581b289e3283c278841f085218bc5c68492977706d43e44b8d96520bfa5b0c10d04f52ca610482be9437162c2ec4a0f8346069415d48e38742238a450c8a708c6228248bc91703be074c0f58a0e922f245c0f281cd14352c9e5938b28922f245c5094b299666081453a4b278402080c53444f189e20bfa444c88903f208045944889966207f45b044f18a5213d42788991111124663aa807d12c122265c68b2716c60c022edc8870bb6222448c4b8d847e13242954b27971a106c29484f507ae14ac0fb8c5317762c9c0494bbb883611045dd8bcd979a2cac1028a6e979b07fc0fe8a68977707dc29484f507ae14ac29d838709612ed608d8278964f2c9c2584b8d8a5214ac2418c4896c70bbc11a818b00a52c9e071838694e70014009811a94d7131c5e94a65888206d2531c20905fd294e2ac85de942f01f406e49ef854224524d7c1130bdd246e52981fd149d16c62d88508922f076458d491587d21194489c90d081d2426009811e836711040d945ad806e006a05ac0b7016a006a236c5ad08d9241e2128429096124160e284f508aa14b2481c3e912033324207473d8e7a175247ccc810ad923de2b6807d190123d61f8814891df0fec1be48e987b20e1a473c18905b60c0a471c315175e166c5dd48df997a31aa46bc98517be2fe2469c125094117be1ef83a900fa10342ee85d507fa1cf22a1c46d00b2150c2f7484b8252179a424c391108f0d841c0484587c631da3e6c10d07ca05943e6484389c6138440c484182162ab2324c1290c9120fe0b28be2907b109c24947cd8256307463547c98f9208040fe820514d51f263e48a6503fe))) (q (q (ReplayFast.packedGroup 6 0xf1e1ce869882f305dc0bc83ff078d227e1ce84110d32174a291cbbd1816148c29283ff1a15207e2e984108a2b11c428a481d9486033c54a481b85320be22e6c5cd09b91fa629283c91a251ef661385d717f11d8602887608f730ecc5be479798422fe23b2c3eb12011d8614f814a8d4b11cc28746998b0e2ef4050817902ee0f2c472469787d234722c2c5850f720a5c3de460787d22ce46a740279ab6009a021c0991091009e02180268b1f0ecc20644438886174a1dbc761073a26da111c3af072e1d9210dc1a51a3d06ee26d8caa80870a741f482d10bc60be41148223081e138c09585d30bae2ef462585b902f20a0428482cd0086111c6328592804f0fa41db829d05a2163c26885e3081e0a7416882f909c604ac2e985d7177a312c2dc87c502f2009c140850902d6010c10d84470375091e123815e8bf70284644452d814214b22f8c2250989179615b89148a5b321c1e5838288c3276c15f43ed873a10342e98bbd0b0e0f061b080a1191d087e232821e863b28dc59e81cb16a906761d68b1082c32ec462b40378bca00dc1e0831d033a05841f689c1103a048609087ba87db067418e83c1006e0584692894a82c30fa44c4898d07422f0418a840d020a175c2da85fb113d00de0ce894d07da0f04230831d00ca0fd40ac816107b2320401b835688c306744df84e1033a261c1f488b308c10fb60ce831d07da01944a2452987d2136c303850488c326e4352811310350fb618e819d09fa0f4c293894507ea313c1ec8a6b06b90f060ce894d0be211841e0833d033a22e21e0c19d128e0c7419e852900c20c9402683ed033a0e842968165161a0c544e6890107da10342eb85b5134622d4234834f16e60f02296c3ed074210342eb85b5009a207c18a852d06a114a60ce894707da0e8420685d50ace0c740ce8159020a14a462b80770102355446543d387a6324a2f8c5e508c20fb40ce840f0bae16e42f8836586ca223a2f8c46107da103c2eb85b5063a06742f889a3133e2f0418a83a1020a22a42fdc469177e0d422f8c487063914b623487e88a53041440e8bc1103d11860ce894d033a11841f485291202254a294c19d063a14b403283f5195224ca230c4610a5214b22f5c46511d917960ce894c8a530c7403283f5195206742f285290a4e0b3c66a894d063a01941fa8ca902ca06741f4840f141a2c1c56f85d303aa2ef463588a88bcb0fd41eb8c9f022e32022a4c5490a110efe08683be8b030fc415b846517de3182296c19d12890c760ce87ab08c2067418e852d0496160416782bc8a5b14b458345a786ce19ba2c0c12502ca2f8c470856f116e272c61382b718c10c7618e8b0689bf137c6424537875a0e9c4da421f843e1312296c52d0f2e0ab43dc452d855e0adc44f431d863a1e5c15188a888c306743fb445f820200d408f4417862a1c4a117cba70f5107be2fd8af6833b07bc19e84fd02e2354c633841708fa08bc14e852d033a22bc458846305aa0bb4584419d83de354c6338d61082e08bc29682a9053a0cf427e847d162a1184231845f0a02228434c8697118a092c45d88bf05aa05940b18bf70a361464084819c8a5b0a7444682a9053a04d427b82e70be20a32117c41718ce07bc117852d08c622fa296c1ef067a13f420b85a6845f07bc19e84fd082e11f46b08c671aa6030429b852d162a118c11788c48a6f35841e885d3177a2e9c633888c8a5b121c29684630a6d14b627b82e70a5a125424383d10bb2162c0b283ed0bd614dc1d68cac8a6f0b144534417902635820cec4170a6e067457e422f82ca0fb416a8163122609fc28d851908c2117c163822f0b021a2434585e49ac3319c3f14c8d865a186c2e98587191926c616289308bd7174c2eb8bbd0b7217ac0ba491389c2244a409c2c7091e05ea0f7cd531ac207bc40989b09aaf357c4004bc7941a2b5c0e58ade93630fd40328171195226c45e34103822a040a409c81303de354c6ab8d5f858a24aa6abc487115a2c1a409c80103df35846a981ef10260f442e98bbd08fe355c1e885d3177a357c0b2806504fe05dc10c809901ed355e5d382d51285204e1fa806519522c1c14e8c4f1032204c09182d50f76174c5de8c0b1aad07be6a98d6103de357c5834d63858a247a6afc3d10ba62ef40b28c4f0246357a0f7cc5503de2c1a6b0cb070566224260bcc17174d357e1788174878b08a423283c49abb059408587a09aa7354c58382b30f291e6e163879a9ab70aa41f482d1076e09842c74d5988ca08a42614d5798da0ffc0ba447f80ca11fa45cc4fd08fa2c5423184691171355611c80f886cb0fb41b245fb85ee2c1a2e6c5cd0bf52f1e1768b0a83df0a743fa41bb83de2f1c0dd4d53856a2c1a6a8c0fb0add326e1c78c9a9a330fa468c8d4f8ba6103a657c2b50f4132b617984c28b1f138c095827d195a163a1dbccaf076d171e1f485c6804f138c14e82d102560a0428482f9004e05e26a6c22d0e91352e3f9810d0f4d352616a89308f6f0a7415482b50f6d351e15989149a8b0acc11382f891fb0e4447e4505855a1412459c987055a22ca6a1c22d12e522b6159829d1159350611388969a7f13dc173852c977f01340ac454984ce140a29ac5350a9116de1d18bbe8a0b119428245078b6e141a5d7c2d50f6925fe1ca8bae86730c4419c4585855e0a8c4bf4459887e) (ReplayFast.packedGroup 6 0x142e1ce866100fa28ec541447580160054047839d0e2e1c7433b807d122e2a0a235c6e10f461b9c3708c5b0c6a1b2c1ce84110ba6302c23586bb09ce0b4c292446b8dc21b2c31a839d0822177c2d285d50b36174c60584b918b6127c24e846b0d760b4c602881b07f6146436483090c4610ca235c00b002a023c3658635073a0064008846b0de6142c03e8a8488d71b2c31a839d0822177c2d282d310361b24370800b002a023c18786cb0c6a0e7423584750d1e3484349446b950e01f4330443388d610cc1b54c6180f6293262dcbfb1a020652554c11b1551147e24d84e70a3d315e1678cb0980f2ff436e4aa989362aa4603864e85e30bc4250430583160c12629c10d0d55313e00a8011017a2f525e9c2b717a513ee1fa830f062213ec1aa4c378de631fc3884c35845a0be2321c39d0736190a614c1850262313a20bc4170e3130261cd8c2d0baa166c1b0831506d5301e08686cc98070f7c614463d8d9610a421284b9093612b45cc4397872e18f2483c90719312ffe2e98d288c27184c6584539826234121a5c32d072e14e40a5834b08660ac42354bf1884a00440e14bef83122f225c7c4ef027a2e3a5f2cd070e0923de0b288f7196114e61f3853897a724541e685e68b871a7c2e14b4f83b62d3a5e4c2db060118461cd849b0c2123be08e8abe8bdb0cb41cc849b11de17b2157c10b055d2efe04c8ba8977707245bb4bb7877e2cf42e6c4370b9900ae0158253051929de5358bfe8fd3302c2c3849b073e1fa2236c4d909ae11b2324c07d14ed163614d864884bf01f42738cb302560b5c2b6856f0ace163462b825f04ca09f259bc23b166d2ec666383068b5b062c626412f80ca313c0998159025e16b20efcb5103be2d2245fc16507ca22fa5d2c3eb0ec304a43b045b380ae04342d94697821e1a5a249c4830992124a5c2c1f71785160e2658582959307fc1028ac8905307fc57647318e6201ec03f88288eef07fc57447318eee02043984b7d83ee024a40dc227103529ae16a852294a706540c8813103051f36168829b0f9918465358c2c89e7294c279437f87d20e5c5be837f0b0e18425bec3e909c20fec1214b55844e222a59ec10d07792ce616a88e08887110c5fc4127807a049c0a34b3783120bf2596c23511cd2c7e086816e92ff01f44bf4b11977a32c20bfc131030a05fa521c131030a05f2055c3f7015513a627684e9132126264c484108aaf155c2d1431d82ca2f220d3c1a7163e076418e41a7834e079418e4a2189c21492462c2b308d213842d847a385d214ba10bc7c9042e232a3d0ca21081d0abe26d82af18b51d0612582d90c120aec139820705f9134e2328c348857030c0a344238a1e336418342ad85ca3022141c2e9057d09461f2812502ca044c3d082670f45093617d8b07049a143c1288974849b0bec126823511aa0ab4583424d849a0844265823e849b108c17d827904e6041412684d3055a235411b889712e61d04141842b12e90a0e44b84fd05420adc23e893d0f5e0fd4654835305051d062878d3b12e9134e17d8b068857116c36a86d1132213b4238895f0d4225644b587af00ae1d02134c8c504da09a2211c92b05f6108c495842b0422290c46a442b84ba24aa211ca51049a2c32156c25112ea07dc40082dd05b60b64215897710b224f44b587af02ca04344af8ba5010223e2128c2d9127a0a8444b424d849a094446a424d89a625d4211841d05f608dc44b897308ee119458082a1055a24f4126892a84a309444958a4385922002269c4d30a1e108c20e8a430a220fcc2658478961b0b645ce44f185ba13c202fc05f00c6349c00d4b09830a305257ec42f08ee2af61288ca0851b13bc1464571874e1042015cbe50ae200ac08f4aaf89d22e72555c11f02bd149e62984c90a4d2a863e28165004d2a7e559815314310f1615983c4952b13bc603404b8096070a535c3810ba529562ce85e30bc2302c1e18c70826704cc02f8bb6829304a4151814894a32944553826715552946132826d1609293e0fb84929487132c5e94a0d941a2a9454f81c715412836506816d149d28360b68a55038e2942355c29b0d550ce61fa83390036017c1ab42e385c613c21e0c587177a05941e040af82660614057817c8b630fa42d849dd98ae159c2ea841093970fa460d499583161c3a4c6c81f1313294c06c490593122632450c02d036f10f40db45bf9a5e2284234899487df2e142808b86869f00f400e80c300b104ee48285bf0276060a0a1c3ef0796050c1a749c187d210321c0c58718160e02352c4ed09d21a9421749bf97022e440ed8b3e9373121415f49a3965a2cdc0e98b1c931b2b2c56681e915a126264c481df03b62c024c4caf303c62bba3dbc2ef0f6e0a4a489c4e70501207e1d4841087070bbc01b438187060e041e48c7281f7175c270812905a603ea296c39d0a5a207a472c20b0361231655e826b155d10ae10683f70a22143c1ed84ed09d210e4462818b05f6024c215842f002a002c0a68bba8857121416087c919d2057c137842a918b0f6c18384cb047e313c23c48bf821a1e8245dc2d9060122e609f828c82f30b546058bbd02f114b62c38bbd0a5913ce1138cc287770f7c1dd425589e6095245bc3e913b922d61f98c8a9167283c60148af85aa126c29143c7873a0f1c61b48a798de207a34cc2d517e1)) (q (ReplayFast.packedGroup 6 0x1c2a124c08103ee1c1c0b2830f049222dc18283090e32105c2b48a59021a062c32b430981020d8439e8d28860b02043858d090e11092637f86f911c61bf2121c0a1148902fe03d85bc814b02f402786cb014a1b541f486e709c20b5468c80bf07fe059444f82430c8e2f9431340bf814a1b5402780bd0d961b9c16a83e9181a346402786350c9e2f940b588c50d19029600a80bd02e2004405f8c5505de013c36580a5006e063c36a80c1017a013c1f48be5081a174c5de8304814b0bbc0b881910149046612484f1023202f402786cb006e0c2437f86690c760fa429680a1183612540958d3f0ddd0c2612484f1017a04640278429006e1b2c2128635096234fc36a889f05a21aea052c0a51521092636e86cb009e02f408c8429084a12b433086e70daa126c27e800b00320fa4207852d0ba6161c60585ed0c6a1b141ad8aa882331b5412480bd009e046418487010e3a19cc62a83d1182e24fa184c249023202f40b8804f032203041f486cb073610342e98bbd0dce3154361830595421aea124c119017a013c1f486cb04920e6c20685d3115e1b0a124c51d0e020f442e98a3b14d5046605e804f0d9610a421284f1095a1b541f483050492190c20685d3177a161c08c42498cc2062c27884fd0016109420f8309046a2fc407881b508ee28ec124868c86130fa420785d3177a0c74327430589e21b9a0c0c07b01b1046632186dd0bf618d205ec6d50cf20464687818105b62f240c484250852005400880bd03060f6c63d84b70d960c1415f8b9903ea123c51d4305873a0e5a0c0c04f0302062461883d5060a13f4212841f08ee08ec4734305861e0c441aa41818d960604157c39d072218fa0c0c2af0302002c00c801500220c14336804f07d210342eb8c27189e0c3c33382a308f60522182cc4f055e013c5fc85d7184e0c143a88c7f0c710c165fc85d7184e17542cd8c4f009e30dc365836100fa0dba157c1810d96002c00c80150c4a0e7432a8c2d0baa166c329808f0236191c4bf807d05170ee45264181809e1b2c327818103120abc627828a855f013c1f481bb0f76175c62785b9130a199a0c0c3e917f60a2c0dd81810cce189c27182a3073a171a145c8d70de9060661883d505b60604187831106ae039c47341bb821a2fca08cc6790d8606ec08c804f0d960c24364804f09c20fa4365800b003200540088d290ba6161c18286bb17aa026468682af051619b2157cd15065a193c36682af0d690cb61fa86c4860b1984365804f07d234a414e83910016005416280fb0c9e0fd43628305065a023c3248750865b2f040b688e286130fa438d87170cee0d841c88d290baa175c2cd85c5184e2f6c3768d150dee31fc32c83f519ee0daa0ddc119009e0fa427e86cb03761c6c38b8d290baa175c2e28c270cee2f6c3768d15085a1bdc0988c7f0cb106ee08c804f0d9613841f484fd0016006400a8011065a0c24335866d1a52175c2dc828b085a199c09881bb01f6191a145cd150cc60aa414543098d9a0f442ea85c517b6175c61383091a2a1ad2184c4fd085a048c09883090c9d0cb61f484fd0df619a437e8d290baa175c2e28c2717b61ba468a842d024604c41848650862f294c0c04309821a31fc47a86ee82330ba402783e90d9631ec29583db092a060c04c840f0ba6161c42482e918f60f6c0c1804f07d2103c2eb8c2718aa0054008866b0e221bcc63f8653161202f2052c0a10c69028e0b28176809f1b54370804f01461e8c37340a38dc211ac02786c90d960e441b080a50146139c1be84e7014a0e44202849b06120fac094840d0486174c1fc85cb065a0462184c16b060b0f9c1c8840d0ba6161c68680991486193a0b5c64f1a0e1b12051c39101461aea052c39101460b3c0b586bb05a602920b5c39103022f64327809907d610342e985870702343424d8119980e1b12052c1890d85028e187800b00322e3c1568d0107e61ad408c864f0cc21b34362810b1585015e1c883c307921034648860a809f1b24370804f120e1b742148425095a1b9c365849b0d960e445cc404f8cf21b2c370846b17fa1c14311850b060a326402786e70dc22ff43828057114e1bc202bcbfd0e0a186c2e98c6f0d75013e64c8bfd097218f43618125009e1c3434d805705622e7a027c12507d60c2424f849d05aa15cc20687970f7a174c2ea85d70c3a05e434c859b0b6a346c05280a306f60de40b584e50cba1a44347862108660d2c0278001062e0d2232ec2b10296015c362463d9a02193a182cbed17fa1b141f386c91a52174c5de863d04761b9c330864f19660c1416c86ba8c7b08ec0928661198a32c2285c50b191a1b22311c6c917fa1c143658495191a142e5fe86c488eb0f9c64d858717fd11ae370846b08e9031654280c5170111d623a8011002a02ec31a86cb061e0e745fe850b01422a6436686c9062a1b12285c30f0016005433f86810cfa0c540478c970cb911d63658635073a0c3c188850b08ea028433f86830cf61a04483822d181230b4343867d0bb2126c1f983550b1632ea23ac011002a02ec36584750c69142e008801501761b2c31a839d17da11d405086830c7a1a1a23ac39d153911ae3708015002211ac16d80bd0ac2060a235c6c30dc21e8c3658635073a002c2148015084a023c62d846b095a11d420885d30a161c5437982d30fd1) (q (ReplayFast.packedGroup 6 0x4e11d803f0042007c0e3832b01b206645098013091a22241f7889100660d620ccc23b01d703ac565403f8042007c11d80130656071c06c888905de12e406081c50332037c2668a9319aa14b40e9803e8333071411d8013003e0cac06c888900420bbc25c80c11422066400f823b00260cac06c8021062214b20e2c01f065607e406c419983d608cc0cc403f8466318a010c32b003e0364100823b00260cac00f81c701b20e141b480211112073421a848d0972030426683ef007e33542854095838a000c006809487df0cf41a3834518fa2dea01fc03f088e150a1c2c013047603ac0fe8ae0839b08ec0e681e50a1633241b4c1fd1449071e00f8013065608ec0e387c901b308ec06c831199aa13320edc3ef16f1071e24681b500060cac0df823b003e12340da802d038e044444341c78476004c04bc4c709be2d9200fc1c708720c4400f826f0b85007e0e38cef0476071c0ed8ce900260cac06080f5012e131c01c8ce909ca29d40ff8b5f144a2d1c5ae8b5b156a075401f8369003d0c465ee81c683b708ec18382ef00a5071e009823b06221f241958887070a076c66b853d16f2071c5a9453d83922d3a1c2cb3b1666079c0e78a1919ae2c92188c01304760c1c07581f5110e076c59d8b3303ce28620edc3111466076c517431183c2242a0facb2b0e7607e459941b986220e140274013891e0bbc6268053091a08ec039853d002606e459340138a7a1224247823b05fe07d415c801319f514f6244848f0a79151e0fa800503690d2609283490b820bfc5de8c568a730fc46ae452d963207e458d450b840207f45a3403b864600ea279c009002e046c10d44e58f4a080c0fc8a6c89bf07fc53a44c783f2080c53744b7912e227444d87950c0e20b208fc009002e047a25ac6a50d41003e0078003023d12c61d1831506e512be6a589288907120c2638600811b004c003808c895b001448440c984320354064881c89570adc45f447f824a0fac309447b846a08dc39c8899112e0ecc5894477876632fc5d0442d8c1234fc1258455085910ce22b8ccc883b29441338b0d083a34dc219446b8256044c47b426788d6096c1338afa88d72be41308b04886710cc1358267159910ce582826315a910b60e081c309ee22e2030c18b00c20562214c2d903160c02212c52f128505a6162892e82cf0f442ec858b056608a46a38d5909be09fa054c16902ce02a4299854e882f0b4c35644058fce0acc40b43f982f61fba1f6c3ed14722a3c0648af087db0fb406680d513f90fb650480cb15190f9e20c8ce0879b0f344b083ad12a90f361d083a90e990f262ad874307be0f943e9437b86f611f210bcd2d042d0f0e0c5847e87831d1c116892c877f01740ad41b7806a06da1cbc26704ca2fda1c6c2d312f5036606c888686fb00bc679437b88760d5a1bccb110ba506be0d78272802b0ebc1d989d68023004400a80b886d70dac1d583a70edd0dae3b683b313a90bd65c88267173509a6134826504c6099c558416b8202046a047cd430ea5002e00c86c9009e0c441c3800b011e2c4c070848f150a1984040869c811f013c1888387001602cc33c801901321b5436483a10d8a05ac5fe81250dc2272c330400b8cc21b5431a800b002a1b2404786a68033013c2148311084a2d6436a8019009e0dec04c80b30cf20de4027801906f602cc33c80990daa0dac36186dd062219840b28cf90dc20f444e585d30bae17641e6838509f62ef42dc858b092a1b140bb83ad08c630fc17a84c286f7013c188838686f3193c1f58125183619821b5c4250852013c18884f116b1077e16c83028033013c2148311084a00640ef838505c612ba0c0c2250301077e00c8015002202e4278832c80331b0c1bc86e10016006433081df0d8a0dec3278195056a1b3408d810d154d077e36e86d50c6a0ecc36183790dc227042ec858b06d6013c1888463098612541c6809903be1a321bdc4fb06f31b5436186dd0d9a1eec2e985df177a169433083791a021aec3468ba70d5219e416985390dcd0de61b586cd0cc2002c00c864f02360654086824115490dae36186dd045a18d21b0c2d514a906ee1ef81ba82930fc40a4434b87ca2cf21a4c3e5077d0cb65a0804e86132c8c027420f841e33ba10ac21514c90c16611804e855f0fc46574249875617c2121caf7160e073c56f421d875226320efc4f3081104662558b868223044408c84b503d2079c50f4119822228745a481eb16a10446088811903a2074c5184119822228a40ec8b768223073c0eb81d51459036608880d91346073c0eb8b30822304440ef81db03c62d32088cb1d163607a459040d9838e07345dd40bf9466072c59d40bd87221dea05dc54d0a8d029658b8a9106ee2c4a048c079022205ba027c119009e123c34e404f814a046405e8171009e1b2c00a801103ee092405d809102ca1c1c05f830509e2090c389864101420e541e0855101b2087434a4243817e05941f482af0bba041416482430c8a18dc4818cb50c710c1637f86fb0c760fa41f640918cd609240fb800b002a024431380a100fe2912124c66104921c4c37d84f104761c5c4818cdf0de509260fb870702e2002c20f80810492341c0da83050722296c533818f0476080453843058016006408d81f70e0e1bfc38c8657047604345258201149109261248391071e) (ReplayFast.packedGroup 6 0x1eec1d985df126e156450b805111190f2e68a83d30f520f4c0868d15127a1eec2e985df126e161c2d2888d04520ac42f382f902460f2c1678183013202cc47e893887a701241e983db05a61ebc3dd85df0b4a1aa43ca43db821a0a6c09485e70da61b3c17343d38f6a043414d81290bce25da123c2c50f76177c2ac83b307be08b427382d3082e1d1428d851909320dc4082816d048d0f2618a836c870b051c0688b1e86a30eac1f0805508ce0c5450b855306a1012e1ee845700950b9e20383b502520f9427382f10aba172c169829b1896244c225858d04fa13442af85c518160b141738c0486f308b41d9816d01b90dc63dd85d50b8a0f7c5fb85cd07790bc61f28c5285cf146c5db4049858a0b9c024892e85cf0bc424382e686570ee41b842e780920b9c1954369858e2362195c97507be103c2e98bbd12822e9c42e42e785ce0bc4098804916120ba40c18a0f01320aac1ef840f0bbe15643ab89791752258a155c8ff055614aa173c04912e90b4663d82e705a10bc617888d100920cac3d9435f827a3142195c10d00920f244ba840f0bae309c355894085e30124175c7b310ba08cc4ba42e789ea0d7a16ec4f705d633fa168c2e90a550b0e17482c2855f0b1c0bd42ab894e013a13bc11b04ed0a3622b857a84db0b14496404999f21e8c024425f822612ba119c12505e2238207dc2e70859012602480fb0f0d086e16287a681f705942978c55059e02563d488df0f5d0126086852f18aa0b3c024884f02520a6c2f38858809323843e6893c808725bc3d680130086012404a8c55127501264b888570c0a0b540b282af009224a40828c3d1275010e4b787ad01f60ba401f896b12ba0f442e985870a5631ec24a84a707b6259c021818281f7004c001897112d625741e885d30b0e03ec49d8bfb17aa345404c89290f0a0f2c47e81950166259a07dc5d7184e0fc414a80fa807f25b401f896e8427111c5ea8bbf0ea100fe01f896b06d224ea01fc013042600fc3a8822d12d6257403e821d01322f5442b403f842600fc22388568427004c01f816512d60f442e98bbd062204d412588cd1a8e2252100c2e9062d025642b804982ca138c09482c50f8a0b446a8403f92da25bc01f836912d500fe3d6896f0026000c4ae82b512d62fe42ef855900921d44116807d012a2ea41678099062e065401f8a610426024a0c9c00b0952259a024c96b12ba012449d8bd5013202cc10084951a7e064a100cbf90ba6161c42489668093000c4b5895d074e063c16e8013000600dc0b388308027252c001c7ff00060cac009402b83d623b2001c00312d6004c4ae8165003e13c43a8802b009208042b68bbd0ace174c5f08409020a086c136828d04be08ca146c8f1135509b647889e084370fdc10d8bab03721622100c971196624ea024c02b12d613c41c2402b92ba25ac001801f0ea20ea403e82d91a46024c4ee8a79020a099465a89288007004c195801312d60aac4ae802b0ea2000c278892912e2097c49d400392d600ac00982ab026a0b6402483f709de000c146404992ba1d441d4807d055613c440f89dd0bae16e4100804912520de44b7420193e627c41bc8996809327d44cd826d0a0a22f2015c96b00260aac278802b03160e14180870f059e0122015c013031625ac15584f112ba0b641e1802b05fa0f4c11a84110bb2162c10082c9132e228c10f899884032374100891086f30fa41bc42ab9a1e215c4ae8ce302ca13c42118751103e174c5de82ab18d624ea211cce309e20e14129c18b04a50f4e1d383a113bd094e1fb85110e1e143c1f38cdb08aa0f4a001c6190522094c229800285571a8c4b842a3822e0182119c8f11325077e2c58422839b29d452280cd1509071e11a81de832725c44b3849b12d9004e00987fe828b0aac0a240eb80fa0872009c7ad01d6071c4b581cd17f2177c2ac895d00261d441d4807d17aa02640c941c781d60b6c15f84f112ba25ac0e3896d046608de17f8cdb13b508ce49d896f0b920a8c48a8894838f2fe42ef855917f62f540c480990ea201f41d4819381ae014444a40eb92ba064c0098751031a01f45308093046e0b3c16c896b07d62fe40e388e10bae03ac4188c270ec1064e278896b046606340c98ce3023a2104494423392d613c40c9896b12ba25b41d382d919be08cc45d808101de2a120e6c1cd1275064e0c9897084670bfc119830089cb0b7c17f409587d2025226fc0b3009d131e08b81ad04f111560328478889306b42f4430389c2179211bc237060500ae09a802a888f06145fd4435844a262220ecca30b450fbe21e8512870b24ec4b7890312e1000e0e18ccd00062aaa1c0cb2700e607d21bcc26504da32da100c5d70b72243c2ed83e904010da64f788948657343c42b404987ee062c5858b070366012420e8ad715be072445142dd85ba25c2188c2c512510b764a58b3910ad08ee1cd838084672d8c0c6420189c215220e6cbf90bae309c16d8b370ea22e9444a41c7859e0b74470887e838b0b4c14d83eb01b1066628c81d10af211220c9c19301d703ac43441938eca215a075c6a311c103662f182f8812b163c6088c34804f0b44095802706f20f4201fc19315ed00c61f587a0804302cc1c4401f8b5a004e24781c7002600c424681b4802708ec010803f0656007c0e38013099a03ac0ee84550129))))) (q (q (q (ReplayFast.packedGroup 6 0x87610e822d044e226210ec01904fa177c2ac821d13de2ea4449421d92c2246410e424785d2283c155403b845e04c417789b1020608341238759030a023c0578c13009e006c02e8117063e05ec04481ad0075091e117829b048e09f42ef85a5003204c444e8d45059e060c4b2809901d50a6e187829a86230acc44b430f98aa25da182c2a9053a260a14dc22f05362c244bb429b927a0a6c4bb82ef0402026400c810712e61d4c44b803f07c617ac30685551752257a14dc9770da20a6a16ecd410ea508be3cd8019045e138416e87af1a8e1e5211dc49b04750b7624787b0845f08bc3da801905de0b740c7830507061ebc39183b302ce1e52182c78705bb12e41778283060a2fec5ea8d3f032a02cc62c82dc860b00643d782eb8f5227bc3ca422f85d60c1413e85d3177a1ed462a822e860b123c3e842eb85d6123c3c742eb8f62083414d87b4855b0acc2b542818732118c140429b85d20aaa144c07d05a600641f184e10a0e0be42ce859f1816159c2cd8c0507fe0fec1958be08503126c26185f30b0e302c2f6427f84fe006213ec3d10031041e27e810680bf283c02f40c589920312097c30f025d069e02681a68427352442641d1853a0aa448f4137826e0716098818518260efa00cc107003225ba0b4c3050a4d041e04a8107003205a20c9c2c7118d05a618881c51a0625ac0e281690326074459c87ac83a31f3c5b988e0832721f4418878d16e607420b4cc7505de326467c85f9092a143c1f984f317ce0b1c0b48193083e26440bd416982d225720c9cc9906ea064a0e8cbf904520ac462341c5838a25ac4ae821303a225b2109c86910fa21fc41883a705a6107435441d192ba0e9c20885d3177a2e9c49d41c599f214bc167896b12ba07140b288e10bc21f2c3df86a90f310716434887d10621e341d386a9182231a20ccc1a50d3d041e1758107003207440e2875112d6257440f85df0ab20dc416281991302084c4cb41d18ea225ac4ae807d0752207c2e985d51816166c6528c04838b0714177819517f624ea0e2c2d30ea225ac4ae881f0bbe169440d82c500921e620ccc2ad1275052e1c882891091041e175801903a101265fc85d7184e174c6058c4b07d6139c169829b025207140248913180a110c13e814b020e06620e8c31103a2345449d41d1841a04e43d6812905360b4c273896b038a0fac5fc85d30bae312c61382810296074444a42eb80321e8c4b84289992210420b4c96708ea255a024c29b10950066024801902d1058e18a81628093006402482ef0512092c1b486df0dc231d468a82eb026a040c0d78273035a0de60de8ce485130a2400c8941091e0de41c687bb05a600642ef85a512f21aa444d4289858e006446c41a184963064144828503e6115c0d041bd83e607c4217801b09f206f21c6c01912e90de600c804912f909c608b81ad04e10dc6350850f08e62eac244820d03723092173c48f049612342e142a785f20b145aa426d85a6358a123c2271139086e169874882f302043a7416380fa2e8a055c00b0035006600c809585de204a047c0b314850066047897304da01244bd87bb0bbe16941ef801910b608cc48087b11a0624fa00cc0190db201240b187b1015602543aa838d103622620b1c6d70db601244bd82e7012b345449f408f811e02546ab82c5009226c43dd85d3109a29dc0bc88af092a02641c489268153240448f4095812a02a42778bd502620b9414883f7178a144a054c095011e01244d88d5f0152358c3dd85df0b4a0b14354888a81531eec2ef8559059e05fc153408f8152012404a8d03011e1eec2e98bbd0436091c3dd85df0b4a17542cd85d307be09641bc884f0d721adc49b816502c629dc0bc88af074e0fec28d8519092a126404c893906e22eb40b683c912690de612389010d5220b2123c2ef05a63344427421b85de0bb442f8ba7084904e609c8a428153083468a80950262023c3dd85df0ab216941fb8049003202ac10d80a9020a325402682a706f21d2435487388153345409881710f76177c2ac85d50b8a159c2e983df04b20ef418582a7079608b41d987e9048e1adc49b8ba917c20c6c50b803d0151091e1ef87bb0baa17141de830b0ba6302c602824707fe17dc36343cb87be1eec2ea85c5077a0c2c2e98c0b0e9218c43a784e7180a0e9c3a2851b0a3212641b842a785de0b3c16983170e922efc49b421b9a2a1eec2ef85590b4a0bbc4a1875912ca2ea404c8317059e206c44e413989be02aa047c0950092023c4bb88591a060b5449e8c6f0b3a1aa444b408f812a01244bb86d1003202ac3a9808f0262345449e82d312be01f41d582a7020a086c2cf8138854f3254026889701ba155c40d421b8ace01f4169816f07fe301430f85a50273206c44b4095812a086c04a82a71abe08cc08dc2c51099025609c82a7023601243da82590f0e192c3268165175e058c53b80950a36146424c824b188a0dc209cc7af02370a9c02483cb07b60f4c3dd82330baa213c2e284ef04960d2c42a827504e60c5401a885302360fcc09c828f80960a3a1e9c85905aa22fc1588896879725dc119885e854f0f2c10d8049079626c408e810d07b60a9c1778d6317aa2fec04c819501660b143088926854f0bbc49e892b17aa2fec1538195016612cc4b4849b15750f2e68a83d307961ea46a6893d0e92) (ReplayFast.packedGroup 6 0x24da161c2db17f217642c582c50a1e0bfc22d82190586131216ec2dd1a2a0baa16ecbef05b61ecc391850f0766129417f845b0bb2086468842c798fe04345e988b0858b1d5c68a89410f72226a161c3a707661d3a15ac7550ec22262157c3b5021a0d2c2e5833f028d0ab64d2801910290aa643880190fc10a9e1ef8c82853b06940d182c28537068c5e8818283d307a458a41cf83d2073c56e405d89c60172149c01912650a3e2028299053a1faa031c06302bd0a3600c8946851300643a5428787ca04340a3428595ea140457942818b0a0a4a0b9c49b0981028e0b280a302e60b3c660427f820e254a13ec76b0ea2136c3ae427580321fea138c0190fb509b606680d313ed03460688a40847f0064402423385aa1f6a117c0190fc5089e00c87f8841308240df89da8443084411f421d817a1df210dc485041611042a341c183820e841c889b6842723ac4f189e9071e27b2087c4af04be043c3c040bb93a602ea0e8c4850a8d071e21c8485034611bc612862f09aa10ba0e0c9bb071e27220dfc419083633ac0e141bd85b61cd20dcc74b00321c9a04ac095100506c64a680191001055e1d8836a801b06fc0e0800d19e105460ab815107b901ae006800500d502160368084835f0ea44b94085803a030c63c8535010900561d48014817b02f43ba41ad8882084467341a18e560c543a8408380da030c041419399a6201a05dc73f13b20e8c4f240a78176029a0bdca4714b20ee452f41679a2e06c401a815882c7062c0e3411b80322522083c94f0936252207ec0191295025600c894e81130064490405d852e2112024c01912a500ee3d58019820e00ec0a08019012a08cc0214019809200640b1404981120254163827d0bae309c00c803b0282041c024835f00ba2322024c259003200ec46d80491a2a232204ac2c700322352044c019058a064a00cc095020e046c00c816704fa175c07e808900760ad40a084a300860b3c086861504fe00c40f584b682cf046c0448b7302ce0064177803b028203f40c78037024a059415a82dd0b41059e07e88588237025401d814105de03f40c7801902ce00dc08d4167858a00646af80fd03ee00ec15a8213035903f60448d1501fa022401d8141020e0b945ea8bfb01d2010c08e810d15720bcc56040fd811200ec0a082ef015f06545fd409598aa022601d8019056a0504083848f015e09f42ea85d70b8a022449f8043021a18541a5803117a6116c2318313009a0252057c48f007600640a08107127a25cc27181290086160444b409586b222aa044c27d0bae309c01d8141020e0176178804280770bbc157822f015e0254044824b18ea04d407e805d04fa174c5de803b05de06bc0b381a101320b3c051408980ba09f42e98bbd01fa2e9c00c888d058e05ec49f83c51286022449b417b891e23220b3cc7502063144125832d035e09c4139819f06f103f604a805d003200ec07e84e1105a351c42d40fd815e00ec11780fd00ba006401d885f10b6059c4f7882c82cf017401d8019105e059c1d3886682c70b1c41c40fd890e217a057c163058a02bc07e805d04fa17642c5801902f624c469f8495125a222c6ac83a7124905ee44583c51259058e16282ef058e123c1fc40fd858a017413e85d3177a02bc5d3891e815f0b1401d884c81130e9c0b3405d80320c4417782c702f608bc6af805d003202bc28e803b020e040c07e8037011204d463a824b035e06840b1821904e6131c13a819f19ca05540a981bd051e1a541ad8287188604420b1c24b035e31d409a810305aa147417782f90b3a29ac13984c7092a067c67281b9037903f6177803b03222c1a057c977045e02242438d5e8113017416382ef02f6123c00c8cfd02ca041c01f83e31a7a225c156897280bb216401dc22f0076022400c805d053a0acc0578d1511190176057816300ba0b3c169817f1a2a1d2202ec16303a202bc00c827d0bae16e41f48cb709c2142421885d31816312c1778a2118da0b1c25d84450a3614641068d15020609640bd805d091e226202ec00b026207ac0e980fd030a304c521805d008e281207ec6330c6203f43a4416383a20bcc0e8822d044e006413e85d70b720fa465b84e10a12174c6058a2118da11141fd851b04fa17542cd8019112a1a24345846d02c6224a0e8c0af026209fc16782d302fe060c04c81d1043603ac49b41d182620a140c140af815e006415982a9111502be0578bd5088e0264162874703a2088417981ac83a303ac49240af8032074405741ad84fa177c2d282c505f20f0424788c6815f00641f484e104fa175c2dc85090bbe1694057818502fe290c1678047058a0be456d81d3111502be057821d058a06b43a3421d85a622320d6c27d0bbe169415340af84da09f42ef85a500320b146a2874681130b1c01d822f051a0224098824b17aa0b9410e4089851a0a2400c81310206002c46a86d10ea60614609808f148602bc4b4801b0112225c0238117035a0c7c5068959043208e41408972851b0a2414684470ea50a3600c84e1060a24ac422896a85130a2468a8d5e85130064456893d01820b744b5828912bd00ee163822f007631545ea82e5026226c4142c24b043b0a14146860880770a6c117803b1612091c10e874900320aae3aa89ef0e7108761778b090402026413e85df0ab2087449f8ba9126d)) (q (ReplayFast.packedGroup 6 0xabc2e5804100b214fc2a085cf09ba104c26783350a3e216a047c001109d018e0f8844880bf04740c68aac80bb0b3c1804057803e06345d8405180022132012c7bb0bae309c2ea85c50ace174c5de816507be04340dd812518562c7c1a5814917a60092027c4630376050c27f8614804b135c0a3812700da00941a74049893612fa012c0250a7e1594298824501fd010e5ed884c807f000439a403180022172003c31909b20eea000c007048e0002015c3b30869001e003803b003200fc02189cf005604844c7402b803200ec02180010062040c38081311612080414e8049016a045c01583f500c500ae00c803b000e00fc021802b137a03f44e240438086006401d802b0766001c01f83df081a17542e280af12a1010e00c803b000200c45848201013200ac1d98007007e0f7c20685df0ab20604465829d02060a0c0278043066e02dc1fa81f305d204c463d84fb00be0a6c624832106ad013e01583b3000e00fc1ef840d0bae16d406f810a80930004021c2d1050500ae018800116120142000c0010091001e000803b00321e8c4a94001807600644a5803100ba00040218057000e1eec2ef85590bae16e42ea85c50ba6302c098803b0032223c478895109c22f6c4908d15126600ac04c8bad030612545d9404380760064003805700fa0ea43dd85d50b360f7c0218921022617dc1fe836e808700c4000803b0032002c003805700fa0ea43dd85df0ab217542cd85d3181604c468a893309ce010c0c182cf194a1482021c03100760264027804280af00ec1464001807600644a58057000e1eec2ea85c50b36174c60585d707be0ed401881310076100c00c8949128e1af4360895112fe13845ed83190636248468a8933011e026404e8183059e31b429283ff0a3217dc0848000811f00ec2ef855901ad015e02e88f1000e030401d80191292251c083894f00ae04ea02ec0190076001c02e82a7081e175c2da810b011e037a07ec07d062a16ea06fc03b0032252c4a889470ba2223a047c37100610176003803b0032251401d80191296253c4a382c3111d013e1068103098e02d2021c019119606044a740078076006435f80068003127c0004007806204b4003804f011e010a027c03b00321d443ae827d1801010e0188c2900760064027876b0ea21d740918042809f00ec0188019148605fc2238099059e03f44a8811b06fe261c02e899c800f00ec0188019027201440038031007600645218065013203f44a48611116a253a003c12d000e041401d801901fa25145e08946800f013c01d803100321d2c1fb8131030a290c0bf8137038a056c15c800701ce037c10b412d807600c400c8139006204b401d813d185206e209ec019007634544a8894512922fa449985d70b720d9209dc3df0c22126c1cd80990e8a0b3c18b40d7803225244a3888f073a01f42fa80d70f3a07ac2d840fd807603f209cc08f0e95012601d8048825b00c401d81390371048e11183b6823700644c5805d134102be00c80ae82230b74140410b803200ec4a240af97b62482029c22b0589014601d82888087044c301403b9a1e00c600c804300a200ec5fc803107d6046a018c031008602ba01dc043007501461758043808600c412780530086014416d82bf049e042c001811d17be06ec1358ab280a3093c021803100a2014e24780930032000c08e810d155a06cc5268053011b0814559405185b60afc531811100860144018824f05b60af400c883d000604744598257021a014c0468c6080eb0e5c55f405180a2010c091807500062fe42eb8c27021605142ea85c50d2e226a03ac0510086048c018800317f217542e286970ead014616f805117aa0afc03a848f029901465ea80990222010c127892d00a2222a091c13d05be13bc14884e5198e143c5f58c3880a301441158476822300c4127874680031274000812d06660f3a021c2db049e0064001811d057e0b9408982c917ee2ab413580531566123c5ef4031852a08ec1278043003207041718213056a042c5fc834d109600c42eb8123134e013462082e90b2204ec0c1845b01d2044445442e38f46010a15ac23b00750a56127808904770b8c02141c191a2010e02182948237175c613823a80872fbc08d824f00320ad45fc85d50b8a2f545fd80b301ca022408581c10086274434b89cc8087010c00c8ccf12a1070600c84ef023a303c1918ac714022b140e0834313690bae127808885cb093c3d3411b82360a5615a8bf90bae309c1f58bef049e0064490823b852a24ca08dcbef012a2fbc15a8bf90ba6161c00c8bd5013202cc13f811b0736211c11d89c6856b00645f787aa85270eb423185b0849f0ad412782e51a2a0a4a172c0191296043413d888e80b717f402d42dd97820c541d08c03065e0cc4084836d09ae13641b142b58076093e16d824f1a460ad2127c2db056a12342e182bf049e053410d8005176903ae5438a790a022a22015c07d07520fa4075802b01ad0b161d48a1684ff12e413f428187c216da109c7b7050102ee05d821282af03040ab4083803a020a161c22b06a1094e00f8252851f0064147414397f2175c61385b50b7217542e285d307d6100c1d68463187e050c15742b585860b1468a893f17de2fe42eb8c2707d60ad2162c7b105870b745f782c317f2175c6138d15000631fc08687490bde) (ReplayFast.packedGroup 6 0x1c1ef802502ca24bc08985f712c5001e278800307be338c01f809d0056000c1ef840f007e003c2788ce30bae16e40208007120217ac44e40079286006c1d9800307be103c2ea85d90b16175c2dc85c504b2006427086b90d6e24dc00382cb0b2a223426984650932125c69a85028057006c001803f001e13c467183df00f60584084802b0136027c050840f0bbe15641d9822501ba05942ea85670122008c2ec858b0b36175c1da84030082014c480812b09c61b8c3728965079e14cc12484b100c1014e49b86b90d6e087c258805a80930a8453c403f8002216c000800307be103c0078ce30bae16e442e8049011d00c602680528053118c08840258062003e007800106e2015a007c0250006006c01f825909e203040008d0300b212b4007811f01720cb4014405f89d21a82014c259015e2e74213802880b3000c02c803e804b000c00d8025007d00a601486a0807f00fc05484f10006023402f8003003604142f780a909fa0f7c00c840f17ee05842ea807b00f2171416583bd0b2610dc2ba85a90bfe065c0d584dd075e13445c5826f167d017e01f80a909e2000c1ef80d700e900fe000801b018202a400180b70bde017c000801b0182063427880030a1e0c1c031843909060c044ed82cf05820f1c01f816b0f8e28541c440b78002006c060818d00060414031810e8153000400d80a90006213405b80d787ee13c455e850f033209e42b0844f02be33a418489908153006c0608003000206340548063016f04142f78854815f044c5fb83971a650096089825901820092054c0010f12043402f403f82ca0f7c092803f17c502361ef80759a06017201fc03f08fd018e13c8221060d018622e85ae809317ac416403f821a15b42b78567184e0e12011c5d7184e17542b385d3177a05940868125185610ac58f401b8006008c00d804902421d5a00dc03f0046006c001800100c2044c5fb839704c2017c68186a1157e2abc5c4406197da0f7c3af89010eb622ec027cd0303190126011801b0e8d00fe001801b0002008c39b81130c5218ac01283f7037a14444dc802999b63092012c00100bd008e00f802300060f7c01f802500520484164839711a613c4024804f1202265448e404f932a23ca024c7c112021f62014c0290036009400187bb0bae16e41ef892d123e17ac4454029803600fc4974025807e000c011802502420b241cb88d30f66058c46c4025807e000c011801b07be00940c581630786059c014816108fa24bc2df8ad1040a231a014c2d903160f0c09a8003020a0564030815d00520a446668419064e05b40bd4025807e000c00d825f0f4e24b401180030f76175c61383df024a051c2e98bbd1856049c46985d50b8a0ef41858bf702c213c42ec858b00360ed42018063009e0adc27f8501004a0d3c2e584150dd61514186839b0091018e00d892e807f006c001803f02262fdc1cb826b04c223bc0c58af9159a117c553403f807e2fb4001802300360f7c02ec0a9126100fe001802300360f7c16c830105fe062c11a8b63023a06cc12f808d02c1008e00d802300a2000c089800117ee136c42e4023803e006c0008023132a21341648838804700fc5f684fd0036000c000805d0046219202ec01b023a000c02cc11300e9008e00087890046218201fc01b0006000466f88bb046a2d8c077818b036604741648789021a0234526401b89e2000c01f801f003501064be89011281006e020801b0556006c031404180821d5c00dc01b008202bc0c5800300b21eec2e98bbd02ca017467184f11285017602e8c6a815f010400d8ce3000601643dd85d7184e02bc49f812b016e31fc27887d6816f230c05b87d4815f000c3dd85d7184e02bc06b89ef18fe1e5206bc0af19c6000c3dd85d7184e13c416387c2815f01640018ce3015e04ac3d9889b016f0a7c25040af89e226ca02cc00110b602bc081818b0546035c00183df000200c442784e309e21a1434388370bd60a843078293184221d402c812f067102be06b8001015e13c444140af8006000405b80af09e227bc41b40af800202ba05bc00110d61e2c05b882e81af000c000842901ae03ec44140d7800203ec41b88850f2602de0868bd2816b0b643048c190412337a00dc0410006338c05a80b702061eec1ef8901127e002c4a0819903160a8c2ec858b111a119406b821901be04cc00d8cf502e624e206fc93f12822234232893508fa067206bc7bb0ba60f7c480893f03162ef40b282fd059e148c0bb8495093602641c48938816f338c00183df120224fc12c83df1202250435b86b90f5200942708142816b01046718001109e216c42e882d09ce0a8423285b1074e2152057c83516c21e42020c00300822fb401fc75907be00fc480806399c61d22020c01f000601045f68759007e0f7c3dd806312021d22020c0410006094c3dd806302ca2fb4057894311be0b3c11b82be815f0f7c3dd80630ba62ef448087a90a1e238421c831d059e1182051c2cf11be250a04ec93f120225ea031c1990ba62ef45f6824b05b232e430484ef0576028c1398a9501320fbc09f832d0386108403185468083094c02040598816103443a839b19ea21ea020ccdd17da13f412c800300021e1c427885f00472fe42ea85c50696175c613810d07be04a40a3802304f606ec21b85d318160ed4000840309ce))) (q (q (ReplayFast.packedGroup 6 0x22c0284063944e07fc4fd4003813a003c5e18441036a00d4002821500a2000c0a68062813b003c5e18441036a00d410a80510006027c04e82fb057d027e007844103a102760bd81ff15ca2a8c1dc8aea8017002c0e3409b801612d2049c00b184902460058990811f002c217405780ae023c0f181e51465023e62e8b3a811b003c5938050811321b400c87dc810f0cf423c40638232018c0fd807d95120a2c53f406396de2adc1dc8b6880b3018c05f81d500b101ee007805115ae07f4576401d98ee007444b407980f601e403e8395073a27a203ec21d00f71de403d839b073e1dca03dc7790ee20ecc4f2407993da02f41d489e680eb006433a405d80ba006432f405d80ba1afa038c1a3033e34c43e4805080bb1ac40d1819f034a0174131825b1669018604487f280bf001c3f9405d801e014459d81fd16cd016e247805080a70fbc13c405191aa1fb400c80071195013e4e18019104901261cd83a712b50106117888e807f069c51c403b93f629a40f28a86803b338c00e800f0365007662f803b003e00fc45d818b000e047413487e5003a1e0a01fc03b003e30ea01dcce30076337c45d8041031900ee01d80071176337c3f987e3001e06cc39384cb05ea00fc1d487f080830b645ea853b057d00fe0d48b3b168609940f68a9e8077003c41d402995de07ac505402580f605e200ec80910160c0c40640159592246a007c015003e003a00ac00f046a337c00780150e1e06244ca804f005213c418480030092096428784f30922122c57e805b12ee101c3d7801d110220cc43b803b10e50076027810d076a003c11a801505fe0b3c27e80c103ee0bbc0b2883f069200942b682cb007e17142c98597003a0d2c2ff854b086e13742678041080201c40434049809e003c3878189046a0bfc00182cf132a00a43d7885904a222fc452829f1305005602980b5005225d4014804f00920054001805d009213c401480511279017642c87af0956225a029c00f046a337c01489750052012442c8029002a24ac01484f10092013c49e829700a214e43d7404f900200a6003800f046a337c0278049002a00a2027c4f1100d0126596800e808317142b38b1f0b4e0d2a01fc16511f220fa01dc3a308ce16ca014c7810fb61d943fa402580a620fa00ac995001d004600a8024801f003c66f82d91651003e247803b17da003c0148199008200ec00781870022017a014c00f008200ec5f68029001e061c5c682cf007e01e442c403f800600fc400893d125611ac4af403f800e00fc02e88068053003c01481410083063403082db165100a6007802902e2061c047402980760104014807d011d010601d804f001d00a601d8bed0ea20104014872919961cba01dc03b05b22ca466f803b80ea012449e803b0fe90126024808c80eb0124007818d00ea25d401d880480eb024403a8093091e25cc2b188968127123c048800f0092063401d8075100600ec2b187e280eb003c024818d00ea1d4a048c00f009206343d7803b0f01023e390872500761c7a046c18d001d0126024808d001e061c42c408d809224f40248975011a13c4024848f001e000c0c3805112e60f8c0b2812b02ea15bc2dc85eb112d02364008049800e003c02481870fb5012600384f10fea0124402400f860e0c041268bc9001d01f6315862900bd003e0078079800e1f6a03ac03b0e4d003e03a84f1001e0c041838079049a000c00383df160e24041cb87f50e821fca03cc301060e34ac1268003000e1eec41585d90766077a03ac301060e0934003872680831ccc003877e801f22ec2788d2b001e25e4695893f12e6240c4bd400f801e01d427880411282201403c82d712f901e60b28c6b177a174c2528974808301e403e8041000e24f2020c17109c60a84020824d00a22bfa03ec22b15de0a8457883b3075626b203cc7f510860a84020880080eb13c43a487530eae240c3ac4015802a055c4f183a513d1018e5a98a2303c22c92030c62d031a0c1a02ec8a70fe9016e27683f30a2901660e48a1880af2d0c5c981e11479014e092856f184e0a1a028c97705ae2162024c903100d010e0eb8ad880830fa4232890d0b1d00fe1d483b3104d00c65ab81d9172d00ae1c3838906762f5a014c0070ea500961e68752804728fc51a83b91401006e46080070fd50046008832c801f11ec18340078046000c1ef801b081e17542e2800f09e200a45ed893100060f7c00d840f0baa17140078007004600940148bdb0bbe15642e980c118de247c49282d9075201f466f8d230432024c0d9888b01ba29e40f08a688053258c4d7892e804b008c00183df0036103c2ea85c5001e0004021800110c626bc43c40238006001c6718029004a059427880230146348a011c02919c6006c27880230182236c049807b1286012444e402999c6000c1ef801b081e174c00380c1004a31bc49b83a900fa2a142478092804b001c671802300360004427848f10aa01f40608093009220b2011c00f09e225f4671800307be103c2e9800f004a31bc4a0400789e2000c1ef840f0baa1714003800f004625e45ed892c8047006c00183df081e17542b38007005600fc0b280910b8a2f6c02e80230bbe15642eb85b50b361abc3d386b3026a249403e85f7005204144918bb90062222a01fc3df081e17542e28bdb00a100ae001801b001e) (ReplayFast.packedGroup 6 0x2df40b18bcd164e14ec09082b900f1006e1c0800d0036000c0038049002a329c61980b701be039c21f8358803704745be8bcd0a7600fa00ac11b01760e8c027400d801a01dc101802b021e2e0401c81ad088212141038bdf0a762e5451c80b701722d5c0018a9d00622e641ac802500350036542800d023632745ca8073011e02fc10781ad00f628e2006ca85001a08541c0400d96fa000c076803306b2083c21c89db011d002e02d800d16fa331c02d800b0701003602d800307020854005c09701b21224246819f0126002c28683f7181e1234244805b01ae0374173801500d60034096401f87ea046a00ac43908de024c046400988a211341c54005800e00dc03f4003803e005400c8003000a030400480210ce21994013865a804305a400fc0150006030400f807500320864663811f051e009c02e8818803f00141388015800a04dc00f8014801300240b4401f82c205a200ac0030042007c00a402180060014099809d002e055c0ac808102ce2c2c0778a7a803f059c09740158256005c0b28175177a174c663811f07a201d2001c041000a02742658003002a2e1410d81ad06b2046c01080ff02b6048a00ac4cb008200540788056802b027400284cb00062f3406e84c901d602f402080f3002a01ac170811f006e02940a240158c32019408f811b08d2042a001c4cb09920274077800301c60854039810d02ee04240688bad068e046a002c005008203bc07880e9013a132c00a821b17aa003400f803a802b132c04e800501e203bc00a8b8506b2046c067810f068e018a010c11f08d2033a00ac09d01f6001604e816b0992132c0108005002a000c071817780820344086817703ca04220bbca8b15a60ddc0644015800a05ac00a809c800b05ac04e80bd00e600120b5c215013a05ac0738b85099614ec1ac811b198e010408f8469021105ae0d680f2800b03cc07380ed099602740be83d507b204c45e680dd000a01ac1aa8459065104a607a80bd012d03263fe80190251026e064801902d50126024809a829b22840db815e8293311c6344147866e046a081c1030292051c1d9814c828b051400c87de81a70b3c297811e818f209c00c814c818b073406280c701a62a5a062c0c5153901f613a813c8007000c03e407f800601fa083c003020d05ce00182a88207000c081404f8006013a065c003019505ae001827e82cf000c6684163800606420b0c0030d7d027e001809e82bb000c120415b8006063a0acc0031351055e001899e829b000c4e241498006270a0a3c0030ec50516001886e8287000c4d0413f8006208209ec003128d04ee001894c8273000c3d5413780062142099c00305d904be0018952825b077402040eb817a0e22008c01101d504a60018948824f019408d412583aa079c5a54123962a2c4c1a08b0e823f08fc08f4037800600da090c003062d047e0018950803b000c00e411d800606e208dc2270006251208cc0030329010600180408113000c0444113800633b2088c003126502ee0018537074e0eb405d4075800606c202ec00305aa0be430b836102560ab200bc0030fed002600181a50012005c0cf805d00ea33e413b410f96d607fc54240fb81de2f3203ac0750e05033e5b681ff150d02fe5c081f916d502ee00c8822813725a41c9895e811f2cfc0fe8b6a80f3097403c4085875606ba00ec01d0fc501f6076809e8047046401180cf00f9006e00d8084803f081400f408d89aa023a044c94d00021fda03fc2a9074e022203dc345172d00fe54880c714c100ae59f82051509007e5a18b2503b2286200ec80304521fda008c20303b5003e1d383b30e59000e008807b001e000c5e6401b80fe0682008c1110022061c007800301ba29cc087401180060044088801b031a12140d1807b001e00ac26484cb05f614ac04d801f150e29ec5348a7903c6007200fc01f0e6100ae03d808c8023006c03d8bdf011a121400784f1149e10e45ef80bf00f614ec66d801f0e622f5c0088a84803f03ac1028b3b168a14045a1401b890a044403d800f007e110421c843f01f6006c278801f011a14ec07880eb00560d6410280bb167d03ee2428cdb007f003c00f8a4e8037007c2788111087e10e4220807b001e023429d80f101f60d6401580bb007e006a088c1110602000c15c826700f10446007807b1052298203dc21500e6003c0fa800f16fa03bc03d410f84f209a402f407984e6017a008c079175a0042086cae703fa2b3a085cad1040a2972050c441006a0282084c77715d229740fe821515a1036606e800511c9034650381fd1405018616980d880bf24ac02f8060819703443fb40c98326001a04ac0951472032406589fe81a300641198806812b0254068410781ce0902064c107019228e2083c0c904d903562bb88fa819b25743a883a9072a27aa065c0cd018e27e204ac0cb0129034640e80d501a1040e0818767075625ca081c3a9074e1da207fc4cb0c3103f600c881881870b3400c82ca812b032440e80c314e101462628a1b0819001e4018095000e25ca007c00f00a103ee0fb81be801b07dc00640df83ee307a06ec1f70299035e0fb8546817f07dc1f340bd83ee1e7a05cc1f70b0502de0fb8492816b07dc67440af83ee233a048c09100a102a610880508147082c02840a183ee06d204fc1f70479027611c80508117)) (q (ReplayFast.packedGroup 6 0x2a007ca81146e2a6c01e805d00da029a004c07d005600140518172800b01f40208005016602b45cb8005001e10e4004400f80fa001401380150166022c5894005804e00540208147000a00cc027803b013e003c2bd806300720162002c14702e2047c0028067003a013a002c005162500760a38015004e0214045809300610056010801d028e010400a802702e201a400f803f0052013c21d808d0063010c052402180fa005c02080b7004e0054006807902e201a401b83f7028e0244050401b80622e0200ac07d004e05c400d801500820004022814700de00840338057178a00d40038074808b01f401bc0b31701005603e801500de02cc4df8040806b2cbc51581cb1695006e01c807d004e05c400d8036804301bc04a401d8082011400e401b804e05c40ad801b028e00fa00dc0210036010400ec07d002e02cc05b80ad16fd006e013843d003601ac004c009010d006e03e80b302e2056c013801b0082011400080af00390086038802702e200d4023804b02b6054c0a78155003601cc04080ab0202045402f8041029a000405680208097011c013817100ce01bc031404780fa009c0b88037812a2c4c059806e80630bdc5c8401d811601ac023801d16e900be060807c8057001c5894027802e004e05c802700262de2013c041004e116c04180970566047c14c85ab09de016a013c083012e0104159811f07ee0a9402f8299013a04c403a80b10172012c0268153004e014c0a8802b00262dfa015c02f006d009e05883d709de13ac01380310182177c2ec85590b16036c0548099092a02d41c5802a8097020c04b80410566047c1fb82a500be02740988075016202e40af81170082030c02a80a107ae004c02540c3802628aa028c3e900a1020e0208013005100be041802e8017002c0174087810e00ba008c011005d0116022802e8027004c0174005800a00ba024c049005d01fe03f802e8003000401740c18ae200ba028c051005d010e021802e8127024c01740bf8d5200ba044c089005d02f660e802e8177119401740b9845a00ba05bc229005d02d624d802e81670e8c01740b1876600ba056c467005d02a6261802e814723a40be406f812201ba04dcc5500b5012e0258124810712e4041400b8972002a043c4b9010d004625c8010800b12e4002400189720002049c4b906f5022625c8d388107113c043406f80d2010201fc01f012200fa034c15b0051019e00f815a803b0494515400180020072032c00101950176000808280b700043fa402d80021e02012c001100d008e00087da802f000400b4021970609845b84019856e0102009c4b90135000600c813d003204ec0008007874e00ba000c0411626009402680190276022420885d50b8a159c09b81650806000409c801307be00b400f802102de2fdc1de83670cde133c02d800700ba30bc088890111be27bc011405d8032004c5fb84110baa17141ef83bd086e04dc00f85d3041a053c02e805f0a52047c2fc812f18de044430c8255007601a202ec0190026003412c805d09ba145c2cc80c280bb0f7c20885d3177a006409b816513de1194088805103ce245412588cc804300640098137020a30bc0888021005f016c003402d882217542cd8bc1062a05b41b94025803204ec04484110bbe1564012809d058a086401440259472006409d8089000204e40098b130122044c0178bc1062a02b2010c3df003227bc480811f19f204ba000c14100ea0004001c15b0005002e22680868007000c589800b000e009403a4003805a00840038003162601f41d4805d003204ea02ec13f0082319c08f4021823e008400684b91626012402e8b17097a2bdc5e780450152051c020838b020e2f1a02ec4b908722f2a022c4b900b900860108b14808712e45e5402d808200a61218029197a00b45e28028805b0fb40494029920a010c0148af315de07b45048045199200b4577828501aa047a014c1e9120a010c580802900ca085452b820301462b8c03780451602120458184bb033615f42bf81ef0461010e02181cf1602074c56d404395e6010c5774065920a00b4022806700ca007c66481350865018e0a3803e809f013c1be8056805f00bc03140af87ee30ba056c16d14f902960a3838a8143015c5fa803e813f051c1c3406581820192033c0c100cd02760608162813703040ae40978182046204ac0f90239024e07b811c8123049c08e408f81de0472046c0e10239022e074811c810b03c408e40818162047203dc0b3023901e6045811c80ef061408e4073815a0472035c0e50239003e073811c8007000c08e4005800a003a034c00d0121016e006805a80cb0cf40344063867a0c9202ec33d08f9015e1ae811a809f0d5408d403f86ae046a01dc471023500de1a9811a80670fcc08d403182ae0064407402b82860064408402781fa0562012c3a700f9008e069812e80431194020401b812a005607a811c8023026c003400f823a040c0428019009e003c063400d80360034008811d16fa005408d809f023a00e404b8bdf0042133465380b50142008c0664021812e02bc0624015875e0e940274011803611040068021002a025c5ef800b023e009405a8010804b11040948015800602dc0038049194e0052010c2150037003400d8021004a03bc1c04025979a2c9c29d8003000e012461980148043) (q (ReplayFast.packedGroup 3 0x440034003800a000a003cbd5019202640074001801a000408f80190082022405d8b92800314bc167800d008200040058075000e0052006c02d000b0014011802700ee04c40be8c1500f6004405e8b16800b001403a8049001a047c020800101760142006c00d005e174c0b8802500ca0044291400d813614bc167802f0bbe16940068040802b052400b401380c2005a007c14b00f9003605f801680170ac400b4009816e005a003c00700f9001600b801300fa001405980090036005a002c09f000a01ec0114009801201ec045800500fe2c4a004c09f00fa00240478085001a01040028375016602b41c4800f0872) (ReplayFast.packedGroup 1 0x20800d00060004004800b00ea009400683eb0026016a001c00317aa01d4000802700f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18867 : (runProg 6 (evenMask 217) (s18867,get4 s18867 0) p18867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h84 h87 h92 h93 h104 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u110 := (R (R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126) u128 128)
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u126 (R u110 (R u109 Z2358 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2361 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2363 109) 110) 126)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s18867 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1106 30),(R (R Z6763 u64 64) u128 128),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R (R u45 Z2312 45) u46 46),Z3849⟩,⟨⟨Z267,(R Z5303 u112 112),Z267,Z267⟩,⟨Z1385,(R Z7022 u104 104),Z1385,Z1385⟩,(R u49 Z2694 49),(R Z4232 u106 106)⟩,⟨⟨(R u65 Z440 65),(R (R Z5483 u102 102) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z7357 u16 16) u92 92),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,Z3067,Z4576⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z5592 u106 106),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z2020,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2020,Z2020⟩,Z3547,(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5152 u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1215,Z6803,Z1215,Z1215⟩,(R u113 Z2511 113),(R Z3910 u84 84)⟩,⟨⟨Z309,(R Z5343 u84 84),Z309,Z309⟩,⟨Z1422,(R Z7174 u16 16),Z1422,Z1422⟩,Z2815,Z4324⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z5511 u23 23) u87 87),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1773,Z7406,Z1773,Z1773⟩,(R Z3234 u64 64),Z4734⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5665,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2060,Z3616,(R Z4960 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5214 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1252 u84 84) u87 87),Z6889,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,(R u118 (R u113 Z2555 113) 118),(R Z4032 u112 112)⟩,⟨⟨Z353,(R (R Z5409 u84 84) u112 112),Z353,Z353⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R Z7271 u64 64) u128 128),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,(R (R Z2862 u54 54) u64 64),(R (R Z4383 u23 23) u87 87)⟩,⟨⟨Z565,(R (R Z5529 u23 23) u87 87),Z565,Z565⟩,⟨Z1849,Z7480,Z1849,Z1849⟩,Z3352,Z4809⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5762 u102 102) u106 106),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u43 Z2212 43),Z3707,Z4999⟩⟩,⟨⟨⟨Z178,Z5235,Z178,Z178⟩,⟨(R u30 Z1314 30),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u30 Z1314 30),(R u30 Z1314 30)⟩,Z2642,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z381,Z5439,Z381,Z381⟩,⟨Z1605,(R Z7320 u16 16),Z1605,Z1605⟩,(R u43 Z3005 43),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5562 u23 23) u87 87) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u45 Z1892 45),Z7573,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3434,Z4859⟩,⟨⟨Z1003,(R Z5806 u106 106),Z1003,Z1003⟩,(R u43 Z2244 43),Z3765,(R (R Z5068 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5123 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1125 118),(R Z6767 u16 16),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u45 (R u43 Z2395 43) 45),Z3860⟩,⟨⟨Z276,(R Z5324 u84 84),Z276,Z276⟩,⟨(R Z1407 u92 92),(R (R (R Z7036 u64 64) u122 122) u128 128),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u126 (R u118 Z2762 118) 126),(R (R (R Z4257 u23 23) u84 84) u87 87)⟩,⟨⟨Z466,(R Z5489 u112 112),Z466,Z466⟩,⟨Z1678,(R Z7372 u16 16),Z1678,Z1678⟩,(R Z3077 u64 64),(R Z4600 u106 106)⟩,⟨⟨Z811,(R Z5609 u102 102),Z811,Z811⟩,⟨(R (R (R Z2046 u101 101) u104 104) u111 111),(R (R (R Z7696 u64 64) u92 92) u128 128),(R (R (R Z2046 u101 101) u104 104) u111 111),(R (R (R Z2046 u101 101) u104 104) u111 111)⟩,Z3561,Z4924⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5169 u78 78) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1219,(R Z6819 u92 92),Z1219,Z1219⟩,(R u113 Z2516 113),Z3982⟩,⟨⟨(R Z326 u23 23),(R Z5353 u84 84),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1426,(R Z7185 u16 16),Z1426,Z1426⟩,Z2827,(R Z4348 u106 106)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5515 u23 23) u87 87) u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1782 u102 102) u106 106),Z7418,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z4756 u78 78)⟩,⟨⟨Z894,Z5671,Z894,Z894⟩,Z2064,Z3635,(R (R Z4967 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5219,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1280 u29 29),Z6902,(R Z1280 u29 29),(R Z1280 u29 29)⟩,(R u49 Z2588 49),Z4062⟩,⟨⟨Z359,(R (R Z5419 u23 23) u87 87),Z359,Z359⟩,⟨(R u30 Z1536 30),(R Z7294 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R u118 Z2870 118),(R (R (R Z4392 u23 23) u87 87) u102 102)⟩,⟨⟨(R Z588 u16 16),(R (R Z5544 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1858,(R Z7502 u92 92),Z1858,Z1858⟩,Z3375,(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z991,(R Z5769 u112 112),Z991,Z991⟩,(R u43 Z2222 43),Z3715,(R (R Z5042 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5252 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1324 30),(R (R Z6945 u64 64) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,Z2648,(R Z4152 u78 78)⟩,⟨⟨Z387,(R Z5446 u102 102),Z387,Z387⟩,⟨(R u93 Z1614 93),(R Z7327 u16 16),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u107 Z3028 107),Z4432⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1956,(R (R Z7617 u64 64) u128 128),Z1956,Z1956⟩,Z3454,Z4864⟩,⟨⟨Z1007,(R (R Z5828 u102 102) u112 112),Z1007,Z1007⟩,(R u43 Z2248 43),Z3773,(R (R Z5078 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5131 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1134 118),Z6780,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3866⟩,⟨⟨(R Z296 u102 102),(R (R (R Z5331 u23 23) u84 84) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1411 u92 92),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u126 (R u118 Z2778 118) 126),(R (R Z4284 u84 84) u102 102)⟩,⟨⟨Z477,(R Z5498 u106 106),Z477,Z477⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7383 u16 16) u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R Z4628 u102 102) u106 106)⟩,⟨⟨(R (R Z827 u78 78) u112 112),Z5614,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z2051,(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),Z2051,Z2051⟩,Z3599,Z4934⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5202 u84 84) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1225 u23 23),(R Z6843 u92 92),(R Z1225 u23 23),(R Z1225 u23 23)⟩,(R u49 Z2524 49),(R (R Z3993 u23 23) u87 87)⟩,⟨⟨Z333,(R Z5362 u84 84),Z333,Z333⟩,⟨Z1430,(R Z7200 u122 122),Z1430,Z1430⟩,(R Z2836 u87 87),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨(R u107 Z545 107),(R (R Z5520 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u43 Z1793 43),Z7429,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z3317,(R Z4765 u78 78)⟩,⟨⟨(R Z930 u84 84),(R Z5701 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2068,Z3651,(R (R Z4975 u23 23) u87 87)⟩⟩,⟨⟨⟨Z158,(R (R Z5225 u23 23) u87 87),Z158,Z158⟩,⟨(R u93 Z1287 93),(R Z6918 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2604 113),Z4084⟩,⟨⟨Z366,(R (R Z5424 u23 23) u87 87),Z366,Z366⟩,⟨Z1578,(R Z7302 u16 16),Z1578,Z1578⟩,(R u49 Z2902 49),(R (R (R Z4402 u23 23) u87 87) u112 112)⟩,⟨⟨Z596,(R (R Z5548 u23 23) u87 87),Z596,Z596⟩,⟨Z1863,(R Z7526 u92 92),Z1863,Z1863⟩,Z3392,(R (R (R Z4820 u23 23) u87 87) u106 106)⟩,⟨⟨Z995,Z5787,Z995,Z995⟩,(R u107 Z2228 107),Z3756,(R Z5047 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5272 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z6976 u104 104),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2662,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z396,Z5450,Z396,Z396⟩,⟨(R u30 Z1626 30),(R (R Z7337 u16 16) u104 104),(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u107 Z3037 107),Z4480⟩,⟨⟨Z724,(R (R (R Z5576 u23 23) u87 87) u106 106),Z724,Z724⟩,⟨(R (R Z1968 u46 46) u54 54),Z7638,(R (R Z1968 u46 46) u54 54),(R (R Z1968 u46 46) u54 54)⟩,Z3465,(R Z4876 u102 102)⟩,⟨⟨(R u93 Z1076 93),(R Z5857 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u43 Z2252 43),Z3823,(R (R Z5094 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5137 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,(R (R Z6792 u64 64) u128 128),Z1201,Z1201⟩,(R u113 Z2506 113),Z3881⟩,⟨⟨Z300,(R (R (R Z5336 u23 23) u84 84) u87 87),Z300,Z300⟩,⟨Z1418,(R Z7152 u104 104),Z1418,Z1418⟩,Z2792,(R Z4299 u84 84)⟩,⟨⟨(R Z506 u78 78),Z5503,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1748,Z7398,Z1748,Z1748⟩,(R u45 Z3117 45),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5640 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2055,(R (R (R Z7841 u64 64) u104 104) u128 128),Z2055,Z2055⟩,Z3604,(R (R Z4946 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5208 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1243,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1243,Z1243⟩,(R u118 (R u113 Z2549 113) 118),Z4004⟩,⟨⟨(R Z347 u87 87),(R Z5378 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1503 93),(R (R Z7237 u64 64) u128 128),(R u93 Z1503 93),(R u93 Z1503 93)⟩,Z2840,(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R u107 Z554 107),(R (R Z5525 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1819 107),(R (R Z7451 u92 92) u122 122),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z3325,(R (R (R Z4785 u23 23) u84 84) u87 87)⟩,⟨⟨Z934,(R Z5755 u106 106),Z934,Z934⟩,Z2175,Z3672,Z4981⟩⟩,⟨⟨⟨Z164,(R (R (R Z5230 u23 23) u87 87) u112 112),Z164,Z164⟩,⟨Z1307,(R Z6925 u16 16),Z1307,Z1307⟩,(R u113 Z2617 113),Z4120⟩,⟨⟨(R Z377 u16 16),(R (R Z5428 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1599 93),(R Z7308 u16 16),(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2960,(R (R Z4406 u23 23) u87 87)⟩,⟨⟨(R Z612 u92 92),(R (R (R Z5554 u23 23) u87 87) u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1886 u104 104),Z7558,(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z3399,(R (R Z4825 u23 23) u87 87)⟩,⟨⟨Z999,(R Z5797 u112 112),Z999,Z999⟩,(R u107 Z2239 107),Z3761,Z5055⟩⟩,⟨⟨⟨Z258,(R Z5289 u102 102),Z258,Z258⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z7000 u64 64) u92 92) u128 128),(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,(R Z2677 u84 84),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z405 u104 104),(R Z5476 u112 112),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7343 u16 16) u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u107 Z3045 107),Z4556⟩,⟨⟨(R Z749 u16 16),(R (R Z5581 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2012,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2012,Z2012⟩,Z3500,(R Z4884 u112 112)⟩,⟨⟨(R u30 Z1097 30),Z6719,(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u45 Z2307 45),Z3831,(R (R (R Z5106 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1109 30),(R Z6764 u16 16),(R u30 Z1109 30),(R u30 Z1109 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3854⟩,⟨⟨Z268,Z5309,Z268,Z268⟩,⟨Z1398,(R Z7024 u104 104),Z1398,Z1398⟩,(R u118 (R u113 Z2708 113) 118),Z4240⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z5484 u102 102),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z7359 u16 16) u92 92),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R Z3073 u64 64),Z4578⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z5593 u112 112),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z2021,(R Z7680 u122 122),Z2021,Z2021⟩,Z3553,(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5157 u78 78) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1216,(R (R Z6805 u64 64) u128 128),Z1216,Z1216⟩,(R u113 Z2512 113),(R (R Z3918 u23 23) u87 87)⟩,⟨⟨Z315,(R (R Z5346 u84 84) u106 106),Z315,Z315⟩,⟨Z1423,(R Z7175 u16 16),Z1423,Z1423⟩,Z2818,(R Z4338 u102 102)⟩,⟨⟨Z512,(R (R Z5512 u23 23) u87 87),Z512,Z512⟩,⟨(R (R Z1778 u102 102) u106 106),Z7408,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,(R Z3235 u64 64),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5666 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2061,Z3618,(R Z4961 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5215,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R Z6895 u104 104),Z1254,Z1254⟩,(R u113 Z2558 113),Z4036⟩,⟨⟨Z354,(R Z5412 u84 84),Z354,Z354⟩,⟨(R (R u93 (R Z1518 u77 77) 93) u125 125),(R Z7272 u104 104),(R (R u93 (R Z1518 u77 77) 93) u125 125),(R (R u93 (R Z1518 u77 77) 93) u125 125)⟩,(R Z2865 u64 64),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨Z573,(R (R Z5531 u23 23) u87 87),Z573,Z573⟩,⟨Z1850,(R (R Z7482 u64 64) u128 128),Z1850,Z1850⟩,Z3357,Z4810⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5763 u102 102) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2213 43),Z3708,Z5001⟩⟩,⟨⟨⟨Z182,Z5244,Z182,Z182⟩,⟨(R u30 Z1318 30),Z6933,(R u30 Z1318 30),(R u30 Z1318 30)⟩,Z2645,(R Z4140 u78 78)⟩,⟨⟨Z382,Z5440,Z382,Z382⟩,⟨Z1608,(R (R Z7322 u16 16) u92 92),Z1608,Z1608⟩,(R u43 Z3009 43),(R (R Z4417 u23 23) u87 87)⟩,⟨⟨(R Z617 u92 92),(R (R (R Z5563 u23 23) u87 87) u102 102),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u45 Z1898 45),(R Z7576 u122 122),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z3437,(R Z4860 u102 102)⟩,⟨⟨Z1004,(R Z5807 u112 112),Z1004,Z1004⟩,(R u43 Z2245 43),Z3767,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5124 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1128 118),(R (R Z6769 u16 16) u92 92),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R (R Z2456 u46 46) u64 64),Z3861⟩,⟨⟨Z285,(R (R (R Z5327 u23 23) u84 84) u87 87),Z285,Z285⟩,⟨(R Z1408 u92 92),(R Z7053 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u126 (R u118 Z2769 118) 126),(R (R (R Z4259 u23 23) u84 84) u87 87)⟩,⟨⟨Z471,(R (R Z5494 u106 106) u112 112),Z471,Z471⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z3078 u64 64),(R Z4604 u112 112)⟩,⟨⟨Z820,Z5610,Z820,Z820⟩,⟨(R (R Z2047 u104 104) u111 111),(R (R (R Z7722 u64 64) u104 104) u128 128),(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,Z3572,Z4925⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5189 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1220,(R Z6823 u104 104),Z1220,Z1220⟩,(R u113 Z2517 113),Z3984⟩,⟨⟨Z328,(R Z5354 u84 84),Z328,Z328⟩,⟨Z1427,(R (R Z7186 u16 16) u122 122),Z1427,Z1427⟩,Z2830,(R Z4350 u112 112)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1784,(R (R Z7422 u64 64) u128 128),Z1784,Z1784⟩,(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z4759 u78 78)⟩,⟨⟨Z908,(R Z5674 u106 106),Z908,Z908⟩,Z2065,Z3641,(R (R Z4969 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5221,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),Z6905,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2591 49),(R (R Z4065 u23 23) u87 87)⟩,⟨⟨Z360,(R (R Z5421 u23 23) u87 87),Z360,Z360⟩,⟨(R (R u30 (R Z1541 u29 29) 30) u62 62),(R Z7295 u16 16),(R (R u30 (R Z1541 u29 29) 30) u62 62),(R (R u30 (R Z1541 u29 29) 30) u62 62)⟩,(R u118 Z2879 118),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5545 u23 23) u87 87) u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1859,(R Z7506 u104 104),Z1859,Z1859⟩,Z3378,(R (R Z4816 u23 23) u87 87)⟩,⟨⟨Z992,(R (R Z5774 u106 106) u112 112),Z992,Z992⟩,(R u43 Z2223 43),Z3716,(R Z5043 u106 106)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5255,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1325 30),Z6959,(R u30 Z1325 30),(R u30 Z1325 30)⟩,Z2650,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨Z390,Z5447,Z390,Z390⟩,⟨Z1617,(R (R Z7330 u16 16) u122 122),Z1617,Z1617⟩,(R u107 Z3031 107),Z4465⟩,⟨⟨(R u45 Z631 45),(R (R (R (R Z5572 u23 23) u87 87) u106 106) u112 112),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1964 u46 46) u54 54),(R (R (R Z7622 u64 64) u104 104) u128 128),(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,Z3460,Z4865⟩,⟨⟨Z1008,(R (R Z5838 u106 106) u112 112),Z1008,Z1008⟩,(R u43 Z2249 43),Z3774,(R (R Z5085 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5132 u78 78) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1137 118),Z6781,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u49 Z2496 49),Z3868⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R (R Z5332 u23 23) u84 84) u87 87) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1414,Z7069,Z1414,Z1414⟩,(R u118 (R Z2783 u102 102) 118),(R (R Z4292 u84 84) u106 106)⟩,⟨⟨Z478,(R Z5499 u112 112),Z478,Z478⟩,⟨Z1731,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z1731,Z1731⟩,(R (R Z3102 u92 92) u122 122),(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R Z828 u112 112),(R Z5619 u106 106),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z2052,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2052,Z2052⟩,Z3601,Z4936⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5203 u84 84) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1226 u23 23),(R (R (R Z6847 u64 64) u92 92) u128 128),(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u49 Z2525 49),(R (R Z3995 u23 23) u87 87)⟩,⟨⟨Z335,(R Z5373 u84 84),Z335,Z335⟩,⟨Z1431,(R (R Z7201 u64 64) u128 128),Z1431,Z1431⟩,(R Z2837 u87 87),(R (R Z4371 u23 23) u87 87)⟩,⟨⟨(R u107 Z547 107),(R (R Z5522 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u43 Z1802 43),(R (R Z7433 u64 64) u128 128),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z3319,(R Z4767 u78 78)⟩,⟨⟨(R Z931 u84 84),Z5706,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2069,Z3653,(R (R Z4976 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R Z5226 u23 23) u87 87),Z159,Z159⟩,⟨(R u93 Z1292 93),(R Z6919 u16 16),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2605 113),(R Z4092 u102 102)⟩,⟨⟨Z369,(R (R (R Z5425 u23 23) u87 87) u106 106),Z369,Z369⟩,⟨Z1579,(R Z7304 u16 16),Z1579,Z1579⟩,(R u113 Z2934 113),(R (R (R Z4403 u23 23) u87 87) u112 112)⟩,⟨⟨Z602,(R (R Z5550 u23 23) u87 87),Z602,Z602⟩,⟨Z1873,(R (R (R Z7530 u64 64) u92 92) u128 128),Z1873,Z1873⟩,Z3394,(R (R (R Z4821 u23 23) u87 87) u112 112)⟩,⟨⟨Z996,(R Z5789 u102 102),Z996,Z996⟩,(R u107 Z2229 107),Z3758,(R Z5048 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5280 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1355 u92 92) u94 94) u122 122),(R Z6980 u122 122),(R (R (R Z1355 u92 92) u94 94) u122 122),(R (R (R Z1355 u92 92) u94 94) u122 122)⟩,Z2665,(R Z4176 u78 78)⟩,⟨⟨(R Z401 u104 104),Z5451,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u30 Z1627 30),(R Z7338 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u107 Z3041 107),(R Z4484 u102 102)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5577 u23 23) u87 87) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z7644 u92 92),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,Z3467,(R (R Z4878 u102 102) u112 112)⟩,⟨⟨(R u93 Z1077 93),(R Z5859 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u107 Z2276 107),Z3826,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5148 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,Z6794,Z1212,Z1212⟩,(R u113 Z2507 113),Z3884⟩,⟨⟨Z302,(R (R (R Z5337 u23 23) u84 84) u87 87),Z302,Z302⟩,⟨Z1419,(R Z7158 u104 104),Z1419,Z1419⟩,Z2795,(R Z4312 u84 84)⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z5505,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1749,Z7399,Z1749,Z1749⟩,(R u45 Z3119 45),(R Z4692 u106 106)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5642 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2057,(R (R (R (R Z7842 u64 64) u104 104) u122 122) u128 128),Z2057,Z2057⟩,Z3613,(R (R Z4952 u23 23) u87 87)⟩⟩,⟨⟨⟨Z87,Z5209,Z87,Z87⟩,⟨Z1247,Z6875,Z1247,Z1247⟩,(R u113 Z2551 113),Z4012⟩,⟨⟨Z348,(R (R Z5404 u84 84) u106 106),Z348,Z348⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z7254 u92 92),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,Z2847,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1827 107),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z3328,(R (R Z4799 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),(R Z5756 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z2176 u46 46),Z3675,Z4988⟩⟩,⟨⟨⟨Z165,(R (R Z5231 u23 23) u87 87),Z165,Z165⟩,⟨(R u30 Z1308 30),(R (R Z6926 u16 16) u104 104),(R u30 Z1308 30),(R u30 Z1308 30)⟩,Z2628,(R Z4122 u78 78)⟩,⟨⟨(R Z378 u16 16),(R (R Z5430 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1601 93),(R (R Z7310 u16 16) u92 92),(R u93 Z1601 93),(R u93 Z1601 93)⟩,Z2962,(R (R Z4407 u23 23) u87 87)⟩,⟨⟨Z613,(R (R (R Z5559 u23 23) u87 87) u102 102),Z613,Z613⟩,⟨Z1887,(R Z7568 u92 92),Z1887,Z1887⟩,Z3403,Z4826⟩,⟨⟨Z1000,Z5798,Z1000,Z1000⟩,(R u107 Z2240 107),Z3762,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z261,Z5297,Z261,Z261⟩,⟨Z1382,(R (R Z7015 u64 64) u128 128),Z1382,Z1382⟩,(R Z2678 u84 84),Z4216⟩,⟨⟨(R u1 Z414 1),Z5477,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1659,(R (R Z7351 u16 16) u122 122),Z1659,Z1659⟩,Z3047,(R Z4560 u102 102)⟩,⟨⟨Z758,(R (R Z5583 u23 23) u87 87),Z758,Z758⟩,⟨Z2015,(R Z7667 u104 104),Z2015,Z2015⟩,Z3501,Z4885⟩,⟨⟨Z1098,(R (R Z6730 u64 64) u128 128),Z1098,Z1098⟩,(R u45 Z2309 45),Z3842,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1112 30),(R Z6765 u16 16),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3858⟩,⟨⟨Z269,Z5311,Z269,Z269⟩,⟨Z1399,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1399,Z1399⟩,(R u118 (R u113 Z2714 113) 118),Z4250⟩,⟨⟨Z459,(R Z5485 u102 102),Z459,Z459⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R Z7360 u16 16) u92 92) u122 122),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R Z3074 u64 64),(R Z4592 u102 102)⟩,⟨⟨Z808,Z5595,Z808,Z808⟩,⟨(R (R (R Z2043 u101 101) u104 104) u111 111),(R (R Z7681 u64 64) u128 128),(R (R (R Z2043 u101 101) u104 104) u111 111),(R (R (R Z2043 u101 101) u104 104) u111 111)⟩,Z3555,Z4922⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5167 u78 78) u102 102) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1217,Z6806,Z1217,Z1217⟩,(R u113 Z2513 113),Z3976⟩,⟨⟨Z318,(R (R Z5347 u84 84) u112 112),Z318,Z318⟩,⟨Z1424,(R Z7176 u16 16),Z1424,Z1424⟩,Z2819,(R Z4340 u102 102)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5513 u23 23) u87 87) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z7410 u64 64) u128 128),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,(R Z3236 u64 64),(R Z4746 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5667 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2062,Z3619,Z4965⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5217 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1276 u29 29),(R (R Z6900 u64 64) u128 128),(R Z1276 u29 29),(R Z1276 u29 29)⟩,(R u49 Z2576 49),Z4048⟩,⟨⟨Z356,(R Z5414 u84 84),Z356,Z356⟩,⟨(R u30 Z1531 30),(R (R Z7277 u64 64) u128 128),(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R (R Z2866 u54 54) u64 64),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z586 u16 16),(R (R Z5542 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1853,(R (R (R Z7488 u64 64) u122 122) u128 128),Z1853,Z1853⟩,Z3359,Z4812⟩,⟨⟨(R Z988 u87 87),(R Z5764 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u43 Z2214 43),Z3710,Z5018⟩⟩,⟨⟨⟨Z185,Z5246,Z185,Z185⟩,⟨(R u30 Z1319 30),Z6934,(R u30 Z1319 30),(R u30 Z1319 30)⟩,Z2646,(R Z4142 u78 78)⟩,⟨⟨Z384,Z5442,Z384,Z384⟩,⟨(R u93 Z1610 93),(R Z7325 u16 16),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u43 Z3011 43),(R (R Z4419 u23 23) u87 87)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u45 Z1899 45),(R (R Z7577 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z3439,Z4861⟩,⟨⟨Z1005,(R (R Z5818 u102 102) u112 112),Z1005,Z1005⟩,(R u43 Z2246 43),Z3769,(R (R Z5075 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5126 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R (R Z2457 u16 16) u46 46),Z3862⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5328 u23 23) u84 84) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1409 u92 92),(R Z7056 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u126 (R u118 Z2771 118) 126),(R (R (R Z4260 u23 23) u84 84) u87 87)⟩,⟨⟨Z472,(R Z5495 u106 106),Z472,Z472⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7377 u16 16) u104 104),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R (R Z3099 u122 122) u128 128),Z4620⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z5611 u106 106),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R (R Z7732 u64 64) u122 122) u128 128),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z3575,(R Z4931 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1221,Z6824,Z1221,Z1221⟩,(R u113 Z2518 113),Z3990⟩,⟨⟨Z330,(R (R Z5358 u84 84) u112 112),Z330,Z330⟩,⟨Z1428,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1428,Z1428⟩,Z2834,(R Z4352 u112 112)⟩,⟨⟨(R u43 Z532 43),(R (R Z5517 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u43 Z1789 43),(R Z7424 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z3262 u111 111) u128 128),(R (R Z4760 u78 78) u102 102)⟩,⟨⟨Z926,(R (R Z5682 u102 102) u112 112),Z926,Z926⟩,Z2066,Z3642,(R (R (R Z4973 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5222 u23 23) u87 87),Z141,Z141⟩,⟨Z1284,(R (R Z6916 u64 64) u128 128),Z1284,Z1284⟩,(R u113 Z2602 113),(R (R Z4067 u23 23) u87 87)⟩,⟨⟨Z363,(R (R Z5422 u23 23) u87 87),Z363,Z363⟩,⟨(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R Z7297 u16 16) u92 92),(R (R u30 (R Z1544 u29 29) 30) u62 62),(R (R u30 (R Z1544 u29 29) 30) u62 62)⟩,(R (R Z2891 u104 104) u128 128),(R (R (R Z4400 u23 23) u87 87) u106 106)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5546 u23 23) u87 87) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1861,Z7507,Z1861,Z1861⟩,Z3382,(R (R Z4817 u23 23) u87 87)⟩,⟨⟨Z993,(R Z5778 u106 106),Z993,Z993⟩,(R u43 Z2224 43),Z3719,(R Z5044 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5269 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1326 30),(R Z6969 u122 122),(R u30 Z1326 30),(R u30 Z1326 30)⟩,Z2651,(R (R Z4166 u78 78) u106 106)⟩,⟨⟨Z391,(R Z5448 u106 106),Z391,Z391⟩,⟨(R Z1623 u87 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u107 Z3033 107),Z4468⟩,⟨⟨(R u30 Z688 30),(R (R (R Z5573 u23 23) u87 87) u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1965 u46 46),(R (R Z7626 u64 64) u128 128),(R Z1965 u46 46),(R Z1965 u46 46)⟩,Z3462,(R Z4868 u102 102)⟩,⟨⟨Z1009,(R Z5843 u112 112),Z1009,Z1009⟩,(R u43 Z2250 43),Z3794,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5133 u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1140 118),Z6788,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u49 Z2498 49),Z3875⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R Z5334 u23 23) u84 84) u87 87) u106 106),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1416,(R Z7112 u104 104),Z1416,Z1416⟩,Z2787,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z488,(R Z5500 u112 112),Z488,Z488⟩,⟨Z1742,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R (R Z3103 u92 92) u128 128),(R Z4636 u102 102)⟩,⟨⟨(R (R Z829 u78 78) u112 112),Z5621,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z2053,(R (R (R Z7822 u64 64) u104 104) u128 128),Z2053,Z2053⟩,Z3602,(R (R (R Z4938 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5205 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1241,(R (R Z6868 u64 64) u128 128),Z1241,Z1241⟩,(R u49 Z2526 49),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z341,(R (R Z5376 u84 84) u106 106),Z341,Z341⟩,⟨Z1432,Z7215,Z1432,Z1432⟩,(R Z2838 u87 87),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨(R u107 Z548 107),(R (R Z5523 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1807,(R (R Z7443 u64 64) u128 128),Z1807,Z1807⟩,Z3322,(R (R Z4770 u23 23) u87 87)⟩,⟨⟨(R Z932 u84 84),(R Z5753 u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u45 (R u43 Z2103 43) 45),Z3654,(R (R Z4978 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5227 u23 23) u87 87) u102 102),Z160,Z160⟩,⟨(R u93 Z1293 93),(R Z6920 u16 16),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2614 113),(R Z4100 u106 106)⟩,⟨⟨Z372,(R (R (R Z5426 u23 23) u87 87) u112 112),Z372,Z372⟩,⟨Z1582,(R (R Z7305 u16 16) u122 122),Z1582,Z1582⟩,(R (R (R Z2942 u105 105) u122 122) u125 125),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨Z604,(R (R (R Z5551 u23 23) u87 87) u102 102),Z604,Z604⟩,⟨(R Z1884 u104 104),(R Z7552 u104 104),(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z3395,(R (R Z4822 u23 23) u87 87)⟩,⟨⟨Z997,(R (R Z5791 u102 102) u112 112),Z997,Z997⟩,(R u107 Z2230 107),Z3759,Z5051⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5284,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1356 u92 92) u94 94) u122 122),(R (R Z6981 u64 64) u128 128),(R (R (R Z1356 u92 92) u94 94) u122 122),(R (R (R Z1356 u92 92) u94 94) u122 122)⟩,Z2671,(R Z4178 u78 78)⟩,⟨⟨(R Z402 u104 104),Z5453,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1630,(R (R Z7341 u16 16) u122 122),Z1630,Z1630⟩,(R u107 Z3042 107),(R Z4492 u106 106)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5578 u23 23) u87 87) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1996,(R (R Z7646 u92 92) u104 104),Z1996,Z1996⟩,Z3491,(R Z4879 u102 102)⟩,⟨⟨(R Z1091 u87 87),(R Z5861 u106 106),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u107 Z2277 107),Z3829,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5149 u78 78) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1213,(R Z6796 u92 92),Z1213,Z1213⟩,(R u113 Z2508 113),Z3885⟩,⟨⟨Z304,(R (R (R Z5339 u23 23) u84 84) u87 87),Z304,Z304⟩,⟨Z1420,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1420,Z1420⟩,Z2801,(R (R Z4316 u23 23) u87 87)⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5507,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1754,(R Z7401 u92 92),Z1754,Z1754⟩,Z3211,Z4720⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5663,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2058,Z3614,Z4953⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5210,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1248 u84 84) u87 87),(R (R Z6877 u64 64) u128 128),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,(R u113 Z2552 113),Z4016⟩,⟨⟨(R Z349 u87 87),(R (R Z5407 u84 84) u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R Z7255 u92 92) u122 122),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,Z2850,(R (R Z4381 u23 23) u87 87)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1837,(R Z7474 u104 104),Z1837,Z1837⟩,Z3339,Z4801⟩,⟨⟨Z982,Z5757,Z982,Z982⟩,(R Z2177 u46 46),Z3680,Z4992⟩⟩,⟨⟨⟨Z172,(R (R Z5232 u23 23) u87 87),Z172,Z172⟩,⟨(R u30 Z1312 30),(R Z6927 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,Z2633,(R Z4124 u78 78)⟩,⟨⟨(R Z379 u16 16),(R Z5437 u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1602 93),(R Z7315 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R Z2968 u62 62),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z5560 u23 23) u87 87) u102 102) u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1888 u104 104),Z7571,(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z3432,Z4828⟩,⟨⟨Z1001,(R (R Z5802 u106 106) u112 112),Z1001,Z1001⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3763,(R (R Z5065 u78 78) u102 102)⟩⟩,⟨⟨⟨Z262,(R Z5299 u106 106),Z262,Z262⟩,⟨Z1383,(R Z7016 u104 104),Z1383,Z1383⟩,(R Z2679 u84 84),Z4220⟩,⟨⟨(R u1 Z420 1),Z5478,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,Z3052,(R Z4568 u106 106)⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R Z5585 u23 23) u87 87),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z2017,(R (R Z7672 u64 64) u128 128),Z2017,Z2017⟩,Z3517,(R Z4894 u112 112)⟩,⟨⟨(R u30 Z1100 30),(R Z6732 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u45 Z2310 45),Z3843,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z6766 u16 16),Z1122,Z1122⟩,(R u45 (R u43 Z2394 43) 45),Z3859⟩,⟨⟨Z270,(R (R (R Z5313 u23 23) u84 84) u87 87),Z270,Z270⟩,⟨Z1404,(R (R Z7030 u64 64) u128 128),Z1404,Z1404⟩,(R u113 Z2720 113),Z4252⟩,⟨⟨Z460,(R Z5487 u102 102),Z460,Z460⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R Z3075 u64 64),Z4596⟩,⟨⟨Z809,Z5608,Z809,Z809⟩,⟨(R (R (R Z2044 u101 101) u104 104) u111 111),(R (R (R Z7687 u64 64) u122 122) u128 128),(R (R (R Z2044 u101 101) u104 104) u111 111),(R (R (R Z2044 u101 101) u104 104) u111 111)⟩,Z3559,(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5168 u78 78) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1218,(R (R Z6817 u64 64) u128 128),Z1218,Z1218⟩,(R u113 Z2515 113),(R Z3980 u78 78)⟩,⟨⟨Z322,(R Z5348 u84 84),Z322,Z322⟩,⟨Z1425,(R (R Z7178 u16 16) u92 92),Z1425,Z1425⟩,Z2821,(R Z4346 u106 106)⟩,⟨⟨(R u43 Z521 43),(R (R Z5514 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1780 u102 102),Z7411,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z883,Z5669,Z883,Z883⟩,Z2063,Z3620,(R (R Z4966 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5218,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1279 u29 29),(R Z6901 u16 16),(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u49 Z2579 49),(R Z4052 u78 78)⟩,⟨⟨Z357,(R (R Z5418 u23 23) u87 87),Z357,Z357⟩,⟨(R u30 Z1533 30),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u118 Z2867 118),(R (R (R Z4389 u23 23) u87 87) u102 102)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5543 u23 23) u87 87) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1856,Z7489,Z1856,Z1856⟩,Z3372,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨Z990,(R Z5767 u102 102),Z990,Z990⟩,(R u43 Z2221 43),Z3712,(R Z5029 u102 102)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5250 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1320 30),(R Z6940 u104 104),(R u30 Z1320 30),(R u30 Z1320 30)⟩,Z2647,(R Z4144 u78 78)⟩,⟨⟨Z385,Z5445,Z385,Z385⟩,⟨(R u93 Z1611 93),(R (R Z7326 u16 16) u104 104),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u43 Z3018 43),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R u45 Z625 45),(R (R (R Z5566 u23 23) u87 87) u106 106),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1950,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1950,Z1950⟩,Z3452,(R Z4863 u112 112)⟩,⟨⟨Z1006,(R Z5819 u102 102),Z1006,Z1006⟩,(R u43 Z2247 43),Z3771,(R (R Z5076 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5130 u78 78) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z6779,Z1133,Z1133⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3863⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z5330 u23 23) u84 84) u87 87),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1410 u92 92),(R (R Z7062 u16 16) u104 104),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u126 (R u118 Z2775 118) 126),(R Z4280 u84 84)⟩,⟨⟨Z475,(R Z5496 u106 106),Z475,Z475⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4624 u102 102)⟩,⟨⟨(R (R Z826 u78 78) u112 112),Z5613,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z2050,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2050,Z2050⟩,Z3578,Z4933⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5196 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1224 u23 23),(R (R Z6828 u64 64) u128 128),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R u113 Z2521 113),Z3992⟩,⟨⟨Z331,(R Z5359 u84 84),Z331,Z331⟩,⟨Z1429,(R Z7192 u92 92),Z1429,Z1429⟩,(R Z2835 u87 87),(R (R Z4369 u23 23) u87 87)⟩,⟨⟨(R u107 Z542 107),(R (R Z5518 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u43 Z1792 43),(R Z7428 u104 104),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R (R Z3263 u111 111) u125 125),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z927,(R Z5697 u106 106),Z927,Z927⟩,Z2067,Z3644,(R (R (R Z4974 u23 23) u87 87) u112 112)⟩⟩,⟨⟨⟨Z156,(R (R Z5223 u23 23) u87 87),Z156,Z156⟩,⟨(R u93 Z1286 93),(R Z6917 u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2603 113),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z365,(R (R (R Z5423 u23 23) u87 87) u102 102),Z365,Z365⟩,⟨Z1572,(R (R Z7301 u16 16) u104 104),Z1572,Z1572⟩,(R u49 Z2898 49),(R (R (R Z4401 u23 23) u87 87) u112 112)⟩,⟨⟨Z592,(R (R Z5547 u23 23) u87 87),Z592,Z592⟩,⟨Z1862,(R (R Z7511 u64 64) u128 128),Z1862,Z1862⟩,Z3384,(R (R (R Z4818 u23 23) u87 87) u102 102)⟩,⟨⟨Z994,Z5783,Z994,Z994⟩,(R u43 Z2225 43),Z3735,(R Z5046 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5270,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z6970 u64 64) u128 128),Z1341,Z1341⟩,Z2659,(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z393,(R Z5449 u112 112),Z393,Z393⟩,⟨Z1625,(R (R Z7333 u16 16) u92 92),Z1625,Z1625⟩,(R u107 Z3035 107),Z4476⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R (R Z5574 u23 23) u87 87) u106 106),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1967 u46 46) u54 54),(R (R (R Z7632 u64 64) u122 122) u128 128),(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,Z3463,(R Z4871 u112 112)⟩,⟨⟨(R Z1067 u29 29),(R (R Z5854 u106 106) u112 112),(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u43 Z2251 43),Z3799,(R Z5089 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5135 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u94 94),Z6790,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u49 Z2505 49),Z3880⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R (R Z5335 u23 23) u84 84) u87 87) u112 112),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1417,(R (R Z7117 u64 64) u128 128),Z1417,Z1417⟩,Z2789,(R Z4297 u84 84)⟩,⟨⟨Z499,(R Z5502 u112 112),Z499,Z499⟩,⟨Z1743,(R (R (R Z7396 u16 16) u64 64) u128 128),Z1743,Z1743⟩,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4648 u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5639 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2054,(R (R (R Z7836 u64 64) u104 104) u128 128),Z2054,Z2054⟩,Z3603,(R Z4942 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5207 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R Z6869 u104 104),Z1242,Z1242⟩,(R u49 Z2530 49),Z4000⟩,⟨⟨Z344,(R (R Z5377 u84 84) u112 112),Z344,Z344⟩,⟨Z1433,(R (R Z7226 u64 64) u128 128),Z1433,Z1433⟩,(R Z2839 u87 87),(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5524 u23 23) u87 87) u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u107 Z1815 107),(R Z7448 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z3324,Z4771⟩,⟨⟨(R Z933 u84 84),Z5754,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u45 (R u43 Z2115 43) 45),Z3656,Z4979⟩⟩,⟨⟨⟨Z161,(R (R (R Z5229 u23 23) u87 87) u106 106),Z161,Z161⟩,⟨Z1304,(R (R Z6922 u16 16) u92 92),Z1304,Z1304⟩,(R u113 Z2616 113),(R Z4104 u112 112)⟩,⟨⟨(R Z375 u16 16),(R (R Z5427 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1591,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1591,Z1591⟩,Z2949,(R (R Z4405 u23 23) u87 87)⟩,⟨⟨Z609,(R (R (R Z5553 u23 23) u87 87) u106 106),Z609,Z609⟩,⟨(R Z1885 u104 104),(R (R (R Z7556 u64 64) u104 104) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z3397,(R (R Z4823 u23 23) u87 87)⟩,⟨⟨Z998,(R Z5792 u102 102),Z998,Z998⟩,(R u107 Z2238 107),Z3760,Z5053⟩⟩,⟨⟨⟨Z247,(R (R Z5287 u102 102) u112 112),Z247,Z247⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z6995 u92 92) u104 104),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R Z2676 u84 84),(R Z4188 u78 78)⟩,⟨⟨(R Z404 u104 104),(R Z5473 u102 102),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u30 Z1636 30),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u107 Z3044 107),Z4512⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5580 u23 23) u87 87) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2006,(R Z7647 u92 92),Z2006,Z2006⟩,Z3498,(R Z4880 u102 102)⟩,⟨⟨Z1095,Z6713,Z1095,Z1095⟩,(R u107 Z2278 107),Z3830,(R (R (R Z5105 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5151 u78 78) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1214,Z6801,Z1214,Z1214⟩,(R u113 Z2509 113),Z3886⟩,⟨⟨Z305,(R Z5342 u84 84),Z305,Z305⟩,⟨Z1421,(R Z7173 u16 16),Z1421,Z1421⟩,Z2804,Z4322⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5509 u23 23) u87 87),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1756,(R Z7405 u104 104),Z1756,Z1756⟩,(R Z3232 u64 64),(R Z4733 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5664 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2059,Z3615,Z4954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5213,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R (R Z6883 u64 64) u122 122) u128 128),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,(R u118 (R u113 Z2554 113) 118),(R Z4020 u102 102)⟩,⟨⟨(R Z352 u87 87),(R (R Z5408 u84 84) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,(R (R Z2861 u54 54) u64 64),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R u107 Z558 107),(R (R Z5528 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1841,(R (R (R Z7478 u64 64) u104 104) u128 128),Z1841,Z1841⟩,Z3351,(R Z4808 u112 112)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5760,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R Z2178 u46 46),Z3684,(R Z4996 u106 106)⟩⟩,⟨⟨⟨Z176,(R (R Z5234 u23 23) u87 87),Z176,Z176⟩,⟨(R u30 Z1313 30),(R (R Z6930 u16 16) u122 122),(R u30 Z1313 30),(R u30 Z1313 30)⟩,Z2636,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z380,(R Z5438 u112 112),Z380,Z380⟩,⟨Z1604,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1604,Z1604⟩,Z2999,(R (R Z4410 u23 23) u87 87)⟩,⟨⟨(R Z615 u92 92),(R (R (R (R Z5561 u23 23) u87 87) u102 102) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1889 u104 104),(R Z7572 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z3433,Z4837⟩,⟨⟨Z1002,(R Z5803 u106 106),Z1002,Z1002⟩,(R u43 Z2243 43),Z3764,(R Z5066 u78 78)⟩⟩,⟨⟨⟨Z263,(R Z5302 u106 106),Z263,Z263⟩,⟨Z1384,(R (R Z7021 u64 64) u128 128),Z1384,Z1384⟩,(R Z2680 u84 84),(R Z4224 u102 102)⟩,⟨⟨Z429,Z5480,Z429,Z429⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z7354 u16 16) u92 92),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,Z3056,(R Z4572 u112 112)⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z5588,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z2018,(R Z7673 u104 104),Z2018,Z2018⟩,Z3545,(R Z4897 u112 112)⟩,⟨⟨(R u30 Z1103 30),Z6736,(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u45 Z2311 45),Z3845,(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18867 ok18867)
