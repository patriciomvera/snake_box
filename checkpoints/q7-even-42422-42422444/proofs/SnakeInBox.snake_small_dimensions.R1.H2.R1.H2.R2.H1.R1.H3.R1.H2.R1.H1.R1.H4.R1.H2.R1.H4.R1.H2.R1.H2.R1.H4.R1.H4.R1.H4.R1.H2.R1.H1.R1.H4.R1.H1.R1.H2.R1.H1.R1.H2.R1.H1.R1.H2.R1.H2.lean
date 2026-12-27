import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s27202 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3383707) (lf 2113540) (lf 2113540)) (node (lf 61027123585039) (lf 7822347314543632957468) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 9298239990318203011150) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762097385646) (lf 891789696731234316) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1215997190170869775) (lf 8855337954478412857360) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 725160913396727822) (lf 14832804037) (lf 14832804037)) (node (lf 2072765) (lf 675621315885056020) (lf 2072765) (lf 2072765))) (node (node (lf 1252047979033116695) (lf 7527055291976643887128) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 516153) (lf 9371864816135868874792) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 111061479538726) (lf 16980353181) (lf 16980353181)) (node (lf 3195163) (lf 107756703334426) (lf 3195163) (lf 3195163))) (node (node (lf 86441664234464075638292494) (lf 6420178592157042720796) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 110514274869385) (lf 9371864822732938641460) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539273) (lf 1044942873609175108) (lf 3539273) (lf 3539273)))) (node (node (node (lf 40133852274697) (lf 6420169578360718196752) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703085) (lf 9298140883638609985564) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 9372063014101892137072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464106941382832) (lf 1044912087283597324) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 26939175837705) (lf 6420169582758764707864) (lf 26939175837705) (lf 26939175837705)) (node (lf 16711622809) (lf 8043699237328807100446) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 141296774594574) (lf 5973401685) (lf 5973401685)) (node (lf 2105593) (lf 1044916484390141972) (lf 2105593) (lf 2105593))) (node (node (lf 84628054252200188107194376) (lf 7379517368183718068248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548449) (lf 9372080988917983051816) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 1157533969039278148) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 130849803452442) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 7379454319987958022172) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 9371900852629469298742) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726091) (lf 74770146443272) (lf 15906726091) (lf 15906726091)) (lf 3490133))) (node (node (node (lf 13624254603) (lf 7600770206279531741200) (lf 13624254603) (lf 13624254603)) (node (lf 1378133375436881971) (lf 8855193846986918133790) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 891801246032773128) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511223) (lf 909805195020681230) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944596496389) (lf 7526983234382605828120) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107757) (lf 9298140884738121613342) (lf 8389107757) (lf 8389107757)) (node (lf 14564368537) (lf 88520752775190) (lf 14564368537) (lf 14564368537)) (node (lf 3514795) (lf 1044917583901573142) (lf 3514795) (lf 3514795))) (node (node (lf 1270064576834273307) (lf 7600959361861928157208) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 116561924391109) (lf 9372026947921477763116) (lf 116561924391109) (lf 116561924391109)) (node (lf 663585) (lf 1157552661139882058) (lf 663585) (lf 663585)) (node (lf 3440941) (lf 1071967769371164710) (lf 3440941) (lf 3440941))) (node (node (lf 57727112241161) (lf 7822203199355556839452) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9371927876426256826426) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 7453376393276635529224) (lf 139104127393965) (lf 139104127393965)) (lf 3244397))) (node (node (node (lf 95118293049483) (lf 7527055287578597376016) (lf 95118293049483) (lf 95118293049483)) (node (lf 30239992635415) (lf 6862999530218191224862) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 76974471200780) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980336827) (lf 7305793436785970806798) (lf 16980336827) (lf 16980336827))) (node (node (lf 117108525703317) (lf 7600815246673852039192) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309023) (lf 7379508369780556333096) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 127554154201114) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 7453367393773962166294) (lf 3457297) (lf 3457297))) (node (node (lf 990879889489035404) (lf 9298086838244058185752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126458200129735) (lf 9371864819434403758126) (lf 126458200129735) (lf 126458200129735)) (node (lf 9445732885817342951584) (lf 5534653800828964536328) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 1062958370958917682) (lf 3440961) (lf 3440961))) (node (node (lf 7315234829) (lf 7527109337371195686940) (lf 7315234829) (lf 7315234829)) (node (lf 114912724033677) (lf 9298276015816687157320) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 666609713215078412) (lf 140203907735783) (lf 140203907735783)) (lf 3408249)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 130854635831471) (lf 9298086840443081441308) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858300559) (lf 9371909876321398472788) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 882782497342373900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113809185431691) (lf 7822347307946563190800) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 52232641372183) (lf 141296773939214) (lf 52232641372183) (lf 52232641372183)) (node (lf 115457138711701987074490430) (lf 891794094777647124) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100615985504407) (lf 8043564126041450856472) (lf 100615985504407) (lf 100615985504407)) (node (lf 466993) (lf 9298086847040151207976) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 10805493798) (lf 8523604059) (lf 8523604059)) (node (lf 3326235) (lf 130849266090010) (lf 3326235) (lf 3326235))) (node (node (lf 999887088878010510) (lf 7379409283991684235292) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128106595147913) (lf 8043618185729653817398) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 675614714251886600) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293515) (lf 909835984299442246) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083120300036) (lf 7822122127965194256400) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11879702701) (lf 9372080982320913285148) (lf 11879702701) (lf 11879702701)) (node (lf 5436465225) (lf 88520619204628) (lf 5436465225) (lf 5436465225)) (node (lf 16980582581) (lf 666610812726706190) (lf 16980582581) (lf 16980582581))) (node (node (lf 79724190736521) (lf 7600761203478323494936) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959840795) (lf 9371864810638310735902) (lf 3959840795) (lf 3959840795)) (node (lf 5973385289) (lf 88520618459156) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 7305793440084505690132) (lf 3195139) (lf 3195139))) (node (node (lf 119307280490633) (lf 7896026202248525037592) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105529) (lf 7527109346167288709164) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 1157554859760517188) (lf 14966972575) (lf 14966972575)) (node (lf 3408169) (lf 127550328553510) (lf 3408169) (lf 3408169))) (node (node (lf 1409192) (lf 8043537106642709839900) (lf 1409192) (lf 1409192)) (node (lf 181425459019851) (lf 9150666024534118629430) (lf 181425459019851) (lf 181425459019851)) (node (lf 1941613) (lf 74774709846024) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 15944059559941) (lf 6420223621556246741008) (lf 15944059559941) (lf 15944059559941)) (node (lf 11363464596172608782356) (lf 7379472335485979164702) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948497) (lf 1157552656710696968) (lf 16174948497) (lf 16174948497)) (node (lf 7986667575) (lf 882783596853903374) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 8043492068447412797464) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107357) (lf 9372026940224896368670) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 1157552657650221078) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 891795194289373206) (lf 3178761) (lf 3178761))) (node (node (lf 33537051025429) (lf 8855337958876459368472) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 7600878309163263246382) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 111061479899210) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 127551268519974) (lf 3277107) (lf 3277107))) (node (node (lf 15637815465) (lf 9297942725255005323292) (lf 15637815465) (lf 15637815465)) (node (lf 59928551661581) (lf 9298077857433082495048) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135039063399170220) (lf 909801899438981128) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3244399))) (node (node (node (lf 112711552868493) (lf 9297942718657935556624) (lf 112711552868493) (lf 112711552868493)) (node (lf 65425170161687) (lf 6863008537417445982238) (lf 65425170161687) (lf 65425170161687)) (node (lf 1531274456545656852) (lf 76974471397388) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 139654890078394) (lf 909805197973864462) (lf 139654890078394) (lf 139654890078394))) (node (node (lf 954848893111279762) (lf 8855193843688383250456) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8523341855) (lf 8855256902879259574312) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 130852689133594) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8781559988681230073878) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 8855401009271242670104) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 7896161322331974303790) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1062960569982206002) (lf 3547567) (lf 3547567))) (node (node (lf 12684992653) (lf 9150422815860589019164) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629901) (lf 9298113888429124780108) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203907735727) (lf 8707529812508821061644) (lf 140203907735727) (lf 140203907735727)) (lf 3506553)))) (node (node (node (node (lf 4630683653) (lf 6715299469142098378768) (lf 4630683653) (lf 4630683653)) (node (lf 130854635823246) (lf 8855392004271011168284) (lf 130854635823246) (lf 130854635823246)) (node (lf 113813078204559) (lf 9150666042126304673878) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 1062926485121548300) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 927837190414786698) (lf 9371900831738748370960) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639145) (lf 7822320294045380313118) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 909815644944941070) (lf 14564384967) (lf 14564384967)) (node (lf 1153061708313116862) (lf 81367216209940) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 963857191877664914) (lf 9371729699350954491928) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 96718788214909369626001440) (lf 9298113868637915480104) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 141300532297778) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 1071964470836232218) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 7895918118056491204636) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 8855355989767643299894) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 8781325793804024987656) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490125) (lf 1044946172144058442) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110512261177481) (lf 9371648630159615164432) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 6715371534432717832222) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 725157614459142152) (lf 5436448785) (lf 5436448785)) (node (lf 16913465524) (lf 675618011176157198) (lf 16913465524) (lf 16913465524))) (node (node (lf 114908697043081) (lf 8855139800492854706200) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 891801246838079508) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 891794097999233044) (lf 3260675) (lf 3260675))) (node (node (lf 7969822190145161576584) (lf 9297978751853001097240) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9445588753034933305504) (lf 9150503889449974857772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778329) (lf 909835987185123398) (lf 778329) (lf 778329)) (node (lf 3522857) (lf 891820483057057830) (lf 3522857) (lf 3522857))) (node (node (lf 1324087980348211239) (lf 7527046286976412385308) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120410282221707) (lf 9372080996614564446262) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 1044909887320375304) (lf 68726792233005) (lf 68726792233005)) (lf 3490145))) (node (node (node (lf 42334217707533) (lf 8855193839290336739344) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058197) (lf 6715398556030482104350) (lf 12685058197) (lf 12685058197)) (node (lf 14698602643) (lf 141296371941384) (lf 14698602643) (lf 14698602643)) (node (lf 113643749955258445145505848) (lf 78073244729358) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981059645553156100) (lf 9371657641756916432920) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091053) (lf 6715398561528040243240) (lf 16980091053) (lf 16980091053)) (node (lf 14832853195) (lf 141297311465494) (lf 14832853195) (lf 14832853195)) (node (lf 3293453) (lf 882787994900512790) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 7600977376260437671960) (lf 51129237020685) (lf 51129237020685)) (node (lf 179226167279687) (lf 7527109347266800336942) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810641) (lf 127554154315880) (lf 1810641) (lf 1810641)) (node (lf 3424565) (lf 891820483057057842) (lf 3424565) (lf 3424565))) (node (node (lf 1044936280432255112) (lf 6863008536317934354460) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 130306155323595) (lf 7896161336625625464904) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 5534662810227242549260) (lf 62129856700463) (lf 62129856700463)) (lf 3375473))) (node (node (node (lf 918828891648401546) (lf 7822239221555506102288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12752191671) (lf 7822239229252087496734) (lf 12752191671) (lf 12752191671)) (node (lf 14564368533) (lf 909815644810723340) (lf 14564368533) (lf 14564368533)) (node (lf 139653681987770) (lf 675621310516346900) (lf 139653681987770) (lf 139653681987770))) (node (node (lf 1237015) (lf 6420241640352802766872) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 8043618178033072422952) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 3355754529) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 1071939182606008342) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870927) (lf 9150666008041444212760) (lf 34636696870927) (lf 34636696870927)) (node (lf 57729259986953) (lf 9150666020136072118318) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 639585917232857096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 1071984262045827122) (lf 3293509) (lf 3293509))) (node (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 9298276018015710412876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452495) (lf 7231799293808627335180) (lf 140203773452495) (lf 140203773452495)) (lf 3375485)))) (node (node (node (node (lf 22541129293829) (lf 7895891089861657165840) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288719377) (lf 9298122869240100470812) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 9372081014206750490710) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856689) (lf 882782500697964556) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9346855575561) (lf 9298275985030361579536) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 9150485867354883948574) (lf 12416622745) (lf 12416622745)) (node (lf 14967038103) (lf 1157554856136638478) (lf 14967038103) (lf 14967038103)) (node (lf 1056889) (lf 81371779612692) (lf 1056889) (lf 1056889))) (node (node (lf 1253401) (lf 7600869289869380583448) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 9371909852132142661672) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 141303082745906) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 111058593857562) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 9297870667660967264284) (lf 270353) (lf 270353)) (node (lf 7969930299079227113608) (lf 9371873831031705026614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129196200) (lf 1044909887320178696) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375445) (lf 1071986461606002796) (lf 3375445) (lf 3375445)))) (node (node (node (lf 109962438246537) (lf 6715326490739862650896) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686377) (lf 7600815249972386922526) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 88519813152776) (lf 14027448525) (lf 14027448525)) (node (lf 138555109834932) (lf 7453160223793056235534) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 10134659219) (lf 6641539518842936737816) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 9298122870339612098590) (lf 4094074925) (lf 4094074925)) (node (lf 16711885015) (lf 1157555956050935828) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 1062930883839623188) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 7600896311467144855576) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459208065542299652) (lf 7896161321232462676012) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056861) (lf 1071965573770756166) (lf 1056861) (lf 1056861)) (node (lf 3260715) (lf 909835981346619430) (lf 3260715) (lf 3260715))) (node (node (lf 161631833538599) (lf 9371720694350722990108) (lf 161631833538599) (lf 161631833538599)) (node (lf 981897982156300426) (lf 8043735281518988918842) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057873069) (lf 7305793433487435923464) (lf 132507057873069) (lf 132507057873069)) (lf 3211625))) (node (node (node (lf 9887797121270329483268) (lf 7600833256674315042832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 7822203200455068467230) (lf 1499191) (lf 1499191)) (node (lf 14631469202) (lf 666609719321985036) (lf 14631469202) (lf 14631469202)) (node (lf 17114833131) (lf 1044913185855258638) (lf 17114833131) (lf 17114833131))) (node (node (lf 99516339626131) (lf 6715371531134182948888) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341807) (lf 7895990182247599030312) (lf 4228341807) (lf 4228341807)) (node (lf 1794251) (lf 141300398063642) (lf 1794251) (lf 1794251)) (node (lf 3293455) (lf 1062931982679687190) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736280076) (lf 7896134288639582126104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023060679) (lf 9298059828740921819182) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 141303082827884) (lf 2105561) (lf 2105561)) (node (lf 3506491) (lf 1071964470836232242) (lf 3506491) (lf 3506491))) (node (node (lf 19998916652) (lf 8855256896282189807644) (lf 19998916652) (lf 19998916652)) (node (lf 112713566560397) (lf 9298122893429356281928) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718479918) (lf 8781289767206029213708) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 8043618164838932889616) (lf 25840603766799) (lf 25840603766799)) (node (lf 12752183446) (lf 9371765731446508404766) (lf 12752183446) (lf 12752183446)) (node (lf 1745093) (lf 1157554856002420748) (lf 1745093) (lf 1745093)) (node (lf 14020102025498287898684) (lf 7453160227091591118868) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 47832447049751) (lf 6641611576436974796824) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226783) (lf 8855337967672552390696) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 107756703236129) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 127550328455194) (lf 3473689) (lf 3473689))) (node (node (lf 52228882882575) (lf 9372062965723380514840) (lf 52228882882575) (lf 52228882882575)) (node (lf 99135754527527676485877768) (lf 9372062977818008420398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621361844068098088) (lf 666607514191822856) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227975) (lf 130849803452466) (lf 3227975) (lf 3227975))) (node (node (lf 7449468967) (lf 8043699236229295472668) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556295) (lf 8855392031758801862734) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762366017742) (lf 76969169600524) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473789))))) (node (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 7896134290838605381660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 9372062995410194464846) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372022478413690945710) (lf 1062926485121449996) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1216014783430656015) (lf 9298059812248247402512) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8120639543) (lf 8043618172535514284062) (lf 8120639543) (lf 8120639543)) (node (lf 121510330671253) (lf 725162012908371982) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 81366410805268) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301523) (lf 7600842268271616311320) (lf 87421443301523) (lf 87421443301523)) (node (lf 516129) (lf 7822347321140702724136) (lf 516129) (lf 516129)) (node (lf 1826911) (lf 141302814277670) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 108856349179930) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550765582) (lf 6641539521041959993372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 128107132035271) (lf 9372026952319524274228) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404841) (lf 8781316786604770230280) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162443) (lf 1062957272118689860) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 6715317483540607893520) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288670225) (lf 9371927859933582409756) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818463007429755056) (lf 1062926485793112076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 82209907429036952849072140) (lf 6715317487938654404632) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 88520618360852) (lf 5973401673) (lf 5973401673)) (node (lf 2105585) (lf 1062930883168059412) (lf 2105585) (lf 2105585))) (node (node (lf 84122774184073) (lf 7527091320773662916632) (lf 84122774184073) (lf 84122774184073)) (node (lf 2105533) (lf 7527055302971760164908) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 1044942876494856260) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 107756703334438) (lf 3260711) (lf 3260711))) (node (node (lf 12148121769) (lf 7600815248872875294748) (lf 12148121769) (lf 12148121769)) (node (lf 1486237360290627659) (lf 8855401025763917086774) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1958123) (lf 882780298319020040) (lf 1958123) (lf 1958123)) (lf 3539285))) (node (node (node (lf 13624270987) (lf 7822131135164449013776) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 9150341752166807830558) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157533965012746248) (lf 14027432081) (lf 14027432081)) (node (lf 66528440148023) (lf 1044913185855062030) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139004497941) (lf 7600770210677578252312) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107741) (lf 9371927861033094037534) (lf 8389107741) (lf 8389107741)) (node (lf 16711885001) (lf 141297310908438) (lf 16711885001) (lf 16711885001)) (node (lf 3522821) (lf 82471291142166) (lf 3522821) (lf 3522821))) (node (node (lf 1270064576834289691) (lf 7822320290746845429784) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 13691846853) (lf 9298276000423524368428) (lf 13691846853) (lf 13691846853)) (node (lf 106390194915959185433296928) (lf 1062960573539254346) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 111058593857574) (lf 3457325) (lf 3457325))) (node (node (lf 89464347826477860678582280) (lf 7895990175650529263644) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710789) (lf 9372026955618059157562) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416012) (lf 8781541966586139164680) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3309933))) (node (node (node (lf 112710479093899) (lf 7600842263873569800208) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258023) (lf 7379508364282998194206) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531274456747122756) (lf 141296639623180) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 17114554555) (lf 8781532962685419290638) (lf 17114554555) (lf 17114554555))) (node (node (lf 117110136316053) (lf 7822176175558769311768) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341879) (lf 7379517376979811090472) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 141302814277658) (lf 6241869853) (lf 6241869853)) (node (lf 3490065) (lf 882787998256103446) (lf 3490065) (lf 3490065))) (node (node (lf 990895282853224596) (lf 9371873814539030609944) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 126458200178887) (lf 7822347324439237607470) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925351) (lf 630578717172793352) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 1071965570347876402) (lf 3473729) (lf 3473729))) (node (node (lf 11068532865974057410572) (lf 7822257242551085383708) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306155323533) (lf 9372062992111659581512) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192058063) (lf 666609714020384780) (lf 132507192058063) (lf 132507192058063)) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 5756068777307456864272) (lf 4630585349) (lf 4630585349)) (node (lf 130853696299150) (lf 9371873816738053865500) (lf 130853696299150) (lf 130853696299150)) (node (lf 114912858267791) (lf 9298239993616737894484) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184944) (lf 891789696731332620) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 113810124955787) (lf 9298086833846011674640) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907479) (lf 88520215904270) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114718431) (lf 909808493555564564) (lf 17114718431) (lf 17114718431))) (node (node (lf 118208171548823) (lf 8855220865286147522584) (lf 118208171548823) (lf 118208171548823)) (node (lf 1056825) (lf 9371873823335123632168) (lf 1056825) (lf 1056825)) (node (lf 6376087583) (lf 17247944742) (lf 6376087583) (lf 6376087583)) (node (lf 3375389) (lf 7919255578) (lf 3375389) (lf 3375389))) (node (node (lf 999903581619609750) (lf 7526983236581629083676) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 128107132035269) (lf 8855274924974350483510) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 7231799291609604079624) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342667) (lf 1044943973120802886) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083657170948) (lf 8043483056850111528976) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879702697) (lf 6346436652957855711262) (lf 11879702697) (lf 11879702697)) (node (lf 7583965263) (lf 10805583910) (lf 7583965263) (lf 7583965263)) (node (lf 16711852213) (lf 666610813532012558) (lf 16711852213) (lf 16711852213))) (node (node (lf 97316511015053) (lf 7822122132363240767512) (lf 97316511015053) (lf 97316511015053)) (node (lf 11584834534455804051482) (lf 7822347315643144585246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120901717) (lf 88520618557460) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 8781532965983954173972) (lf 3219847) (lf 3219847))) (node (node (lf 6789122479188201341064) (lf 8043600154838469885976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1450145) (lf 8043618180232095678508) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 1157555959272161348) (lf 17114587295) (lf 17114587295)) (node (lf 3424553) (lf 129749620244518) (lf 3424553) (lf 3424553))) (node (node (lf 1474728) (lf 9297915703657241051164) (lf 1474728) (lf 1474728)) (node (lf 120410416455883) (lf 9298239977124063477814) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930637) (lf 882780298319118344) (lf 68727060930637) (lf 68727060930637)) (lf 3408225))) (node (node (node (lf 42332338626565) (lf 7379454313390888255504) (lf 42332338626565) (lf 42332338626565)) (node (lf 1387141674337476628) (lf 7527046288075924013086) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14698602709) (lf 1157554855733985288) (lf 14698602709) (lf 14698602709)) (node (lf 69826975031351) (lf 891790796242862094) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182836931263069331460) (lf 8855148807692109463576) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058221) (lf 9298275992726942973982) (lf 12685058221) (lf 12685058221)) (node (lf 51133398212635) (lf 1157554856673509398) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 909809593067290646) (lf 3211529) (lf 3211529))) (node (node (lf 51129237069845) (lf 9150485864056349065240) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 7896026214343152943150) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 141300801126474) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 1071986461069115430) (lf 3309875) (lf 3309875))) (node (node (lf 12416524425) (lf 9371729701549977747484) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947084) (lf 9371864833728054919240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1044909888260341768) (lf 1957999) (lf 1957999)) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 9371729694952907980816) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429617172) (lf 882794047046451212) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139654889947322) (lf 1044913186795225102) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 954862087250813074) (lf 9150341748868272947224) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819325111) (lf 9297978760649094119464) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 141303216979994) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 909809596020375574) (lf 3277077) (lf 3277077))) (node (node (lf 17044242358287) (lf 9150548914451132366872) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729259987013) (lf 8855392014166615818286) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 630578722541502472) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 1071967769371164722) (lf 3178821) (lf 3178821))) (node (node (lf 15906349229) (lf 9297996768450533867548) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 9150548943038434689100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773485263) (lf 666609718583787532) (lf 140203773485263) (lf 140203773485263)) (lf 3539321)))) (node (node (node (node (lf 9592613174099549683717) (lf 7379382255796850196496) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 1450033) (lf 9298113862040845713436) (lf 1450033) (lf 1450033)) (node (lf 131406606491851) (lf 9298239994716249522262) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192107241) (lf 1071933684510507020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927837191354318991) (lf 9298122862643030704144) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 7896107270340352737310) (lf 12416639129) (lf 12416639129)) (node (lf 14564384919) (lf 1044923633766301710) (lf 14564384919) (lf 14564384919)) (node (lf 2105473) (lf 882786895388786708) (lf 2105473) (lf 2105473))) (node (node (lf 963870386017198226) (lf 6715425574329711493144) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564861) (lf 9371900844932887904296) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 141300800766002) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 107760058925082) (lf 3490077) (lf 3490077))) (node (node (lf 270367) (lf 8043492070646436053020) (lf 270367) (lf 270367)) (node (lf 128106595131529) (lf 9371864823832450269238) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 675614718815289352) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359055) (lf 1071967769908330570) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261243017) (lf 6198817656675055681552) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 6862945487022662680606) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 725160912994074632) (lf 7583965257) (lf 7583965257)) (node (lf 138555109834932) (lf 675618011981463566) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7674638256168252850316) (lf 6198817661073102192664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124077) (lf 8855392005370522796062) (lf 4094124077) (lf 4094124077)) (node (lf 8120901657) (lf 909815645347594260) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 909808496508747796) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161560200) (lf 9371765728147973521432) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 9371864818334892130348) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 1044943976006484038) (lf 778321) (lf 778321)) (node (lf 3162411) (lf 1062957271447273510) (lf 3162411) (lf 3162411))) (node (node (lf 1324087980348211239) (lf 7600833263271384809500) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 129206375243915) (lf 8043699252721969889338) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441600868428) (lf 1062924286098292744) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3514795))) (node (node (node (lf 42333143932933) (lf 9297915697060171284496) (lf 42333143932933) (lf 42333143932933)) (node (lf 1548469) (lf 6862972508620426952734) (lf 1548469) (lf 1548469)) (node (lf 14631485652) (lf 725157614727577612) (lf 14631485652) (lf 14631485652)) (node (lf 13872528070709319761976) (lf 882783596854001678) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86321931657363) (lf 6346436649659320827928) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980091037) (lf 7379481348182792060968) (lf 16980091037) (lf 16980091037)) (node (lf 14967070923) (lf 10804838426) (lf 14967070923) (lf 14967070923)) (node (lf 3326221) (lf 891795194289471510) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 9150503878454858579992) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 179226167328839) (lf 8043618181331607306286) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105565) (lf 141302814392424) (lf 2105565) (lf 2105565)) (node (lf 3522871) (lf 909834881834975282) (lf 3522871) (lf 3522871))) (node (node (lf 3959808045) (lf 7600878299267658596380) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082829) (lf 8855392028460266979400) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438094895) (lf 639588116256112652) (lf 69826438094895) (lf 69826438094895)) (lf 3408241))) (node (node (node (lf 918828892453707914) (lf 7896026197850478526480) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 104465954168982) (lf 8855256897381701435422) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832804037) (lf 1044923633632083980) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 675621311321653268) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292335) (lf 7600959370658021179432) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 10804936742) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 3355754522) (lf 3326231) (lf 3326231))) (node (node (lf 52228882915343) (lf 9298239960631389061144) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729796874309) (lf 9298239972726016966702) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 639585921796259848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 127551268519986) (lf 3342661) (lf 3342661))) (node (node (lf 3288719375) (lf 8855337961075482624028) (lf 3288719375) (lf 3288719375)) (node (lf 8707854107422429315212) (lf 9372062994310682837068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 8559964867118130970636) (lf 140203773452463) (lf 140203773452463)) (lf 3391869)))) (node (node (node (node (lf 40133315338245) (lf 9297843639466133225488) (lf 40133315338245) (lf 40133315338245)) (node (lf 7583703087) (lf 9371909845535072895004) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 9372026973210245202010) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 891789699952721932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 44531361898509) (lf 9372080975723843518480) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 9298059819944828796958) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 1071945231530573838) (lf 14430036119) (lf 14430036119)) (node (lf 1056881) (lf 882786895388885012) (lf 1056881) (lf 1056881))) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 2105535) (lf 9298239969427482083368) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 130852689133618) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 1062977062656868378) (lf 3522847) (lf 3522847))) (node (node (lf 1319071) (lf 9371657643955939688476) (lf 1319071) (lf 1319071)) (node (lf 8560262142083443769480) (lf 7896161326730020814902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 1062924286098096136) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391829))) (node (node (node (lf 109962438312073) (lf 6862900443329807499280) (lf 109962438312073) (lf 109962438312073)) (node (lf 16174686353) (lf 7822176178857304195102) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 88519813251080) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 8781325797102559870990) (lf 8523817079) (lf 8523817079))) (node (node (lf 1220755) (lf 6715326495137909162008) (lf 1220755) (lf 1220755)) (node (lf 4094074909) (lf 9371909846634584522782) (lf 4094074909) (lf 4094074909)) (node (lf 14564384921) (lf 88520619114516) (lf 14564384921) (lf 14564384921)) (node (lf 3416479) (lf 1071938083094380564) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 7896044216647034552344) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463588810756) (lf 9298122878036193493036) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 729169) (lf 108862456643654) (lf 729169) (lf 729169)) (node (lf 3309867) (lf 1062958370958917670) (lf 3309867) (lf 3309867))) (node (node (lf 1384489) (lf 6862972507520915324956) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 8855419042361449857082) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 130307900154029) (lf 8707745983091911983112) (lf 130307900154029) (lf 130307900154029)) (lf 3309929))) (node (node (node (lf 9887797121271134789636) (lf 9371720687753653223440) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 31339772796951) (lf 7895990176750040891422) (lf 31339772796951) (lf 31339772796951)) (node (lf 14631485586) (lf 1157506477490077708) (lf 14631485586) (lf 14631485586)) (node (lf 17114833115) (lf 1062927584633176078) (lf 17114833115) (lf 17114833115))) (node (node (lf 117108525670547) (lf 6862945483724127797272) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 108862456250394) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 1071939182068645910) (lf 3326223) (lf 3326223))) (node (node (lf 85837127663781805736230924) (lf 8043708241229526974488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023109831) (lf 8855355985369596788782) (lf 127008023109831) (lf 127008023109831)) (node (lf 1777825) (lf 130852689199214) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 107760058925106) (lf 3350935) (lf 3350935))) (node (node (lf 19998916654) (lf 9297978754052024352796) (lf 19998916654) (lf 19998916654)) (node (lf 130306960629963) (lf 9150666034429723279432) (lf 130306960629963) (lf 130306960629963)) (node (lf 1648386740299874350) (lf 639588120819515404) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506545))) (node (node (node (lf 43432789811215) (lf 7600959357463881646096) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 14295802005) (lf 1071945231396356108) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025498287898684) (lf 8559964871516177481748) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1252030385236410391) (lf 6715398552731947221016) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 17114325167) (lf 9150485872852442087464) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 107762944606246) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 129749620146202) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431767) (lf 9372080980121890029592) (lf 52231030431767) (lf 52231030431767)) (node (lf 114912455614661) (lf 9372080992216517935150) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551554600) (lf 666607514997129224) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293511) (lf 8781541999571487998020) (lf 3293511) (lf 3293511))) (node (node (lf 4228243471) (lf 8855355975473992138780) (lf 4228243471) (lf 4228243471)) (node (lf 43435743043599) (lf 9298113889528636407886) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017710) (lf 882782497342177292) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506557))))) (node (node (node (node (node (lf 1196170) (lf 3473791) (lf 1196170) (lf 1196170)) (node (lf 131404458745999) (lf 8043708243428550230044) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929432590) (lf 9372081009808703979598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1071933684510408716) (lf 1974385) (lf 1974385))) (node (node (lf 1216014783430770703) (lf 7600977371862391160848) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3825639449) (lf 8855274911780210950174) (lf 3825639449) (lf 3825639449)) (node (lf 14295802005) (lf 88520215707662) (lf 14295802005) (lf 14295802005)) (node (lf 14093889002893308837950) (lf 81367216111636) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 100615582834835) (lf 7822203197156533583896) (lf 100615582834835) (lf 100615582834835)) (node (lf 499761) (lf 7896134297435675148328) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 141303082745894) (lf 6376087639) (lf 6376087639)) (node (lf 3277083) (lf 111055640870938) (lf 3277083) (lf 3277083))) (node (node (lf 122608365592719) (lf 6715326497336932417564) (lf 122608365592719) (lf 122608365592719)) (node (lf 114912455614601) (lf 9372080995515052818484) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 666607519560531976) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195211) (lf 1071964471373447236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134926082057) (lf 6862891436130552741904) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703081) (lf 9298239962830412316700) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 1071933685047869452) (lf 974899) (lf 974899))) (node (node (lf 82209907429036952849072136) (lf 6862891440528599253016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 33539064487963) (lf 9150503881753393463326) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 81372517711892) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 1071938082557018132) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462613) (lf 7600878297068635340824) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515697) (lf 9371729710346070769708) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1157552660737228868) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 108856349179942) (lf 3309863) (lf 3309863))) (node (node (lf 12081004712) (lf 7822176177757792567324) (lf 12081004712) (lf 12081004712)) (node (lf 181424653697099) (lf 9150548930943806783542) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943819) (lf 891787497707978760) (lf 16040943819) (lf 16040943819)) (lf 3359063))) (node (node (node (lf 111060205011083) (lf 7895918111459421437968) (lf 111060205011083) (lf 111060205011083)) (node (lf 31339638579221) (lf 9297915704756752678942) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948553) (lf 909815644542287880) (lf 16174948553) (lf 16174948553)) (node (lf 8523800663) (lf 1071934784021938190) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 7822131139562495524888) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107381) (lf 9150666011339979096094) (lf 12685107381) (lf 12685107381)) (node (lf 14564270233) (lf 882794047717539862) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 82466727837718) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 7896107267041817853976) (lf 1286173) (lf 1286173)) (node (lf 14228717765) (lf 9372080991117006307372) (lf 14228717765) (lf 14228717765)) (node (lf 1827037) (lf 1157554860163170378) (lf 1827037) (lf 1827037)) (node (lf 3506477) (lf 1062977062656868390) (lf 3506477) (lf 3506477))) (node (node (lf 10920940896786848227336) (lf 8043564128240474112028) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399415980) (lf 891787500929466376) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342701))) (node (node (node (lf 112711552835723) (lf 7822203192758487072784) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258007) (lf 7600869293167915466782) (lf 65424633258007) (lf 65424633258007)) (node (lf 12544200349672429617172) (lf 88520081588236) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 15772377275) (lf 882783600209592334) (lf 15772377275) (lf 15772377275))) (node (node (lf 117110136348821) (lf 7895963151853741735960) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243487) (lf 7822239234749645635624) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 129753177489434) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 8560181045397803286550) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853224588) (lf 7896161310237346398232) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1646665) (lf 9150512897748741242926) (lf 1646665) (lf 1646665)) (node (lf 1917158) (lf 630578717978099720) (lf 1917158) (lf 1917158)) (node (lf 3506497) (lf 108859570569266) (lf 3506497) (lf 3506497))) (node (node (lf 11879686285) (lf 8043618171436002656284) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031)) (lf 3449251)))) (node (node (node (node (lf 1409392645) (lf 5829855753602429288464) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176731410574) (lf 7896161312436369653788) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967695) (lf 9372026969911710318676) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991998988336) (lf 909804095509250060) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 783713206245908618) (lf 8855391997673941401616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639513) (lf 7527172388865490616350) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 882794047180668942) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114718399) (lf 1044916484389945364) (lf 17114718399) (lf 17114718399))) (node (node (lf 118209782161559) (lf 9150368770466037219352) (lf 118209782161559) (lf 118209782161559)) (node (lf 401441) (lf 7896161319033439420456) (lf 401441) (lf 401441)) (node (lf 6376054863) (lf 107762944606258) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 891820483057057818) (lf 3391773) (lf 3391773))) (node (node (lf 999903581619609742) (lf 7600770212876601507868) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 7305586267904576503816) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 1062958371630317638) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001391241) (lf 8855139796094808195088) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 6420223629252828135454) (lf 11879702673) (lf 11879702673)) (node (lf 5436465169) (lf 725156514947497992) (lf 5436465169) (lf 5436465169)) (node (lf 16980287669) (lf 8781316789903305113614) (lf 16980287669) (lf 16980287669))) (node (node (lf 97316511015049) (lf 7895909108658213191704) (lf 97316511015049) (lf 97316511015049)) (node (lf 12752224443) (lf 8043708244528061857822) (lf 12752224443) (lf 12752224443)) (node (lf 5973385241) (lf 141297176690708) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 882786898744475668) (lf 3227907) (lf 3227907))) (node (node (lf 7969714099905612644488) (lf 8855256894083166552088) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2105521) (lf 9371846803936382615596) (lf 2105521) (lf 2105521)) (node (lf 9371950412022486253726) (lf 107762945015876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457321) (lf 130849266090022) (lf 3457321) (lf 3457321))) (node (node (lf 1474732) (lf 9371702679952213475356) (lf 1474732) (lf 1474732)) (node (lf 129206509478091) (lf 9372026953419035902006) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930605) (lf 891787497708077064) (lf 68727060930605) (lf 68727060930605)) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 7600815242275805528080) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622741) (lf 8043555122140730982430) (lf 12416622741) (lf 12416622741)) (node (lf 14430150803) (lf 1157555955245629448) (lf 14430150803) (lf 14430150803)) (node (lf 2039929) (lf 909805195020779534) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 9150296712871999160344) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685058205) (lf 9372080983420424912926) (lf 12685058205) (lf 12685058205)) (node (lf 14832853195) (lf 1071945232067444758) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 1044917583901671446) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025421) (lf 9298059816646293913624) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757857351) (lf 8855256906177794457646) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 1157554862176436328) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 129750291808294) (lf 3326259) (lf 3326259))) (node (node (lf 15637881001) (lf 6862999529118679597084) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 8855365006862502707272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574799) (lf 1062924286769856520) (lf 69826572574799) (lf 69826572574799)) (lf 3309935))) (node (node (node (lf 774704907479523466) (lf 6863008529720864587792) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93696104730989123407757334) (lf 7527091324072197799966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368581) (lf 1157532865769537548) (lf 14564368581) (lf 14564368581)) (node (lf 1144052859522465978) (lf 1062927585304739854) (lf 1144052859522465978) (lf 1144052859522465978))) (node (node (lf 954862087519248530) (lf 9297915701458217795608) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819325103) (lf 9371765736944066543656) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 10805493786) (lf 6241755165) (lf 6241755165)) (node (lf 3326229) (lf 1044917584841736214) (lf 3326229) (lf 3326229))) (node (node (lf 34636696870935) (lf 9298122867041077215256) (lf 34636696870935) (lf 34636696870935)) (node (lf 40136939708425) (lf 9298113871936450363438) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857454854342) (lf 5460875831733246869512) (lf 130857454854342) (lf 130857454854342)) (node (lf 3195205) (lf 111058593857586) (lf 3195205) (lf 3195205))) (node (node (lf 15906218125) (lf 9371783744745506291740) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 9150666036628746534988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 675616912469835788) (lf 140203773485231) (lf 140203773485231)) (lf 3187075)))) (node (node (node (node (lf 1122313) (lf 7600743184681767469072) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 8043744272225569259548) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9372026971011221946454) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107217) (lf 76973733199884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 927837191354310794) (lf 9298239956233342550032) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622839) (lf 8043681222930297585694) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 1157552657113350158) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056895) (lf 891794094777745428) (lf 1056895) (lf 1056895))) (node (node (lf 963870386419859607) (lf 7379508360984463310872) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564857) (lf 8855401018067335692328) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 127554154201138) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 1044943972181000218) (lf 3359007) (lf 3359007))) (node (node (lf 270365) (lf 8855148809891132719132) (lf 270365) (lf 270365)) (node (lf 128107132035209) (lf 7822347328837284118582) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621465768) (lf 882780298318921736) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 1062977063327989864) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92369178460297) (lf 6346391609265000529936) (lf 92369178460297) (lf 92369178460297)) (node (lf 16174686381) (lf 7379454321087469649950) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 725162012505718792) (lf 5436416017) (lf 5436416017)) (node (lf 16644735156) (lf 675618012786769934) (lf 16644735156) (lf 16644735156))) (node (node (lf 7674638256168252850312) (lf 6346391613663047041048) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124061) (lf 9298113863140357341214) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 1157552657516003348) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 8707908119275567382548) (lf 3318163) (lf 3318163))) (node (node (lf 32437673631771) (lf 7379535382582227583000) (lf 32437673631771) (lf 32437673631771)) (node (lf 42336097181701) (lf 7822347323339725979692) (lf 42336097181701) (lf 42336097181701)) (node (lf 778273) (lf 1157552660871446598) (lf 778273) (lf 778273)) (node (lf 3195179) (lf 1071964470836232230) (lf 3195179) (lf 3195179))) (node (node (lf 161631296618535) (lf 7895981168451274506268) (lf 161631296618535) (lf 161631296618535)) (node (lf 129207314800843) (lf 8855355991966666555450) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329504812) (lf 1071931485487251464) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3539297))) (node (node (node (lf 42334217805837) (lf 6420241635954756255760) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058197) (lf 7379481342685233922078) (lf 12685058197) (lf 12685058197)) (node (lf 119861130461330) (lf 1157503178955145228) (lf 119861130461330) (lf 119861130461330)) (node (lf 16712016089) (lf 891790796242960398) (lf 16712016089) (lf 16712016089))) (node (node (lf 99516071190675) (lf 6420223625954293252120) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 7600842277067709333544) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 10804936730) (lf 1827035) (lf 1827035)) (node (lf 3211535) (lf 909809593067388950) (lf 3211535) (lf 3211535))) (node (node (lf 85837127537679366701088780) (lf 9371864807339775852568) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393167559) (lf 7600959373956556062766) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810593) (lf 1071986464491683948) (lf 1810593) (lf 1810593)) (node (lf 3359035) (lf 1044942872669356082) (lf 3359035) (lf 3359035))) (node (node (lf 163831125229612) (lf 7896026204447548293148) (lf 163831125229612) (lf 163831125229612)) (node (lf 121509793849541) (lf 9298113886230101524552) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740367253582) (lf 7305550241306580729868) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3441009))) (node (node (node (lf 918828892453732493) (lf 9297978747454954586128) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12349530262) (lf 9150404802561591132190) (lf 12349530262) (lf 12349530262)) (node (lf 1810645) (lf 1157552656979132428) (lf 1810645) (lf 1810645)) (node (lf 1711438235534458972) (lf 7231799298206673846292) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 47830836387863) (lf 7600833261072361553944) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292319) (lf 7822320299542938452008) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 8657453094) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 107756703236122) (lf 3408153) (lf 3408153))) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 52231030431771) (lf 52231030431771)) (node (lf 57730333745221) (lf 9372026949020989390894) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129453998121) (lf 5534689829625983565832) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162439) (lf 1071986461069115442) (lf 3162439) (lf 3162439))) (node (node (lf 4228243495) (lf 9298059818845317169180) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407143362735) (lf 675616917838544908) (lf 131407143362735) (lf 131407143362735)) (lf 3416479)))) (node (node (node (node (lf 22541666164741) (lf 5829873768000938803216) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288703017) (lf 8855419025868775440412) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491791) (lf 9372081016405773746266) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107210014896) (lf 909804098462236684) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 26939175854089) (lf 5829873772398985314328) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416524441) (lf 9371846796239801221150) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962077846) (lf 1157555955648282638) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2105599) (lf 891794094777843732) (lf 2105599) (lf 2105599))) (node (node (lf 84628054252200188107210772) (lf 8043591147639215128600) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548473) (lf 9372026945722454507560) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 141303216980018) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 127551268519962) (lf 3162407) (lf 3162407))) (node (node (lf 1319069) (lf 6420223628153316507676) (lf 1319069) (lf 1319069)) (node (lf 8560262142083443753096) (lf 8855392018564662329398) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1071931485487054856) (lf 16040960235) (lf 16040960235)) (lf 3424597))) (node (node (node (lf 900812294652559497) (lf 7379409277394614468624) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 32439284441139) (lf 7895963155152276619294) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948559) (lf 882794046778015752) (lf 16174948559) (lf 16174948559)) (node (lf 8121147447) (lf 675618017350172686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 6862900447727854010392) (lf 1237139) (lf 1237139)) (node (lf 8389107765) (lf 8855419026968287068190) (lf 8389107765) (lf 8389107765)) (node (lf 14564368585) (lf 88520752676886) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 82465922433046) (lf 3449251) (lf 3449251))) (node (node (lf 1270046982769180699) (lf 8043618169236979400728) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1459212463857246212) (lf 9371927868729675431980) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056857) (lf 141300532691014) (lf 1056857) (lf 1056857)) (node (lf 3326251) (lf 1071965570347876390) (lf 3326251) (lf 3326251))) (node (node (lf 26940786663433) (lf 7527055294175667142684) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995018) (lf 9150566947541339553850) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 139104396091597) (lf 8781532959386884407304) (lf 139104396091597) (lf 139104396091597)) (lf 3342697))) (node (node (node (lf 95117487743115) (lf 6715398548333900709904) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772698647) (lf 8043564129339985739806) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1157507577001721868) (lf 1744981) (lf 1744981)) (node (lf 16980467931) (lf 1071934784022134798) (lf 16980467931) (lf 16980467931))) (node (node (lf 117110136283283) (lf 7379454317788934766616) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341883) (lf 9297942731852075089960) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 141300532297754) (lf 6241869909) (lf 6241869909)) (node (lf 3408145) (lf 82471291338774) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 8855364980474223640600) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570236615) (lf 9150503890549486485550) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 141303217045614) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 909835981346619442) (lf 3375425) (lf 3375425))) (node (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 9298239987019668127816) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192090831) (lf 5534689831825006821388) (lf 132507192090831) (lf 132507192090831)) (lf 3539313))) (node (node (node (lf 43433863553039) (lf 7822320286348798918672) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 7527109338470707314718) (lf 3825655861) (lf 3825655861)) (node (lf 1745045) (lf 88520082243596) (lf 1745045) (lf 1745045)) (node (lf 2072813) (lf 8707538824106122330132) (lf 2072813) (lf 2072813))) (node (node (lf 1252047977422454807) (lf 6862972505321892069400) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 17114325151) (lf 9298059825442386935848) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 107760797122598) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 130849265991706) (lf 3522841) (lf 3522841))) (node (node (lf 52231030431759) (lf 6198817663272125448220) (lf 52231030431759) (lf 52231030431759)) (node (lf 119310502125765) (lf 9371765743541136310324) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598065704) (lf 7231790284410349322248) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342663) (lf 891820486278299716) (lf 3342663) (lf 3342663))) (node (node (lf 7449468943) (lf 9298077833243826683932) (lf 7449468943) (lf 7449468943)) (node (lf 61029271330891) (lf 9371900865823608832078) (lf 61029271330891) (lf 61029271330891)) (node (lf 8855513644349823500462) (lf 76969169698828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539325))))) (node (node (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 104465417232526) (lf 8855364982673246896156) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967755) (lf 9298122900026426048596) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 76973733101580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387275) (lf 9371864802941729341456) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120639541) (lf 9150422816960100646942) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 88520215805966) (lf 1761367) (lf 1761367)) (node (lf 14093889002892771967038) (lf 882786895388688404) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 118207768879251) (lf 7895990173451506008088) (lf 118207768879251) (lf 118207768879251)) (node (lf 1056829) (lf 8855364989270316662824) (lf 1056829) (lf 1056829)) (node (lf 6376087631) (lf 130852689133606) (lf 6376087631) (lf 6376087631)) (node (lf 3293467) (lf 127550328553498) (lf 3293467) (lf 3293467))) (node (node (lf 855771900802154638) (lf 6862900449926877265948) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 128107668906183) (lf 7822257256844736544822) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915945) (lf 675614712641273864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244363) (lf 8781560015069509140550) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061028098951421956) (lf 7600761199080276983824) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 88520216551438) (lf 1712209) (lf 1712209)) (node (lf 16980582613) (lf 5534689832924518449166) (lf 16980582613) (lf 16980582613))) (node (node (lf 82209907429036952849055752) (lf 7379400274593406222360) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124059) (lf 9298077834343338311710) (lf 4094124059) (lf 4094124059)) (node (lf 5973401625) (lf 141297176494100) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 81371779710996) (lf 3187075) (lf 3187075))) (node (node (lf 119307280507017) (lf 7822239225953552613400) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 9371765739143089799212) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 1062957275004371012) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 111055640870950) (lf 3326247) (lf 3326247))) (node (node (lf 12081004712) (lf 7895963154052764991516) (lf 12081004712) (lf 12081004712)) (node (lf 181425459003467) (lf 9371909859828724056118) (lf 181425459003467) (lf 181425459003467)) (node (lf 1925323) (lf 1071931485487153160) (lf 1925323) (lf 1925323)) (lf 3318163))) (node (node (node (lf 1155085) (lf 8043492064049366286352) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 6862963501421172195358) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027399313) (lf 1044923633363648520) (lf 14027399313) (lf 14027399313)) (node (lf 8523800631) (lf 78068681326606) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 7895918115857467949080) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 9298239963929923944478) (lf 12685107373) (lf 12685107373)) (node (lf 16711884953) (lf 909815645481811990) (lf 16711884953) (lf 16711884953)) (node (lf 3383707) (lf 882787994900414486) (lf 3383707) (lf 3383707))) (node (node (lf 15944730714125) (lf 8043681219631762702360) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228750533) (lf 7379517380278345973806) (lf 14228750533) (lf 14228750533)) (node (lf 1827033) (lf 1071967772794011722) (lf 1827033) (lf 1827033)) (node (lf 3506479) (lf 1071984262045827110) (lf 3506479) (lf 3506479))) (node (node (lf 11879653513) (lf 8855220867485170778140) (lf 11879653513) (lf 11879653513)) (node (lf 59928551710733) (lf 9150503904843137646664) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930401964) (lf 8707773004689676255240) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3211631))) (node (node (node (lf 95118293082253) (lf 8855220860888101011472) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 8043591150937750011934) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531274456747122708) (lf 88520081686540) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 139654890078426) (lf 891790799464349710) (lf 139654890078426) (lf 139654890078426))) (node (node (lf 810733705035423890) (lf 8043537104443686584344) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8523341871) (lf 7896026211044618059816) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 141303082745882) (lf 8389369941) (lf 8389369941)) (node (lf 3178773) (lf 891795197510860822) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615890572) (lf 8043744270026546003992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 9298086850338686091310) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 1044946171204288562) (lf 3522881) (lf 3522881))) (node (node (lf 15906250925) (lf 8855274910680699322396) (lf 15906250925) (lf 15906250925)) (node (lf 130305886822541) (lf 9150512914241415659596) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735759) (lf 7305577262904345001996) (lf 140203907735759) (lf 140203907735759)) (lf 3473785)))) (node (node (node (node (lf 4630618117) (lf 6420151563962208682000) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176731410574) (lf 8043735265026314502172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 9372081013107238862932) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279995991730552880) (lf 1044912086343630860) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 927828394321764490) (lf 9298113855443775946768) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639157) (lf 7600959365160463040542) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856315822150) (lf 891801246435426318) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 17114587327) (lf 81371779514388) (lf 17114587327) (lf 17114587327))) (node (node (lf 819742003801809042) (lf 9297942723055982067736) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1056817) (lf 8855392010868080934952) (lf 1056817) (lf 1056817)) (node (lf 8523604055) (lf 108862456250418) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1044942872669356058) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843072142) (lf 7822131141761518780444) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 7453160220494521352200) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457357) (lf 1071965570885075014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187435657) (lf 9297861653864642740240) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 6641584558137745408030) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157502079175065608) (lf 7583965261) (lf 7583965261)) (node (lf 16913465556) (lf 666610818095415310) (lf 16913465556) (lf 16913465556))) (node (node (lf 114908697059465) (lf 8043483061248158040088) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548349) (lf 7896161313535881281566) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 1157532866306408468) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 8707754996888236507156) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161576596) (lf 9150404799263056248856) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2105505) (lf 8855355984270085161004) (lf 2105505) (lf 2105505)) (node (lf 778333) (lf 141300398473284) (lf 778333) (lf 778333)) (node (lf 3506473) (lf 7919255590) (lf 3506473) (lf 3506473))) (node (node (lf 30239724216359) (lf 6862963500321660567580) (lf 30239724216359) (lf 30239724216359)) (node (lf 113813212455051) (lf 9372062982216054931510) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722466349) (lf 909801896485994504) (lf 62129722466349) (lf 62129722466349)) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 7895963147455695224848) (lf 42333143965709) (lf 42333143965709)) (node (lf 1515701) (lf 9371720695450234617886) (lf 1515701) (lf 1515701)) (node (lf 14698586259) (lf 88519813808136) (lf 14698586259) (lf 14698586259)) (node (lf 13872528070710259286072) (lf 1071934784022036494) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10182981059645284720644) (lf 9297870665461944008728) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12684992669) (lf 6641611585233067819048) (lf 12684992669) (lf 12684992669)) (node (lf 1810651) (lf 88520753332246) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 82471291240470) (lf 3244301) (lf 3244301))) (node (node (lf 51129237069837) (lf 9371846792941266337816) (lf 51129237069837) (lf 51129237069837)) (node (lf 179225630408775) (lf 9371765740242601426990) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 1071984265468428392) (lf 1810649) (lf 1810649)) (node (lf 3391797) (lf 130849803452454) (lf 3391797) (lf 3391797))) (node (node (lf 15637749897) (lf 8043591149838238384156) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082885) (lf 9298086864632337252424) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 1071931486024613896) (lf 69826572574767) (lf 69826572574767)) (lf 3342703))) (node (node (node (lf 918820095555379338) (lf 7379517363785671557136) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 104465954168982) (lf 7600878300367170224158) (lf 104465954168982) (lf 104465954168982)) (node (lf 1777877) (lf 891801246301208588) (lf 1777877) (lf 1777877)) (node (lf 138554170359994) (lf 1071934784559497230) (lf 138554170359994) (lf 138554170359994))) (node (node (lf 954862087519273109) (lf 9371702677753190219800) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819325087) (lf 7379535391378320605224) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 17247944730) (lf 8389369885) (lf 8389369885)) (node (lf 3211543) (lf 1062931983351250966) (lf 3211543) (lf 3211543))) (node (node (lf 52228882915351) (lf 9371909843336049639448) (lf 52228882915351) (lf 52228882915351)) (node (lf 48933166964745) (lf 9298122879135705120814) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 5534662808028219293704) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1062977062656868402) (lf 3227973) (lf 3227973))) (node (node (lf 1062952877965025420) (lf 7896107269240841109532) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707800064226900869260) (lf 9372026965513663807564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407411798191) (lf 675616913275142156) (lf 131407411798191) (lf 131407411798191)) (lf 3219847)))) (node (node (node (node (lf 13745036271621) (lf 7822104113566684741648) (lf 13745036271621) (lf 13745036271621)) (node (lf 3288719401) (lf 8855401011470265925660) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 9298276023513268551766) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107185) (lf 7305793435686459179020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187857) (lf 9372026932528314974224) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 8855337962174994251806) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 1062938032275816462) (lf 14967038151) (lf 14967038151)) (node (lf 1056893) (lf 1071938082556919828) (lf 1056893) (lf 1056893))) (node (node (lf 963870386419851410) (lf 7527082313574408159256) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564849) (lf 9298122875837170237480) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 141302814277682) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 108859570569242) (lf 3408159) (lf 3408159))) (node (node (lf 270361) (lf 9150296715071022415900) (lf 270361) (lf 270361)) (node (lf 8560262142083443769540) (lf 9298086854736732602422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 891787497707880456) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539279) (lf 1071984262582747240) (lf 3539279) (lf 3539279)))) (node (node (node (lf 109961364504713) (lf 6420178585559972954128) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879653521) (lf 7527028273677414498334) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 88519813054472) (lf 7583965201) (lf 7583965201)) (node (lf 16913170612) (lf 7305586271203111387150) (lf 16913170612) (lf 16913170612))) (node (node (lf 7674638256168252833928) (lf 6420178589958019465240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107771) (lf 8855401012569777553438) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1157554856539291668) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 1044916485330108436) (lf 3326211) (lf 3326211))) (node (node (lf 50029859676187) (lf 7527109335172172431384) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953868503918762827780) (lf 9371873825534146887724) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 761945) (lf 1157554859894734918) (lf 761945) (lf 761945)) (node (lf 3244331) (lf 107760058925094) (lf 3244331) (lf 3244331))) (node (node (lf 161631833489447) (lf 8043555121041219354652) (lf 161631833489447) (lf 161631833489447)) (node (lf 1053962173398221003) (lf 9298077849736501100602) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1639378441399271468) (lf 74774709944328) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3178857))) (node (node (node (lf 9887652997286160605188) (lf 6862963493724590800912) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1482901) (lf 7600842271570151194654) (lf 1482901) (lf 1482901)) (node (lf 14363033746) (lf 725160913262510092) (lf 14363033746) (lf 14363033746)) (node (lf 1153058409375531192) (lf 909805195020877838) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 117108257235091) (lf 6641584554839210524696) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341815) (lf 7822203205952626606120) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 107762944606234) (lf 14967070923) (lf 14967070923)) (node (lf 3244303) (lf 1044917583901769750) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 7822347312344609701912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486189767) (lf 8855337970971087274030) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777873) (lf 1157555961956515948) (lf 1777873) (lf 1777873)) (node (lf 3391803) (lf 1062957271447273522) (lf 3391803) (lf 3391803))) (node (node (lf 19998818348) (lf 8043600157037493141532) (lf 19998818348) (lf 19998818348)) (node (lf 130305886871749) (lf 8855401035659521736776) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740367253550) (lf 7453124193896525578252) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3457393))) (node (node (node (lf 1171471) (lf 9371765723749927010320) (lf 1171471) (lf 1171471)) (node (lf 104465954168982) (lf 9297978755151535980574) (lf 104465954168982) (lf 104465954168982)) (node (lf 14832803989) (lf 1062938032141598732) (lf 14832803989) (lf 14832803989)) (node (lf 1711438235534327868) (lf 7305586274501646270484) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 47832447000599) (lf 7895981166252251250712) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325175) (lf 7896107275837910876200) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 17247387686) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 108856349081626) (lf 3424537) (lf 3424537))) (node (node (lf 34636696838159) (lf 9298275989428408090648) (lf 34636696838159) (lf 34636696838159)) (node (lf 57729259970569) (lf 9298276001523035996206) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 666607513386516488) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 129750291808306) (lf 3211591) (lf 3211591))) (node (node (lf 3154436111) (lf 7822338307344378200092) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 7896161339924160348238) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 76968364294156) (lf 140203773255855) (lf 140203773255855)) (lf 3441021)))) (node (node (node (node (lf 22541666230281) (lf 6198808649475800924176) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 9150566931048665137180) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297862) (lf 9298276037806919712880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464107209818288) (lf 8707908114877520871436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 44531361898505) (lf 6198808653873847435288) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622825) (lf 7600977379558972555294) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 88520216461326) (lf 1777753) (lf 1777753)) (node (lf 2105597) (lf 909808493555761172) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107210760) (lf 6863008534118911098904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548465) (lf 9372062974519473537064) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 10805493810) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 129750291808282) (lf 3211559) (lf 3211559))) (node (node (lf 1319065) (lf 6715371533333206204444) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 9298113876334496874550) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 74774709747720) (lf 1941739) (lf 1941739)) (lf 3473749))) (node (node (node (lf 9597722763) (lf 7526983229984559317008) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 8043537107742221467678) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1157532865501102088) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511255) (lf 891790796242763790) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1220629) (lf 7379409281792660979736) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 9150566932148176764958) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 141297310810134) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 82466727739414) (lf 3482023) (lf 3482023))) (node (node (lf 1270064574955225115) (lf 7527172385566955733016) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 117111747322053) (lf 9150666019036560490540) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 1044946175029739594) (lf 729121) (lf 729121)) (node (lf 3391789) (lf 108859570569254) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174537) (lf 7600842270470639566876) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173398212746) (lf 9298140900131284402234) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057627309) (lf 882780301674709000) (lf 132507057627309) (lf 132507057627309)) (lf 3178861))) (node (node (node (lf 112709673787531) (lf 7379481334988652527632) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307680279) (lf 8855220868584682405918) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972254741) (lf 88520081489932) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980467899) (lf 78073244827662) (lf 16980467899) (lf 16980467899))) (node (node (lf 99516339658901) (lf 7527028270378879615000) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228309039) (lf 9371729708147047514152) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 111061479538714) (lf 6241869901) (lf 6241869901)) (node (lf 3440913) (lf 7305793441184017317910) (lf 3440913) (lf 3440913))) (node (node (lf 846764701413179532) (lf 9150512885654113337368) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 126457663258823) (lf 9298077843139431333934) (lf 126457663258823) (lf 126457663258823)) (node (lf 1712289) (lf 5460866824533992112136) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 1044943972181000242) (lf 3408193) (lf 3408193))) (node (node (lf 7315365933) (lf 7379535384781250838556) (lf 7315365933) (lf 7315365933)) (node (lf 130305886871693) (lf 9372026963314640552008) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 666609712409772044) (lf 132507192090799) (lf 132507192090799)) (lf 3252619))) (node (node (node (lf 43433863667727) (lf 7896107262643771342864) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 7600896314765679738910) (lf 3825655849) (lf 3825655849)) (node (lf 14564368581) (lf 141296640376844) (lf 14564368581) (lf 14564368581)) (node (lf 2072797) (lf 8781325800401094754324) (lf 2072797) (lf 2072797))) (node (node (lf 1252047979033067543) (lf 7379481339386699038744) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9371806279240076607646) (lf 9371846801737359360040) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 108862456250406) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 7919157274) (lf 3162395) (lf 3162395))) (node (node (lf 86440483642843358226989070) (lf 6346391615862070296604) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 128106595147973) (lf 8043618184630142189620) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803303) (lf 7453151213295266594824) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490121) (lf 909834884787814468) (lf 3490121) (lf 3490121))) (node (node (lf 61026049777679) (lf 9371864809538799108124) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 9150666037728258162766) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762365821102) (lf 882782497342275596) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93612e814502d603c400d80170032027404f80770012002c00a893720260c5418e9059055a2bbc126904ca027051404b806d008201d40b580f100ee40ec823904d2025416e0ad870f0e261af4360879d0ff611ac33b84ab119e18a44665013862e0b54078905502d6066482288b5116622fc45e82bf05d60bb445d903301e2415474881d104b607f42b7858f2026232a823d04d208d41560cf812aa08f41648238321025622f416281aca07705140b580f100ee40bc81d813920b6415482ec31900ee062417c85470a3e14a4816890900fa256a82dd059205e415682a80e9117e410619f9040a0b3066c0c3503b81e240bc128816b00ee40dc822903b01e240bc1289037062e074482a80e9117e13dc21f833f0b120fac82bc59f0ac94156071902d20a712ec22b5045863201dc0c482ef05f2151c294902d207b24e403e88fca06f0ab48228187206322f40988a7a926f09740b580f1002e006403b800903d240dc49b8315064e0ab40c3904d15df28cc14e88bc926f40dc0f281e902d603c400b801900ee005449b81a3206240f409588b303120bbc28f88db0272239a49bc00915de40dc12e816b01e2413449b50518ac619c2827c3fb069d41361548e90995b0aa46558cad066124de0f48017013a066403b8009000e005482382d5063204ac8248937117a230445c82eb05e213b415d88bb11a2056c13e869520971c4c18886c10ec924de18c818905de147c2948937127a0e8449c504980ca0012823c2ad208a061c09588bca08b066c0cf88bca06f051400a9037049b09340739043853a06aa81fc8ed02622bf281ed031030e0cc44598559205940c60cd819f11652bbe0ee814502d6025c004800b207a2bbc81f804100de0f648188e9aa07f3a7c818c2a9028640c40ec4aef83d209740a2816b01e2006c00b801900ee00545778005008240fa81bc0f1028a40da820c2a91e4540fe1548f26a07b07a40ee814502d603c400d8017003201dc0048015027200140208aef1d3e076439a86ab0dde03ec1328eb295df40f45778315064e09340c380e7053a28ca81ec2ad20560c5481781a3207728d409888b2a0730bac1564aefa05e068c46d813115dd40de12b902f81ce40bc07650358b46409a819ca55026222da818c7050f961ce2817c4c1205934de1d28d3703b104c60cf84c5026140b60cf8130a057066c17781868dab1b543f78784a0533e8c3c250278ad61592812c08520471c84810c7df0dad1a2634a850f0d11407e23e8458a03b1ddc35587850749406e4008754a033168c2b246af8dae1abc39081b4a02f1a5434450158fea1c32809c69b0c1e0c443eb87d90ec5099e1338782a0231fd43e947a590021e92807c7d10f2720043c9500d8e661efe3f687bea01734dc1d3425d84ba0064803c1f718d33ed4353c73503ad099e35387bf0b6d097600c801702d607dc802826704ba09840a2809d0332025c004800703ba0afc803815b0e1a1c4435d86bf0ebe1d0c18881e30d2e1a6c6348075078216cc3df86a70e3a06d2804c2570359401e0b58017003207dc802826104d6077404b81b50e3e1aac3c284e309da0e9c0a280090016001c70a806d0006010474f8f5304ae121407645398e9e1d4435d86bd0ebe1c3c188853902b540160d880fb20071c8c378c7cb0de14006351869f0d3a2dec5ba85ab16c11dee3d3877a9f9f3f3c1d44fff9ff6076a356c6ad00013ff60fb81da8e0700340a0c14100023f3438146b98d721cf27fdc73b1ff30004359c6b50d653fde1d48fe19a6e076a5a6cb4d0b463f827e1cfc3069d3fd635c87269fe71c9c1a98ff18d721df27f7c49b022d3fb61b2836b068634ba3c3c7df0f0d3fae1ec83469fd3051c006805a8283051c0a04fe783f2075a7f2c0b900093f8e0ff81b8969b2d347f0c69f0d3a3f7e7dc86689fbb18946684fdb9aba0fe469e4fd9828e00340684fd78d461a842ae85590ad20e642cd4fd58c4a09846684fd388f218ba366c7ed0d993f46350869f08fa18ba3a4c7cb0e913f3e00087871f9b1f7c3564fcb815200fc0484fb59f4606d266eccdd067134de39d8b518f4e1e225a6c69f0d3a167c2d38fb90cd6344c264831b065a08242b18b5119ce355c0fc8b4d07521e2435a873b1f6a0aa468c4b4d8d461a74194831b07ee0fe469b83631ab2126c665827704d62d342e68b4e9f930fe47e3c3a91f8b0d4c7e1cfad0f093ef61d3833d19bb1e0c3b5c7ed0ed52d4668984c906360cb410486a10d3e2d4466e83a70f061a9c3b5862f08fa117423c8cb91a56004419e4cdd87820f0c6958b5f88f20d1a5a8c5530992158c350869f0aba07e47de86ab0e3e1ddc3e38b5f1f863374317847907d634841e18d1105522d427e1c6a30d420fe40dc81b50bb617641a981bb0c0e192c2ca8d5296bf1a8434f8b5f1f83113c3174b5f8d42132434f8b5f1f77112c3174b5f83f2115c7de86ab0f8e1a7c2ae855306c20d8c1fb83a90bb21e2435a873b03ae3eec2d68b5f1f7f0cfc1f54fbd8e6a1e140eb83a71f771a8c34f85af0b622dca689cd4b0c4a344a7dcc31b06460ab27dbc26b036d3ed67cf8d569f6700fc0024fb187860cf27d7c1b91f4a076a7d6c7ef0eed1cde3ef87369f57126c22d4fa983f23e7c7d3c1b91f4b1cd47d1c7ef0e3d3e861fc83529f3f07e40ed4f9d8aba15647cdc355072d) (q (ReplayFast.packedGroup 6 0x59426d84ff0a02057646088cf20ea1a5c33b84690fed03ee0b58017030e005400580090332027c04e8019003609340fd906f118a22fc078903720d640cc03e88c308760c6c44e819d02ba01ac46084e520ea41dc151907911a20bfc34a825901f61bbc3558701027e142483d88c7096e14842b0507b894211962a184650f561e6e3fa879aa0f310ec18d82d505ee149c45d8561047a130c34c88cca0ef0b5445e813d05d60bc438088bb11a21aac13e86950dde0c4407e87650942143c3d8c6c10f62150a835c2ed20d622f283ac4e5206e0b540c38015001600240cc809f013a006400b801b02d609340fd8307056222f409e82eb05e21c0445d88d10d561bbc07e84a10a1e192c839c5430f5241c636387ff0d0941be81b831302d6005c00a800b0012066404f809d0032006c12681fb030e22740ce84fb01b60594836c061000941ae16a82f305f622ec46890438d2a08f281bc16b002e0054003800b0012066404f809d0032006c12681fb030e22740ce88b320860b3481b816309fe14040d188c1119e22d41608790a06f05ac00b8015000e002c0048199013e027400c801b049a07ec0c3889d20860b340ce88b300ee036407288c5034622d43a083310472232c81b90631182018e27f806302c9418e27285af0e89018e0318004a06f005400b801b01e20064459889d059a068c45a82b3206d1d0634f86a10d46233c46688cb09ce0b0425585ad08d6078c3ce87e50e81410e00a8007001600240cc809f013a006400b801b02d609340fd81871166227445c904320c641a40ce8163066213fc28082311182233c45a82bd0f21418e0b58017002a002c0048199013e027400c801b049a07ec0c3889d20c641a616781aca0cf127c25b84c3097a231c46688c5050e139c12e479189d616c43a2c1e3079a1d143d98790a0c7066404e801702d6093400a80070016002404f8019003607ec0c388b9208622740ce88bf116603c41988231047208ac45a88cb20660ae434d807d1186418c822816509b613fc28088c1119e16c40f1867b0e861f643fc5045833a057482250638d360ae428185270a42234446382e70b9e418c07d86ef0d561c040e9813ca0c709f4325905b8622405c826c75d208f20043ff50458876158425e80bb01d5410e00486930d3a1a7c35088d1119e233415e828704961d3c35d875f06220b74171813d01f61c04818c7ef0ddd37a6349869d0d3e1a8446888cf119a0b9c656c2bd050e31620c3c015001600240cc809f013a006400b801b02d609340fd80f100ee066c0c3818905ea0be417e904505aa0c4c2a285291492058c5468a910d2a08f412b8a62953323fc03e8940926f1904325896a849300140318346847b0ac413e823d062224dc1244a91922201f44b14a8d91f601f44924a6391f201f448c4a49914201f445441fb81e201dc0cf812b205a127c2a3854f0ab2130426284c70976062451a8a9315222a644c4869901be298c14381fb04ba13942738a8d15360b4c198816505aa01ac52482b918b3092c18889378e9e1fd43af425d8d3211ac3cd86bb0f561f842a1848b0c9d07ee118822b149240cc15c824b0e9e1aec3af81fb0621093612e816b01e2005c00c80770012002c003824d126e0c5482c8c5911660a5c6564c598532410a49bc24d04ba05ac078801b002e00640cc80090016001c00a904d126e40c445988bf18b2068c0b580f1206232b66f0814501de12146ff4937802a001c00580090332006400b801b04ba0934078904d126e05ac65688bf208e316645a81ad057e402462c8de9118a13a482d4de9916a418c31688c1119e16c46f490618b3e171a823c017002a03c4826816b0032001c00580090332006c126825d126e32b445981a3208d417e24280e8a08f005400b80f1209a05ac003800b0012066400c801b049a097449b8cad028a039c6f04cad86320514078812b205a127c26084c501da28d454884e90346292415f8cac926f05ac0788077126e40c4459905f208e06b416288bd055241846f1505fa06205140d188b90576417c16888cf0d2e13bc0ad90658e261b043fd8676a0bf068c8328231066231ac82f8c56a0cb31b462d905f890a03ba818c19f20bd24de0a280f1206222cc49b81ad1bc241861289047a06e0aa46fe49378346039c6f182a9126d40c60a280f1205a40c424f84c1098a292454882bf09d232b60ad870f0d7a1e74232424d84ba05ac078801b002e006404e819900ee00240058007002a0934656827b062a0c7482c904711660a5c14888b9117614e41568aee8a730aec29c5047863a0c5414e9047055a28ca656c097028a000c037806d033201dc8268cad0632417c45988bf20c2068c45c82bb20c62314274815b0e1e11a635e879d08d1418e19f8e92a0c305140d1843f01de12f427b833f07320e742b485910c6215942e085a707d5417e095902d20be035426282bb14c541060cf902d0ab20cc2656c145126e0ad482f88b3117e32b40d1904101dd417e0cf812b205a035406b84c5098e298c5488a99050e13a482ec15b04961c3c3f28750a063067c818812aa09b01dc0cd8187208a04e482e4cad926e08c40f48caca08f0ad413d8299053a0a4c5178a310a7308f416b8539049140ee23e80e8a063067c8168559098213140768a3520270b2c1188330926f416481b82c72061) (ReplayFast.packedGroup 6 0x2a3418d831900c6025c03b80090016001c07e83a11d0e377c0d1806d00ea01041f2833f20fa018c00483a1000e03f400a8a8d16aa062400d8017003202740e981f105e63a147418261200a01ec49241d3834632940788a4911ea074c15f82eb05e240dc74243a184ae03f65468b5501ce06b40ee80fd00c600240058e87062e006c00a83a103e2075c39a86ab0eee41bc1fb834f1d111bbe30385d88743005403b800900c6002c74380f1000a001c6ef80410742062400d82750a730fdc004800b1d0e005418b82ff03a20a8c1bf81d91d1214b639e8ff1069d0e8621d83170a4e41d207ec06300122d5407380071bbe06b40058e8701fa41241a340fd800e002404e801716aa2a3429c806301ce025c6ef81ad03ba32940058e87003612f419f806f00823a2c81e81f105da0bcc0eb87350e763a1435586b50dde1ddc3c4907f01fa0dec8278e8881fb018c0048ca506360c6400b809d0332158429684870a3203f407f83a100f608f449c452d8012018c0c480170a5a132474783a904ca01ec45d507f8012018c00584731d0d413607c8924a07b0c6c16a81991492298c15d81530e1a1aec3af8311050e28ac83d453985f60bdc1788538951b2d540c4801b002e01dc54688bf00f223fc809c22b040d2a365aa818900c6006c00b809700ee00240058007002a4134546903d1946329c7438ddf202601b403a804107ca0cfc83ed0770a36148422a5077887641dc2b0503d81e2025c074903d18be318c82cc251066237e41158df704de098447dc8bb00f223ea81ed07d0346416403a4a8da09a03c403b8a8d1946329c809903d06620b1410381d2a07b08ac74181f720fd074e47a903d03a641fe819807b12052a3604b80e9151a318c83eccd903460cfc03a4a8d81e2025c0d1905900ea317c12883311bf208ac1378df704c22a3282cc4bd087e0cfc1ce8cd704a20724198504d81ce328c6538ddf035a08c4817c1e906612d5603180f10016001c00a819f025640b426084c509762d54001845696ab03c404b8701017640ba380c701151f068c0364a55951e01f403d8a54951f2a3c03c8b54953312ec26084568e030d146fd418981e201dc380818895231a143acd04d062109a61928315040d0626134819b01e2005c00c807720b20be40c488d500fa41f44704189833603c403b907d0eb2416417e82f905ea0bbc18d831304d2066c031801b002e02740cc800900162a3454c8a91207a1a5411e8a63031215142a3852502c628ac49b816501b20394124c2491e2506260cd80f100ee06223acd05904d2066c03180f1002e027403b8009000e1d6483ec52903111d6617e82f905ea0bbc16a8199152240f45248695056a054c81b871305561b043ac4755914e253c49a89210d2a0ad40a9870b0e1a1b1c35d87550ebe0c4412d82aaa0f7257c03e890c946f28dc4a750798336062283bc37d084141d6210906f86fe074229cc199151a40f45248a6304fa14e282cc0f100ee4162825c2611d3140de0cc8a9114922a340a982e304b6412a47ac8f100fa23d24bcc6950d3225e248ec0f104e5245e36287b48743247448c83a1122d28de34a87449457164432b47459242245411e893484d303c403b801504d21c0618a90588a0b1af43f1446982aa150c38687f50f550b5e57682e715a109a60cd80f1205a151c0c4424d89ba0b5a0c3d04b02a5018e078801b002e006404e809f033201dc004800b02d609340318315063a0c9c82c8187113a22cc14b8291053e22e445d88cd0d3208f409e87010d561bbc07e826902c60c1e26d84f509f6232446282d78a0a41ea134c199013e027400c8017003605ac126806300ee03c418a9059030e22cc14f88cd00120a5c45c829111761a6411e813d0e021aac37780fd094a09ec13480fa847b0b5c11e42698332027c04e8019002e006c0b5824d00c601dc078831520b2061c459829f119a0a5c45c889d064e0c7413d800900160ae415e82b1116a233c09e815d0a021c0446081650d56018437780fd094a07ec46284e504b907ee06d8004830f0c9c18e827b01e20024005801505320a7414982a112fa28d45188a2f1486131409680e1147612ac07d82b9056228ac09e815d0e0228dc35584e50dde097407e40fb8d32092c3a786bb0ebe1f8418882690c9d018e126816b0036005c00c809d013e0664004800b000e00540fd8187113a22cc45f819d206e0c4c18b831b01f6018c0b184fb09fe140446288c1119e068c45a82c108d1018e07d903706360c5c0b58017002a001c00580090332027c04e8019003609340fd8187113a22fc45980e5118a068c45a806311820c1c234c4e520c6232c222858f0c4616a43a2430780c600540058017003600240cc809f013a00640b5824d03f6061c44e88b3206e03ec0d180e5118a230427288b5060e0acc45e813d05e21c0446886ab0dde03f4287907a80c705ac00b8015001600240cc809f013a006400d824d03f6061c44e9037062603ec06c819d00c505760ce84ff00d6059207dd037062605ac00b8015001600240cc809f013a006400d824d03f6061c44e819d117203ec0b184db09f613fc280815d118903ee00a800b0012066404f809d0032005c00d816b049a07ec0c388b9035a40dc189816b002e005400580090332027c04e8019003609340fd8187113a067483788c501f6))) (q (q (ReplayFast.packedGroup 6 0x93213ec19d122104ae00a80070016002404f809d002e006c0c480fd01a6018c078819900ee04ac0bb817900f6227c183849f0ab212dc26184bd11f224041d0822b033a1c04494896b04fa1a6411e80fb12760abc38547018456067407c892f124e1a6414388fd049a0cc412e892b09ca1c04491490192b223c48264307845603c448083070e2205541d0819d122624a44b58699047a24ec16482ed06621a744b7864119dd244e07c892f11fa244c34e89330c7e33ba489c19d06620bec1768933123e18fc450491189ea2a3247ec2870d320abc62c430784560674478892504fa2444183895f0d3208f449c82c906621a7c47e896092230bec1768963208624e2480c0f11232055447cc91b01f2244c478c2f32025227e03c819d01e2066403b86ab11f210ec44f849f0a8e153c2ac84b7098612f4483890d120a1a64143824d04ba24242728901075641dc1f6806b0359227e21d807902f205dc07881990e22243434c828702aa241c07c88fb11e2227c34f890f11fb0af462c489f833a227c2b048f189ea13ec484824d1209227e25282870d32149c488863f114223f444f8231047223c448582b906221d743af87610d8e1aec35e87ff0e7e1f8c80b81e31523181c32848a1850e1a6445047118d4228aa095c0150016002404f809d002e006c0c480fd01a6066403b88b9025641ac8094307833a1a848348330825722e40ce80f1033201dc355903302560c1c2a79067119e0b4c0b14307917237a421d819d09b6231c1838a2b119a1a64388497d8ffe20043f8430789b6231c45c88bb12fa233434c823d117a0c1c517c2c9133b06740b1497d8b22229e0e88231035904ae45c8de9033a04ac2a3854f20ce233c169904502c911a60ae88c08257067445c8de90256233434c843b09b6231c23487118e220c1c2b04711850e1a64281852711a218fc1738711113e22f4450c2b11521227e0ce82c905d60cc2388c2e7050e1a641188239116a232c15c85cf20b5136e21d819d0a420d542b0839909f6120e27f834688d322e40ce8de90256233434c88bb047a22f4143843b118e129423488c504ba093426d8a8d119111a606d82c909f606740b2800500c206b2095c43b098616441ce839b090a0d540d8845281a70674078812b205a0384069905287430bcc1374187868a0fb207ec18900c6006c00b8019013a0664004800701fa09ec0c383a111ba28d44d08299054205dc570846915f50e8613d8297053a0a7c48a88bf114e120c4a5418781fa09ec0c4806301e2005c00c809d033200240038711114222cc44f807902ee01ec46a88e1064a061c15d88d7051e0e82192c43b06520c9434a86990d3623bc47588e90bee234e2c58620914309ec03b829905260a841348199114201e40bb8acf133a11a456d48a192fa28bc5218a31145a0aec34c82df030d1c4607e8325062a09ec0c48063002e027403b8009000e0a5c148829d053e081c388474380ee09a2388c19911f61c4403c82df113a22e423488cc8e2322dc45088f9121a120e0bb846985761a640c3415380fa01ec45b40fd8312018c078801b002e006404f81990012001c00a80fd02a6237451a89a1205a05e424f84c1098e2bd457d84e90d3211a20a9c0fd0312018c0788017003202740cc809700ee00240058007002a04c4459807902ee05e403d88d511c2054c241470b85da0cc2241c0f11946329c0d581a904520b2c19882f30743236407c88e504a312dc0aac52106aa12720a9c0f10262227c459815302a9074e11481ee82ab317c6318dfb18c206ac0d481b104a208a447383311bf2138c17d82f302aa23bc46c870b04ca41c20a9c0f10262054c21d831906360bcc46c80f911ca12dc29083550ac20e6421084831fd5054e0788131113e074c63688db056a054c38886bf0e8602ec0788131113e074c63688db056a10ec07480050082234c11483a091a7234c03a81e3067e13dc2d483ea98db0b141564b55867e0e620e9c0e701de000c0d6806f04520cfc0e94a8d8a361582355c6ab0a71298e0fb81b51f4a3ff20d8c43b0a3606c483b8561075612f41a34a498a32158251bc5ef0ac9188e35184450c451e266358c6d06611d5619f84f707d91cf62c485648e03146c21d831b063213cc1d5856108420e1c0e846b58d46188a355c07d00f640ca0d8c4f109e60d1a07ecb550312018c00d8017013a066404b80090016001c07e8003036222fc03c88ff0d6a1c0406e86aa8d6b08ac0d6871f0e7a1c7c35a80ee8e3f0bec17682f3146d1ad611583a1890a074a0d8c0fd0006018c04b8009000e06c41d086ab951e377a29cc8c300f2240a0d8c75506360c6407e800316aa0624031801b002e006404e809700ee00240058007035a07741d08e871bbe329403783c107b20f9474586b514920fdc83b83a50a4e1e1429c86ab04b23a0c38f81f703611ad600b809d033200240f881d70e761ad43c483a500f641ac45c4a4985aa06645248a63207a0aec0a984c30e1a41ec35d828711eb1d7c188475581fa000c5aa818900c6005c04b8009000e1d5447a81a300da377c62f80f120b123d65478c628eab018c0048007035a08c41d0873d9946329c8178dde874302ec07e41d399b237ec66b902e81fb2d540c480630036005c04e81990012001c54682d501fa22fc03c88ff05f60bb4179875481fb) (ReplayFast.packedGroup 6 0x2bb40188876863b093434e86a3175a1a7c5d8833f172616ac62583931a990bce126869d0d422ebc3518bad0d3e2ec4349855d0aa60cbc19180bf02c62774329827b028e1f8c2d685ab0d7a2c9c5c986df07ea01a443b82c9844e0ae621b80a6855f089c21b861084f70b0c27786530cf61f84128c7f50fe5093613d80bf0d3a1a8c5d6824d15da08943508baf051609442d486930ab20cbc19482af0ca614ec259861112661f5409986bd002a1cac0e2427b8d3a1a845d7824d15da0a2c1288693055e09ec329427d8aba0cbc196827c84f71a4c34f869d17621a845d78251049a2bb4145827b17421a8c5d682250b3e170c2d4855d0ab214ec25284af0c222e9c5c787d5067e1af42b2872b06b2071400a8398855f1a743518bad044a1a845d7828b0d3e167c2e185c504a216a4349855d065e0cb43f187e70d7a1afc3ea872d0c22071421b801510ee09f603480b684f712ac273865308ce1e6c3f04269848618c2126c6a30d3e167c126425d8f4e1dc2128c59f0d3a1a845d786a3175a1a7c2b98aed049b07ec2e242498fca1fda11ec6c50df907ee350869f034b068c318418989de056a0bcc33f0c5d055630085630bfd04c62b58362825b1c74095c7ed0d9103f63938ff106a103ee24d836281cb1a74293856081a713d40b2409d8a0a1d82031c43f16a9006e18d854b0319006600d80170032027404f819900ee00240058015031203f40ce806304f60ca406980e51166237403c817702f201ec46a88e1064a10ec07d88e30492127c2a3854f096e130c47288eb01f2093446c88e7051e097427288df075641dc1f6806b034903ee21d8329033a13ec25e85610a4e148447788e501f2236414a828f11d6235c31f88a111b60c7481c40e58e860a4406980f102a623ec29c80e500f203e447f8251120d039606981530a720a4447d829f052e0ca418e827b033222fc45c88cd0d3208f457780e5118a12ac07d82b9116a04ac25b88c704ba1394234412b8876136c13e88c7049a2322072c4fb145e13ec14b831d033a05940d6806103f5034e1948077053a0a4c150826901a628d403c8ad281a7034c0ce80f10332131409680e101ca01e456880f902aa2b62072c43b04fa290c51d8a3f02aa1a641268a3c81a7034c03c807b15a9034e516807d1471018e07e818901e2006c00b8019013a027c0cc80770012002c003801500c6034c45988dd00f205dc0bc807b11aa238409581310d261a7c350903f11d6039423288e281cb1a8c47480e518b632bc19f81a911be07b42d58cb6826304c438082490a9e12dc3a0412b81e2235c09586930d3e1a8481f8cad11d504ae46b88dd087604c409588e30492127c2a384b709862394475824d050e239c12e84e511be0eac210842306ae28da124c8e3087609f40aa88e7049a2392095c8dd097a04aa098c699026223aa0aac43b033a14841aa856109060e62098c43b0d2a1a6c47788e90bee08bc469412b91ba10ec0ce84fb0ac2148447280f911b20bcc095833104520692095c2cf0349034e078902d026212ec51a8af700f203e456983a115c5018e07e819d0312018c078801b002e027404f81990012002c003801501a604ac45f807902ee05e403d88ff128208ac0aa82cd055e0cc412482fb05e6253c49080f9128a12e44a58641096a0d1478942af8d261a7c350894d1296329c072846512850926166822b033a0cc417d82ed05e6253c49a89210492252c3208701128612ac47e894704fa10f421c8949127e0abc0d188f2849318ac12442af8566418a124c34504ae3a1a0aac22b033a245438f815506621a4c34f86a1129a32b44a5415585920b4c4a6869707421d12095c015000e002c004809f013a005c00d818901fa034c03180f102560abc44f807b02f205dc078819900ee1aac36386930d3e1a84385824902aa257c4b0895708cb12ac2324249863603c413786a10d3a0924494896f126e33ba124c6a10d3a154c07c8933125e036431f82488e17039465346c784560b340ce80f106620bec1798a2b12f21c2c0aa8963124a257c32082830e02255c25588fd12b613d428c8561087e11144a8895d09ca150c3d487ab0f5a1b1c35d86bd0ffe1e343f1901715220f32385c2cd033a08ac19882fb05e628ac4bc8901087609f4380870b125225ac4b7896512ce12ac49b88fc8e1703e4493824d12551aae0bc807901e206643558155120e1c0448284a10e161a4c34f890f08cb139c232470b887609f4484824d0d2e1a64487862912190abe0cc8077055e227c47888bb0e16230c0aa88c70e2223343218cef118e233434c843b04fa2324126870111891c2e47888bb11821a4c34e869f0d421a8c46888cf119a232c28982e3050619042e690170ffe1b1c3ae831105821c2a460c8f1117608ac166819d06620b5417d88d10a2623e451588cd0c821c0446284ab118223f446484f5149123f634a84dd20e523e6166819d04560cc417d88d10d2a23c445d88c70c961c04462824d119213d406c8249859a067412481649183144c34a843f088a230446584e50b9a150c80b90470f510abe0cc86ab055e227e2a784b7097a1d0622b80d9859a067406c8162855f10ec0aa88c7055e233434c8701118a0934464827d0e821c2e0d188b48e030b340ce84fb060f03940b142af88761a84315827d0c52231446488cf0d2e)) (q (ReplayFast.packedGroup 6 0x5de34e8553065e0c8c0bb80bf0186058c4ff420184e6018a0bbc6a10d3a2fcc25982870d3e2fd415e86a317de10dc1138199028a011c349854b065e0c6c125874f0d761b7437a875f01460474188807701e205dc0c78aa8828b0ae4196832303de1a743508bf30d462fbc0a28571179615cc5808201110e0ae434f8bf50aa60cbc1918b330b5a31e402689ff2012059a100c55d065e0cb401880b6828b0c1434e826917021a845f986a30aa60cbc191825702ce27fc0a28b010b3616542b3828b0d3a1a7c5fa83230aa60cbc0b389ff058613bc0ca855906520c744438201002a007c107c13312a90806351869d17de10dc112869f17ea1a4c196831b038a1ca439586bb0d7a1fcc36f87610faa19ec05283110c1e01dc100820f20010c76351869d17de08943508bf30d261574197832d016e005401781c512aa1cb425986bf0fce194a0a2c69d04d22e0418282b90d3e2fd43518bef0aba0cbc19681a3039e2ccc05b8145110d0c1e1838d0484d31a8434f8268860f09c41318062860b0c8c15c832d0d3a1a8c5f7869f17ea35342d681ef16650bce252865285731a7c351859f0b8509f638687f50de909ee35f87d6828b05140ee85ad009a01d463c424d8d461a842ca80330b2505ee6218c3f06d6312206dc6c50e61018e232869d0d462eb43508baf00c62e3c2b884330d3e2ec43498553065e0c8c31880db164e08842d682c10c221f4c35d87f30cf613bc18389dc81b7036c350869f0d46018c31881a30b35036e34e86a3175a1a7c5d8824d0d422ebc0318b8f0ae235342d58b930b5a2c9c25780db008e01a4035887713ba0c74318828b03462bb206dc69d0d462eb43508baf00c62e3c2b8869f176209346a685ad164e0cb419181ee80c71a8434f862f0aba05ec00a855904fa0e6c2b780db06661a743518bad00c62e4c217869f176216ac275869304f6011c1e6878d0f1e1aec35f87d30ff21844182867a84fb036c126869d0d462eb434f8bb100c62e4c2d5817b002a1a845d7832d06520dfc6a6857303a22bb213dc69d00c62e4c0bd80150aba0cbc196827a81b71a740318b9302f600542ae832f065a036c13dc0b7074221da06dc27d02f600542ac855d073209ec06d427d82f600542ac855d07321a743518bad0d3e2ec40318b930b5609341978329196e04cc499811b199602f424d811284f71a743518bad0d3e2ec40318b930b5605ec00a824d0aba0cbc1968003007e006c67380b5193229e443b816b00f6332c5cc8355022d036e0bd80150ab215741ce856f0d3a1a8c5d6869f1762018c5c985ab01b5018e0bd80150d461a842ae855900c6119419f839d1fae165206ec0410009018e0bd8015049a1a74350869f0aba15642a9832f06520c8c13e80630ade0e7419f8ba10c72095c65b8133126603141794063849a15742a98465067e0fd4126827d1a9a16240bd80150d3a15742ac8553065e0ca419f806307d6010406d8cb7026624cc08d856519960eb407d40db8d3a1a845d7869f17621a4c1e5800501ba036c5be89dd050e09ea13ec17b002a093434e86a3175a1a7c5d8855d0ab2154c2d68527164e09f443b82b907d60fd41ce8041008e01ac2b789dd064a2e8418e83cb82f6005434e86a1175e15641978329096624cc09980d700090c7634f869d17620b0c27786a3175a10dc11381990d422ebc349832f06390c9634f869d17620b0c27786a3175a10dc11381990d422ebc349832f09560c7632987e10fc61aec35e870d0dbe1eb40ac80a30a8605cc03b801b14f10ae634f869d17620cfc35086a3063a2eb20bdc24d0d3a1a845d786a3175a1a7c5d8855d0ab20ae42b7857315da05ec625839d0b5a16ac5938b9303460cfc31c417b8d3a1a8c5d686a1175e0ae42b98aed0ade093434f8bb10d260c942348033006224cc43b8197096610dc0bd8b9309d616ac1d08047014e1b7436f86e10dc61aec35e86bf0d821e3437b87af0fb60f341e5811f0a86183419983fd17323e745d3848b1ab10e8634e86a3175a1a7c5d885ab049a0cb41918c7900a207bc593417b8d3a1a8c5d686a1175e0ae42b98aed006221dc019893308d20c94126855d0aa60cbc191817b07ea0cfc1d0853b164e01340b289dc8a771a743518bad0d422ebc2b98aed0d3e068c31c43a18d3e1a745d886a1049a1a8c5d68c79063b16b431c81a3164d05ee34e86a3175a10dc3508baf0966065c2a9832f0646011c05386df0dc21af435f86f70ec61ebc090811f017e05ec179c16313b905ee078869f0d3a2ec4349854b065e0c6c27782c30a860c440bd818b14f10ae6126869d0d422ebc3518bad0d3e2ec42ae8553074216b42d58b271726149c232831d07d60fd4020804700d201ac43b89dd0332089c27782c305721b7435d870d02b2056c17984a5174e113400245278d3a1a8c5d6869f176216b459386a1175e0a2c1438aed03462df2232c6a10d3e18ba15cc04700d221dc0cc82b887431a743508baf049a312c2348d4d07120e4c3518bad064a0e843ea86bd0e56119425989330066071457644db86a20cec241c76b0ee911a6145828d15da00cc4994465849a312c6a6838907261a743518bad064a0e843ea86bd0fc61a845d786930ca50e86126869d0d462eb4349855d0aa6152c308860b085e10ac21b85cb17262e6443b83f501521092192c225044e) (ReplayFast.packedGroup 6 0x42604f809b01e21a7c34e86a318460b0c27781950d4230842ac832f065204bc07180bf1706055c38786bd0ea2042204fc09b01e21a8c34e85590a960cbc194831b03162b2409b8c1b02fe027a125c09b01e21a7c34e86a318460b0c27786a118421a4c2ac832f065212ac33b87f70d7a1e7423380bf018a092a141c329063609ca125c12f12e9060634f869d09b2169c333409f813e25d20bfc69d0d460c6c2a5809b01e20cbc0c58ac901ea112c60a409b81361aec3f9817d8d3e1a743518c23058613bc3498676821b11e41fa4109850e092a04dc69f0d3a1a8c61182c3032a035c3508c210d2615742ac832f065a1bd43f082691706026c4ba84b3051a047c08e8015018a02dc6068897003e008458e8bdf03462d0402681090bee0e72084c21f06660cfc03384310f21026e04d832f0652156404fcfd1025d026e3f080d70d3a1a843518c210d261574197832d021a3054252809b112e02dc3198123005a00bc58e859b051631d465a8651028e060204dc69d0d421a8c610810d182a12941348b830f561c5c34f8c2309de065406b86930d7e05f4180828b05062c74031817f0212048c56485110a86060c04f809b185d05f63f0869d0d4609a45c186a11842043460a84a50d7e1d7c34f8c2305860654349832306360c44327864300c6042456482db02f905fe19783290ab204cc00a869d0d421a8c61084a50f561b7434f8c2309de0654349803317be10d42a180a50a2201dc00d8ac8821b1a74351826917061d7c34f8c230586065406b86a118421a4c2ae832f065a042c0868ac900c60a0c170831102fe048c05b86ab112d05fe34e86a304d22e0c38b819501ae1a84610855d0ab20cbc1968329026618e435f8897005a02cc319859b00ee32d463a814702fd1afe351869d0d57088c10f8b1d03462d0231cc6a30d3a00bc019889704462c72319c02d005e03820c0c7ab0e2e1a7c34e86a3184613bc0ca80d70d423084349855d065e0cb4321806302122b242888543030201dc04d80b3112d182e3ec872c84fb065c13e46018d421a7c7e945ff8fca1bda2bbc76106210416197803f0035035e06b81050a4f02f400241058d461a7c34e832f065a0c6c01f85ff040e006c5ba8ac900f2225c02f805d00ce17240f185271a09035e34e86a301ae25d42bb81050bfe001435186a10d3e1a74194831b04de18bc03180f7089a30522ffc03f169a3222082c5770d3a1a8c06b89750a960cbc194831b00ee063c08245278d461a74196831b00ee07dc29345f78ade194a04ec09d062115de65f8329063609bc6618fd500c508760cb8121014e080637b87e50dbd041656480f30401040e36087a081af035c10e80f10d461a743508c210d26040c08381051592305403184a50c860a0c170864f169a1fac136853b8d8a1d4a10ec0470d461a7419783230636001401f80df0036289c564821d0d3e1a743518c23058613bc0ca869320ca056210ec13502fb0ab45e140d7865a0ca4191831b01ae410206fc553065e0c8c7e8816281af037c002832f06521564097869f0d42035c06a863281bf0cbc1948559025e02fc34e86a30a960c6c01f818f159205f406f8a2682fb064c023869f0d3a1a8c61186a118421a4c19184ef05860c1438686bb0ebe14ec5a0817d163a0a2c10e831105c20b6c0319039178505f634e86a10d463084019802d17be225c10f817c8a771a7c34e86a3184613bc0c98047060a1c3435d86dd007e0054196831b00ba019444b80670862029c10c8527840e2dd20bec6a30d3a1a7c61184ef086a1a4c25781950f56150c2888c150ebe1b7416185590652029c0518015004205f44ba8311205a0a0c086806289171ecc37d446984361842182c2c302b507ee05d845682f707ec0bd8d2106e23492070c6a30d3a03842b8830481c31a8c34e80e117bd10be351869f0b890f3635186a10d3e164c2b185c487970c743d443ad8dee1f943d643a18d7e1b82192c7d1063b200438a424984921e7213ec12104fa056a107c05d000907ee0bd837703f5078e351869f0d3a078c1078c22860f34646ac832906360c1a182c57716390af669783c31a9503862b98afe81bf1a8434f80e101be18ca15cc69f0d3a1a8461286a3184615742ac839d17ca15c40108c4884431a8434f869d184a190c60c420f8b5e2d120f1c6a30d3a078a0fdc36d1a69078e2d585b1168106261c9834282ef1b14372414582d63252033c69d00ce2c0435086a3065a0ca418d81450b2a159c104827116c2018c0d78d0b0c4a33da0a2c6a10d3a2fcc3518bef00ce2c042b98d170c4a354a033c145008e1a743508bf30d3e2fd43518bef0d26019c5e584330ae205dc0fd8b3282ef08842d682c103c61844808873e80cf0514023869d0d3e2fd43518bef00ce005401888870332089c21b80a70dba1aec39f81771702068c59985ad0582078a0bbc69d00ce00cc4aa803102ee221a033c145008e1a8434e8bf30d3e2fd42ae8559065e0cb41948189110e02d401f806713fe01cc27782c303462e0414382b9017e030c10742b9832a4172033c32f028a154c1918067057206b20c4c1450aa60cbc19180970312068c03a82b984ae058a0c4c69d0332051402386a117e61a7c5fa8559065e0ca45c082bd050e05dc4aa8133017e092c3a886bd0e1e0ae40c489fe85731a8434f80e10c65)))) (q (q (ReplayFast.packedGroup 6 0xe6621f84f30ac10cbe34d860e82cf06740b34307846607ba182c2c30cf10c0629582fd0d210bce2a2854907e10b2625b85210876158215cc59d0c050a2e2a183cb030509a60cc804f09da056a126c0bb203d078e2a183ad023905f602083b882f712ec0974163815a071c01c40fd81fa06da0a2c28b038904261ec8105808201ba02fc6e50ed21e02019c7db005f1ecc371402d844e10dc051401b805a15bc7e8869f0d3a1a846128693065e15642a9854b06520c8c18d801b002a017c1c4810502ce28a40ca802f12f60a3425986530fd21ecc37d811f01e2127413b8304805f1a7c34e83231fa2154c197810502ce28a40ca802d0036017c00a856f0d4230942ae8559065204bc126802f0066158c44d8b210c5e0a2c05e80050212013c5fa83010ea904260318437044e029c37187b30e5e0712082c02d0036017c00a856f1fa21a7c34e86a1184a018c349832f0ab20cb4194831b008e04144bd812f005e00cc44d8b210332089c21b828b014e02f437180050f6600fc39787db040e070c30781f916f50416023801b002a00b42b7869f0d3a1a8461280630d26065c14684b30ca61f8c3f286df020a0b2444d41058d3e1a743508c2509660a3400d8015032e00b42b786930ca61fa43d986fb023e03c402f8389065e15642a5831b0152063c56680f50211017e016801b0d421a8c0e7859a80373f44197855d0ab20ca4099805f028a18041cc801b017a126c00281050221051602f869f0d3a1a84612832f06523f442ac813312f60a34016856f0d2612cc32987e30fca1eb40cb80630aa60c8c0bd814506aa3014215862f08963074283854302c6138c51441458d3a1a7c19783291fa21564099814512f505ee02f85590aba05463008398828b1a7c34e83ae80bf1a7c34e86a1184a0cbc1948fd10ab204cc4bd828d005a15bc34984b30ca61fa43d986fb0d46152c18d8be50b36164c2b4863103460f3413883071762078c5fa805f093a05f202fc69f0d3a1a84612897b09660a340cb832f0aba0cb4078811f0042226c05b805f0a4d00b61918fd10aa60cbc0b1869d0d3e3f443508c2500c60cbc2ae8559065a0ca4300802d02660e744bd8be5057215c40bd889b196a312400d80b5023600fc2938cc8805b180434e869f04d22e1451481950d423094031855d0ab20ca418d8015005a0a3425981450ae215cc5f28b21072e00c400d889b008e089c21b80a70dc21f6437c811f01e205440028105159a03cc13b8bb082a3000c54741458d3e1a743508c25005a12cc1468015145206547e88693065e152c18d8cb50ca603143f48c0f0f661bec08f80f102a20514002844f0316338c60e81371599051634f869d020a00fc566814519c5054634f869d0d42309401684b3051a005451481950d26194c3f487b30df6047c07887e30fca1eb47e886011a4a32d42ae85590a96006c63a83971a6a05445f283670a861224084c49d183100b600a86010d3e1a7451481951fa21a8461280630d260cbc2ae8559065225ec097802d072e00bc019801b11362c840238227086e15cc14580a70dc6126c3d98c190fd20bca016c32f06523f442ac869d0d3e25ec09780150c0209a451486a1184a018c3498be50ae212bc65a8d25002202f4317845d005a2c84112828b0ca61f9c3ec872d038900b665a869d0d3e25ec01680051136338c0848041020a00fc0678d41159a3254373813700f61fb43c183a882f31a8434f8178875f0a0c182c17d17610c0634f869d06460c6c1d882ad0cd9092e2778305049619ea143c49b022108861c0834282fb1a7c34e822102fa30620abc4ef058619ec0ab824b8ff605fe3d9871282fb03dc668401b9f72006a0acc159144627b409d899a82b305f454581371781042663a8ce3028e32d200dc10900361a8434f862f089e0012084c69f0d3a19aa06bc33f07e9026e05e8faa80370cb4191831b003607bc156869f0d3a167c33440878d8a1c6a00dc01b0086154c191832f02ca1a8c34f855d010e158c06b809b0b91035e021855d0aa60cbc19683f100ce035c0f180b70112351463c835f078a0e04694408780863f442a98323065e059434e855d085e0fc403380d703c605fc04480871396018c34e81091aae1744505401b8aa60c8c19781650d461a7c2ae832d063602cc0ac804501ae0ec41d783b30212083400d85c50495006e2a98323065e0594031869f0d3a006c51485ad1371006e197801b0aba0cb405980630d3e1a7414385ad11362dec602804d00fa3152143c0630d3a2cdc5928a4f167a174409b8cea84970cb418d820d0aba0cbc059869d18f232646ab81fd10d6272c0268b2481af1a8c34f80670b92078c06b417f99ce31e40a38cb682fb04e409a8ac282b30c8c18d832d055a0114351869f03de16842e183b10d3a19b2084c6a30d3a15ac2fc40d78d3a0cb41918c7903de035c418805510b5035e02780511371027e1c0803680c71a74351832f01ae154c1918063144e3f440b3409b8c020fb2031c1810d3a1a8c06b855d0aa6092c606806300ce11e41f64063832a1a7c34e86a3184613bc161824b181a027c0be815901ae0cb41918055168207bc34e86a30d3e308c27782c30496303408489750d423084259828d013603c43498329063616a433d87f30d761f84327827300c609941358cf682fb1c4c36087fb02f9) (q (ReplayFast.packedGroup 6 0x250634f869d1f7219aa49fc63b0d09106e35d86a30d3a0cb418d841b0b46081c2fd493b8ebe1c520b2c553064600fc0b244658ae2018c48b86bb0aba154c2a5863b08ca352c69e837118a215947f685a307820fc46ae841f1fb60ebc0f881fd1f963282232c57100c618ec6a586bb0ae21594031863b06ca11942d18d5d126a0fdc1d4878b0d721a7c34e893b0cd60a8c0ed81f91a1524ee35d844b06c124de34f869d126d24e67f083a4926f199c33484c905463fda49ac6bb06bd24ae350869f089a18ba399c3390ed61cca493cff50f79248e2ce85648f6b1ed41d2491b82d6021248cc1ff0369245e34e869f0b3e3f7a364c2510e2912ae25586a30d421a743644915925a03d453949138d6606da373c6e703ad244613d8804895712ac35186a10d3a2dc42e68b78921b0dac19c871b89060d3a14ac2950cad05860cc871b0e2e0e842ff80a506120482075c16102ca0b340754909954e04d44fe490586fa0d12480c0bd08ad1afe35f834e91ff08b405b4059812e016247ec3f9074923ee33b88f984a223d2479c3c3067a0e9c478c45d09921162477cffb03b123ae0a3805b11cf1b3c35647d5839e0e2441f81a906be08d43ea48e380fa029246fc0bd1db5237622e845691b7159c2b248d788ba114a3bfc1dd0efd04fe3588705027d234e0c58094919b0b2c1148330918b18b433748c19ff6075a0d3c1bb034d22ee22086b491730f1c1e18e08916b0f1c1e18dfe914308d430f489f839e06aa44dc5050ca5225e1b68d98910f10f41af488586ee1d6a43bc787074d21ae14b81d0839b0734430c24f0355216e22183b290af078402c483f839e0e242cb47b58f6a1e2a418c6b90f9d20062b4835e8fe7126c07d836108761fca3ffc33d08ba11623fac00b0d591fce1b0845b070e1f823a8c6ad0fbe1e1c3a842f78cde19a417b83ac8fdf0db43ad427988a6121c1a2836506a109d613c831504e91d3e3a7834e8cdb132433646838ce61a0c33347ed88f20d123f3c383070e1f8422d8459092e11d42b047e58f2a0cf223bc0bb08ee11623a8c3650ea11f8e264848708b51f8626784d50ac11f7e3ca83388fb3002435847d78882187a3eac43d0c3d1f2e303857a8f931b6439d47c787260d123e0c6d30ee51ee666e83a48f6f09ac0dc47b58d72075a3d9c37b06bd1ebe2b4837f06bd1eb60fe81d68f4315a43d0434d87f20d323d5c3a50ba216d23d4c1f703711e9e7d381d68f430dfc1b0479d868a0d0c25a84f70ac11e5e091803a8f2b1dac0004791801a3fe23c7c4c9074d1e360fb81d68f03090c0d6477f837606a23bbc3771b2d1dc61fd8fc507491da608d80090ecf03fc37886b08ecb002435b47638b4619c4337868d0d020cc23b0c44301691d7e128867687cb0f941a341a78486069a3aec0091ff11d6e1e1800b06711d463a8835e8eaf1b4439d475583e2075a3a9c1e1078e16da3a8c3f707491d3e1d2836507820d0a3a6c6a90e8b3eb41a847438f2e10123a0c3fb06a51cfe306865184f61c6a29cc5d30ca1092e0ca824a86031a741804157832a055a0a9c1530a710f3625683cc860b1a5c18244698d3611a2329c6990ca5056e0ca815a8d0b1a5434246878d2a1a1a327c6990c9d029e0cc80a68147066405146118d361842090c197024104760cb811c823f065c08f46778d2e19da33ac6970ce9183634d860c80271da400947318f661dfa38cc7b30e311ade3ad86b68e5f1d6c3a647098eb61c22379c75b0de51bb63ad86ec8da71d6c36947078f4e1c1a368c7a70da11cb63ec87948e571f943ce47298fea1d5a382c7cb0e091bae3e586ea8e4f1f7c3e046cf8fbe1b3a38fc7ef0f711b2e3f786ca8e3b1fb43db45438f6a150a38dc7af0a851c5e3d685428e2b1eac2a146c38f52150a188c76506211a963b1831080271b0c00940018d4a000235bc6b700011aa6354800088671a8c35d869d0bf102960cc80a48307064c0c143cb88660f2a1d6c69d07590ece0d083b282f7067c0bd402d833200b2157c69b055d034e0ce80d2816f068405b40b5834202d2059c1a1016505860ce816082bf06740af4165833a05920c7c19b031d062e0cd818a8c431a8c310461f8d46187a30ec6a30c39186e351861a8267067c099412f833e04ba348c69d0d21195e3508656831b066c0c644f589ea03620aec2cf02b91c4e3f2872a8e230c442a189170ecd1c3e3ae83108e1b0c443b487668e1715ac20d83628e0300fc0548070842302a4047420b84160c5c10846fd8c4a3442358c6b100011b6e3ad86da8db31e9c36c46fb891a0d4a37bc1c1036d1bd61a986e79f5a1cd235ec6bd1ab91b963bc86e38fbe1f22370cfa30ed91b5e0dc86b380021acc39246c998062d942e78bfe8d771a742b1869f1fbd0386350869d00c6038435d857517c51b1e08d88dc8d8b1234360c3530d7f00043bb87ef0d511af63128d1c8d771a8434e80e1163d1aae3f787c68d270fdc1d4467b9fe606e233cc6011a5d19b61e083a68ca31734433807b14bd18e64d7804f10ad18ce1e381e10a4d183e12c81b88bef0dac19c4527a0160762257c00d00b112ae2e985d100c51296430888500fe20fa244c07b00fa2972218c16b010a10be0008fcd0dad0f360ca80c5051204821e5c69b044a15d430843b3846602ca1d7c5d9074a2d443e643ad8a3a1a420eacfa503a9) (ReplayFast.packedGroup 6 0x14ae3f9852b07fe10047ae452b9ed60fec7b142fd85fa14ac0c647f39cba39541fc8e568fcf130c25f834482f314640bc47e18c0e16d23cec3c50671059e27f8166852f06b414b81a88ec7072c0d5472d86ee0ce2384c7090f151c5e22286208dab3d7c1b68f548d7b06a416581aa87e710e421143ef87e615441f746bb86da0ce2351c11b00551a861b5833a8d3f136422d4179896e05e2322c3ff0751190e27983ec8c370ea436a80848c03051c61945df8342066c0cf8959103201ec46345b18342067c01a45af8ac6171c2e284410c4116b6222861a8b57149483c458182020d4c379877c8ac312d429080fa8abb13641de455987860e922a9c2ef0a3e062a2a5cfa31f5a0d4432181b68a7f09844894505807e02a4380806f059e2672255c4b90cad10ce2d188da883714dc29e853f05ba23ea1ccc4c7054204ca198c4c7025d0cb62dc85df0c3d0ca635a861f0b024062191c4d9077a000c22c431b89e613dc22c42c980e601bc11980b48037006c466428380361f9a0d8c01b0fe5063e00d87628303006c3ce417b80361f820bcc01b0731059600d82c882a3006c0d840fb80361582070c01b0661037e083817a8037060400d408b87820fdc1dd40678af61dfc2da401b82a2006c06f80e11a2600140bc803f00ce1c5c110834701c21aec2ac8329093603ec23d808b02660442033c0e10d76037c00281790aca259c1968323122e00fc0f7816512960544033801b1a261a8c07d809b0116199435e8c6319d607844848b2e82f3038420d80e10d76006c2ae854b084603ea0a8c0df12ce2544070855d0aa6245c1f586bb0a96108c0bc835e81bf02f400dc01b1fba330a00dc6a10d3e037c00d818f182e250406f818f0d421a7c4ab8acb01c20cb41918917129605443518c1f0b5e2d0c0f7841b063600fc02e8433041a226464e807916ed063e00d8d13129605441e183c101be038448b86a30d420cb419185ab0b62304459f81ef0836063c1108d2b086624ac7d9418f81e2037c0a8894b0ab20ca4816818f01e21a8406f86a302a2252c2d58957158a03cc1418ba8831f1a8c350869f12e216ac4bb401b9296054400d8645031d0af61748686831f05444a586010579054648b855d0aa605440c744338b96037c2ae854b065a0c6c211820d0955063e06f894b0d461a840338bed0a0a2f9c2e685050866038435080df01e21564194818f044240b44a98347189a046c23d8cb88a0b1a8406f80f10ab20ca4070818f044240b44a983430a960c6c1aa8beb01ea062c552418f9296037c35186a117da14141968323122e07bc34f8bf10b5a019c68980e10aba152c20d8909031e2f9c1d284230f0e00fc4af806f015231343fa8d2a831f252c033894f05ce344c06f86a30d422fb434f8bf10b5a038448480f10692152c18d851308561a1c402872d080a01dc03f818f1549253e689894b01be1a8c3508bed0d3e2fc42d680e10a0a0cb4191891703de106c35d831b16ba1ed410683f7007e0d8c4a0c92b000924262e685cf0f69228e28b82e90e21037e350869f01be00147e089408d3b264407988ac8c83261407a88a28bf327e455081351765037e078894f12ae037c34e832d0646245c0f7855d0aa60fc44a58d131f72190435e83c70e2e31fc1a3863f0bf11af6351869f12ea242435e8bb492131a8c34f89090b5a2a8c09a89fa92eb2ca44d881351495190631d8cee8bf3245c2ae855307e2252c0708d13078e1c5c63f822108f619042fc469d92ce1a724b5c97f149a04e452349678836038234ec0e10d76157401f854b08460d8c18d86a10d3e1a74191862f08960ab4335495f8aa60c8c00280bb1339256e03d80790f69255e078854b0636062a4aac0a9006d254648b855d0aa63ecc1f8494f8aba154c48b894b00ce054630083ea80cf006c03340e1969a03840a88d028867168c21941518d761a8c350855d0ab216542c981cf02a103f6246826b01f9251e51e8b0500f6213a49bc1bb03691e265df813514411c5e196832906460c6c38b83c70f120f0c38bc9171a520f1463c45058d421a7c5f885ad1661018e28287168037018c2d5801a926b1b6404247c98f92021237ec04107b20eea35ec5af0b5a2eda33cc1fd0f6917ee1fd84659f860e92070c917128e11942b789170d461a7c2ae85590aa6038430083eb072e17ec2d785b117b917ee351869f178a16b45e445f998ba316c3b48c2e81c315bc2ae855901c218041cb40e18bf61a84232869f0c6203842fc8d3c8bf71194350869f0c6203842fc8d130d4615742a586790bf6172c1fc841f179919e623286a10d3e18c407086070bf217ee35d89550ac917e648b86a30d421a7c2ae85530c762f6c5f085ab0c020fac5e340e18d3a03840d18b2c88cb1aec351869d08ca168c2fd85f903e20fdc49b8d1288cb19e4232855d0a96107c35e8d13126a3f6c1fc86fc926b245c35186a117fe181c4a3467992a2352c4a5846506ca245c35d86a30d4215742a98679129e18041e1893507d6019c5f685650b9e25562d18d5c92a318945a68cf6926b1a8c350869f16ee2dc42d585ad126a0fdc3da494f8d761a8434f869d03e20d841af856507ee168c4a781db05463eec335494f8e6a1cec3558b51074a0f0c37786011a55252e48b89479ab2189468c441b8d761a8c34e85a3083617e2232c4650992))) (q (q (ReplayFast.packedGroup 6 0x10dc0a5811d05760afc0a4814d16fe2cac10e801f03462bc20a5c19f127a068443c819b15060674174817102da0b94170815912122d4c5c48aa3002a007c1158af0823b05cc21b82270e220c440a5814f005e122c016816b023905ce113817502e605bc188802f09162322077c2b30186067c49e819d034221e40cd8a8305b603bc144828515e22dfc2c6821f1776056421b8517033e24f40ce89e503362a0c0c8862b0c522ee43c484e9095a24ea159c0c303362a0c0ce855f06561a6c34a8697177605643c486590c3e056e2f0856481df030c19682db01de067c49e819d13ca068443c819b1506064418888f5091609441598af1003e0f340ad8bb88567030c19682db01de068443c858d056610dc5dd432d83362a0c0ce82e902890b6e0ce80c313ca066c54182bb05862dfc31487888567067c49e819d13ca066c5418191062223d4245825102b62ee427484ad018a1c440b7811c82b7189c3c484ef0ced03be0d088790446089c578858d1775030e0d0819b0322221c0778135056a211c061853d0a6e12b425884b315622a5455f815b05660b6c3868223044e28fc2fc8abc85b7066c142862b14cd0ace0cd87fd0c4e1faa0adc19b033a0b740a2c21f02b1030e0cd80ef026a068442382b5110e06740618a3f003e088c14482b302b2056c55e8437043e2afc2b98145014e226c36f41458512088c00f814702421be4305814482b706840cd88470322157c195861f0bce056c556809314ba10b424482d9184e1a92159c887051206840cd8135108e088c00f82b50322157c195869505ba0acc3868311028e202401780a70a6610dc3438abd0b96187a061c19b01de04d444380c3051a0a1455f8a67043e18a4335421f8ab61534193831902cf059c32b40c381de04d40cd819d01860b6416e8a5d02b205fe0bf821f0bda19ba10fc32b063208220bfc54d06321964553869082b7157c19585e90c3d030e07781350342066c423819d0abe0cac061821f0432089c4b58a5d157a0cb430f85e90ce1030e07781350336030c53388870342211c0c882db056a15dc2ff8311005e16240bf870d0f461ff4415862d156213a413440c3832203bc09a82db056a15dc2ff88870186056c0904269818a0484134846b002e1f7a415c0ef056a04d40cd88af0fd719dc56045f98abe0cac2c786b48b13008421a83558242051c05342db83361a6c34c8abd0b1a2afa0adc19b01de04d40d08847110e157c1958021152a056c34d83291579056e077819b026a221c0d0884700422a5400a80c3056a156c0c8819d0abe155438683110f4605fc13485f902b62ac419f839d07d61624152c5a70ac9056e2af855509d2056c02383f5066611aa077c8870342066c0c8819d033e264c41582db1542288415286290c4e273c0778a0f05620a1406384ad18520acc4d4858d143a089c62c42b3803e088c4d78120854b06745508a210336264c16d88870abe0cac50f828d09662a9435a8a1d127e19641aa82b305620a944db89cf034626a42b98d1486ab06740d0882b086e089c259828d0d320644386870f06221fac18e802f0ca623ec2b889f1123a06740d0882b0336264c2ad855f0a2a14440b98a05142a02941aa8015073524762a683190d2206740d0882b0336264c193863d13ae2a9c4e2891d05212a9e2f98564927f06740d0882b0656157c4438a1f051a12cc55286b5143a089c34c819b13260b6c0c881590a2e0a9c3868809127d2a960ce8a1f0d32066c4c982db034220ac0c8855f065615bc21986530c3e1fac50e82270e1a0acc15889b7139e2a8c338856303461652551c54d0632059a550c6730cd619cc2a683190d22168c3374a8783222a824f4c1a1033620ec1138a84917b066c0ce8a87026e27a2452c19b033a067c452813711792a863d887e90c9d23260168147023922be09a84ef1581221e0cd819d033e232409a88ae8b1b157c195858d0d691a9605283a10d4905461ec86fd077a221c0a88342869b0fe41a2834706ca0f0480e834c952313040994a8f83fa17620b3c4330d2101ae0358166890308cc05b447f88fe120407d461b87fe07fc30d4a8d86c210ec1b147c98f92076a545c3bd08720efa539c59f0cfa19ba52fc4f307e110f62f1843d0c411aee00586ba949f0ffc7e74a4d87b20ee22b0c4390636116c2b08458949311b41a24a478b4a0efa521c56906fe165a51bc55f0aaa0fac515c1a1033a01ba511c32703360c640cf8271021d27fe0d0819f006d27e60cd819f17462adc079896893db066c0cf8ba7157603cc4b749dd8ef60d3a4e5c1a10336023a4dcc1a10336104404742878336067c05e8286935f17fc2bb4979858619da4bbc12b000125c60ee807492cf34343128d2c92bf030c12049578342067c0dd801f007a30b24a9c1a1033e2b8c490801f10dd25461bb836b1881253e0f681ac92970e241af43b3806a00ec22383b2908b21140798818928334041358cc6926b0fec360492b807600d425b844701f5245e1138437065d242614684b3023e080610080a4852301e4172818284570a4411581d091f70a3432748cda0560bbc0c684990a3e116a0f5c3d9068507a625e84b506c1079e0f581e701c107960f281e901c1231e1e183ae910f010c20883ba8c47188c44386b4913319f433448058b4a105c1dd46ed8dda1dca3f9c9350f99) (ReplayFast.packedGroup 6 0x17b624681008bd70dac00887de8bd310040fe816b0f91179e3128da88ae30db42b845d587821f7a2cac73b03b1164e360848708a5164623784528b1b1cec3c6458988021b022bbc2a903b115c638d86ba8ac306ec01a455d8c4a399a2a5ce530a871894732453d8c4a39aa0bac0a912aa05d401c453789c600d217cc00305f114ce0fc88c08a171e540bf4509867a1db43b786ab0e4e175434185b285f302a47e5808f03170be40c5450790ee1dba271d055025e131401c407180da01c427f899c89c30fa407d44df87861d42039c06d0ec201ca26ec3890075132e0ce81a100d90ba60c982e8896713d403943d385d60382191c3d30645124e1b6835089171dcc19d44898a3e41e2242ce411c8a0fe471f446b9c6a0aa471840e7833e0674073441b8552076a1e6c4f109ee0ef21aac041080e0f4c1dd43318926115a196c4d9056215841df432987120d82191c3dd01f50c161e083650fbd0ba634a88a2828b1a6c0a240d78332035a16ec5690fa906c62b481b082a301040a8418f805a063a125c2c3049505ce2b381728067089c0194159843605620abc69702ad03be21b80ee85b713bc4bc42bd890a0d1215dc38f14910ace0208a4c8563169c2ae429d83c2075a146c5a7064509a62b4883e847b13bc182406b859e01aa115c0431371087e2b4894a843b0a8419842038a9615f20bfc00b06ee0cea0bac29d025d05ce3098594814710040ff867a806710dc051803301dd05c6246835082db08a4103416783da06a20acc5d1065d053e2f886908297003c3f24145886e1944157402d94e600b209dc59d11b504e620b8a4681df089c30640d7844e10dc39f40c78b4201041ef83bc8187073c0d4402d805a33b43128cd480c70ffc33c402d805a059c0618063027604e4016819d0336052c4ca85a30aca06740d0819b103a10dc113819f113a156c19385670ad617cc2f886571302024c4c6899700fa327c6478c93190e15c42b9854b01fa1aa400b8908805b153418c869120a2031c0ce80c300c604ec0d0819b027220740a58995086e089c34d819f113a0644016899909c20adc33b87fb0f6212b4259898f132e18ac10f898302b20a1420d402d818e06740618063027606840cd8139103a052c4ca8437044e1a6c0cf889d032200b4314862d132e263c2b2828d0966137432c87b102b20b741538310805b155419080c7033a030c031813b0342066c09c881d02962654113869b033e22740c8855f06560c644c182b1050a05b40ac867105ba169c188870d005e202434385cf1302083403b802d008e0fc40f7898b00a225aa063c0c3033a066c2a683190a1205643488063018604ec09c819b033a14240ac850701ae2632031c1a10336157c19580631076031c21b8435150a0ca453d40c78336018c06188a5033a261c06388bd096603bc2718191028a056428487b10fd218ec47d41458a9a0c6434880ef0186229406388bd0966066c0ce8063130e138c0c881450f621fa4146855f0656053c35a856f0ca5053e0cd806301ae29fc2e580ef0186229406388bd096606744c384e3032205142a1823d02ee1b0c3c9828d034220ec2ad855f13d210cc2c4814f14f600541cd83490ad6101403e8a530bda15920a7c23d02ee0d520a2c0c30336018c2838a7f02da035e2f585f10ac9031e077819b00c6030c0ce814f01ae031c284814481df066c031819d0abe0cac34d8695150a056455186b481af066c031819d018622942ad8327095a12c45408a7b043e056406b865701de27a40cd8a85029e068441d832b063215bc2c88a33003e029c01787db065e172c2e7820914a5035e0cd81a1107606744c3855f0aaa011c02780d714f903be2af832b01dd053e0cd81a11076157c1958437086a2a1453d80ef8b161ad2063c0c303360674031898709c6068441d88a50322157c19587b10e2a150c3fd90150f3605dc11e80c7150a1ad42c6858b146629ec11182890b11031e061819b033a018c4c384e3034220ec45282270336068441d819d130e25e454486270c522a045308285057616241344063818622940d0819b0322067409b850b104a03bc0ac86950296279c21b817100c622f4313862913c6273426e84ad018e1c543cd846680c7155407786710b4e158c0d0819d018604dc412814b13ce10dc0cd81590d2a142c452855f051a12cc0ba80630ae2277c0b9819d018604dc0a589e7033603bc0ac863b029d018e0c88d3f0ca6132c03141758c9a06840ce882513ce10dc0c8855f0aaa15bc2c986530fd21ec40b9c4df09ba27847df89e282e303bc33541678b4619c20a5c55f06560522077c19d018604dc2af832b01de05244f340ef81de030c2ad854d064e0c640a5816d02e2059c45e41718b9606840ce8137104a26ec03c8437044e1a6c28588a5032212cc0b887b10d86150c3a387db063a05dc101832f052202942b980f3036e005c3594171833a156c0d0819b0abe138426e89eb13c610cc32c85650ad617c40498c930ae211e41cb89de82db153418c86908297153418c814b0d21053e06188a509660a340d0819d026e209421b869b0a162a1a0a5c5ed154d03be0ce80c3026e066c17482e502b205fc4dd40c38186157c19580ef1776052630f84330d69047628b82bc81df067c061893d01de2ef4259828d056606744f281a110f2066c5418191044e)) (q (ReplayFast.packedGroup 6 0x209435845ad801e3fe227dc6f102010b2627d82c88b33169c1df4087a02e060c043880889bf07743c080d085bb095c16e900888c3003c31342dd835607740dd8c68843b07e40eb877f036903560e7838901aa087426e40d5839e06ac06a84dc843b08742cc406780ce02ec23082dd0ad23adc312871a85bb0a9416e444d86320c9c13942dd889a406403384610cb202ec2d482dd1aee002c2d6444d88c202ec05e80670b52113473c8e7b0786137c4c585dd05b9137e0058750889b118405d85a9089a137c005861d0c46177405d86299af618946c245dd8bba1592311c2dd1b05187623080670e3602ec30e44df88c202ec26f88790f11113623080bb00ce16a42e5844d0016188c75082dd1af5188e226800b0b96118405d85a90c460b741ba8d78889b118422684df0f11188e23080bb00ce18763128eb68b67189477844618b66019c230861d054916ce03384610b6618762b585691ee218947cb45b38b66118400885650b46137c7b545dd843e177413445b388c2004431285650b46137c7c9446188c2019c30e85b30549187600880670c3a15a431189371e51188e2b480bd0c4a3bb41ba8f488c3b0a94230c01108c216b603385ad0b6715a478386251e3916b626f85099e0a189478c446180ce004405e84610ad2142476b8f291ee63d9c13583c30d6e26bc354878b1f460e942e881b88a1302f43128eed1f223d241e186b704c214fc354878b0f8a06ec7d181a9037207743d544618022118426f89371e4d1186008844d89be18944c3862506ea3d0a218c66707fb0bc434843ef84a606b21b9c6370c5e0a5e14d84aa82bf3b0c1308efe80cf057c03380bb052e169c2b2856b1d4a189475d4297817a02ec0af806700060a942b182970df23a9c74881f90f6e136439083bf0dc621da14bc6251d1e3a041ba8e9882bf0dcc033800307de158c2b582971a36057a1f7c2a500cd0dce033862500060a942b1856b052e356c0af42978022000c30382b10782158c26c83bf07ee0d6c229845d0a11057e26c83bf15160d6c207845308de2322033c15f052e1e241e186f901e215bc2d4833301763a144aa8d7b00ce15ac7528e9104ea3a9c303826b0fe626bc715800f1bc611841c285ad06e62e442a283ea80cf02ec2b280670b463a92033c0bb0df2181c03384971d4e3a441b9c60701763a141e180f10fe61dbc0fc8e2b001e002c1d78de3130635ea14bc15f06e6189405d80bd052e15ac74c8e811d1e0dd475d42978176189414b8607206a3aea14bc56501760f0c312856f0b52000c0338497089a12447478cbb0552252c0ee81e1035a0a5c0d48deb04a6195c038862f046e19fc32f862301f6110c5da406787860d841b1836507ee0e943c287830e3e1efc0334375855209847d443738c4a02ec759415f886225ac418856b0022057c1e18f791e5a237c4d7826b0d521f7c7d18575036d057e418856b078600442b786070e4e0d941bb837306ea00440af87111e161dbc779415f817a0f0c05f85a9066626a41fe8d891d8a07e41d783ff1c6a058c230861d0c520fbc5ad8147041227ec189815e87fb0f0c00889af19ea33c41fe4461817a20ea1fec3c300221adc3f2878b0f8a11841d285b50b660ff40ef893a935f09ac35b86a90f8a3e8c2da877f036d26a600889371e5d25ae218896a926f07e429986a903ba3e8c49b81a892d700443a38f6d206a3dac793876f83f21acc3db443180221dbc4d4856b0862189405e8f211dfe3b0c36bc1f904c21b5a218c0bd0ad6189400884311de23d3c2ecc2611ff225aa218c2a90786189400880bf0006181c4a5872703ba07841bb81ad08623b3c6fa8d9304a6176403883ff015238f2218c003132e381c6d4825300e202a472883ff086126a63b788318022137a3b7c6251e32189400888310ad61dba418c625002215942d1876f85523e4c4cb8f428bb307e47cf88310bb11c9e19c876d0ede1c7c3938066932f3fec7cf499387863ef24c5c0bb1ae9261e05e8eea810b07fc042498387ee0be23f9c16b07fe1fca4bcc26b1d4d25ae3a5873b0e4a0aa42bb824103ba069c0db495580160ddc3ef494b8aee24fe80685b4927b05ac15487c889c30f8c270466b878a19aa218c1fd086124761bb86a29213189475c48fb8c4a3d3247ac6251cd9232607d817b08ea114a460c6251e8522f60548070915f189472848a58c4a39ba451c6251d31226e3128e2e910f07f40ed48798c4a3aca20cc419081603ea43bc3f70ddd211e77986251dfd117e1ba845f06751c261d38709028516367fc858c8fe707fc3f9483f87fe0eba41dc7c102e920ae0fe88c08fe71fcc37748258e0a050a3f5c2a91f3d1fa61308fe28fab0dc408d81c100551f062a7855707d614123cdc0bb1d351e560e081b48f1302ec74f4761817a3b422f5c3c30bd51d1e05e8ed48e7f0fec7e7471b81763a82388c0bd1d7d1be605e80bb1ce51bb61fd8fc68dbf02f405d8e708d6b0aa412046a5832a065c0654683817602f473c467b817602f473e46798f1623f2335cfd90dda0cf232cc0bb1d19194e007836b0fbd19460f0805a8c9b07840ec45ed82d617b231dc7c100b518a605e8dee8c4f0f243f245959ff20aa42ca460d8c1a003c0068e748c1b37c40088ddc8c1708d435a45f98386036c3ee45f3879217da045c08b0bed160624682650b01) (ReplayFast.packedGroup 6 0x67c69c81fd196226fc48180c1105506460c88d310b7634e20c8c3fb0802351a087c19b033e043c12c816f8f1a05b67d287a8826b06840cd854d0abe107c19583190412024c6438c9b0ac23202046ccf30c4a342200bc0170342066c046816f011e17bc2fa8564802f004c0ee831902da04d46988d01192207dc00b86a703ee06840cd819f1f5a3e8c3d481b504b206ec08a85b1090e0644622401799be34040fb81a10336067c663816b116e20dc0eb87350e763e8c7fc81b5002e06ec2d88c4483230d440128023101d04de07b80f9116d04d6009854d0abe108418c816d026a04dc1e08a2b18a60f145af8c8c826f004c18c816d0a9a157c210813503ba283c2648527190a0aa4645413583ba06840cd819d026a0fec67f878d03ee1cec5a88191106e20840f983a7026e336a0f9c1dd078228ac63780530b1906463c6873b16a207dc1fd819b033a01ec4c08191074e0f040278a2b18dd06462648a0e826b077409a87390a7234dc3da83a512b60ad416c81f703e61e143c38cff1f5a064402486ac8323066c0cf8153069e30ac0d0819b0322067c1b28021086a30e4053803d005e068c188828514c914e639c819f0336054c0ee83c11456013c6328c6f0f1a07dc39a8fad1f4614e239cc19b033a26fc03c898c826b07740d0819b033a218c420882703ee33fc09a83c1145631941e2805319f60a1c1a141359a6e04d4669428786ca1afa0b7c28703da15342af8013083e272c1958319041207740d0819d02de281439c8d391a0e326c63d83fb03ee1cf239cca0506560c6410481a1033a16ec39c8c8718a607e439ec9bf009e218a39cc32b063208240d0819d033e07f40eb89bf1206218c39a804f1f5a3e8c6328c6f0a7306d44ab8365069d05be2a6855f083e05bc6a3428786420cac0f781a1033a01bc1e0854d0abe004c20f89cb063208240ee82871a72351c4f58c9a850f15342af841f02de018c4fd8c8e82df066c0ce819f1a623404648840103fe16344df890314ae1e9c06080f319663f946634013a06a0c9c18c828704de0c84156802d09920cac39e81ef008e14e41a481dd0342066c0ce855f033e351c6838d1b19d2333430f8d550aee0aa4130873b0e7221b448f852714d227445c58b511ff21d2421b8017078605ac0b7895f0752004c3a1473d8a72415c2b58d1b0c4a356a2e0cb4910ba01ec52845398a720cac18c85cb041206840cd82870b8202342dc45c1850e0c642a685cb0b821a442b1853906560774190873d007e07bc15688988e7b321c6458c8303f209843d345c18a720cac18c85cb041206840cd8321050e415c0f785b9007e02322dccc87191632141ba8c828ac307e40eb87351f461cec0d0819f0eba24fc2b08c308a73157c2e5832b050e14e431088a10ad216e42b24539863215342e5869103fa157c03b842306560824193819b033e09dc29c890314ae2d240798ccf197a098c6604539864e0c6413b81a103360ffc29c8d4912822d3a2ddc3f907fe323a1d8c19f006e1cf401a414f86661534190855f0aaa0cac18c806503de0fb42dd85c107620eac152814f0ccd0ec6190832b00ca07bc2dd85550abe0ccc1f683b1146f000c26c83be876301942aa855f06660fb41908319000a0ec44f44a33804a205a510c011001e315a032c06506420c644f481ed0666136451b4a1f8176039e12b80e692a32544623836d1a65287600580111865285626482a30059283e190831913d128164fd8d3900c6323a4fdc9eb1936321c4f8c1f907f21ed24f5c3fb00c61ed40fb8d0693d30ab401649e7853e08c40e849e5878a3ef2488c043012912ae32b84ab097e115a27cc4f90ccd04be260812e8a8312dc7cd45359c9a393c1fc8e4a86f3068c31b42f585ea044c83c430d86960de2181c541061a0c0c29a85cd065e244434349e38ac6170a040d0230101273622489cc8dd31b3c37449e188ea11624efc00d0d51275e0e0837101f90f4e14783d2927f07e40da471b927e075a1d9c123076504b637b81c1025a1c6a097c0e3025d273e2a7849c90131124310453b8a7620224e6c23b0165271631b862f098626ee14d8656819f046c00480ce937311e422b49b786e21afa4d7c4f1096a146407d498b93160d124d4c3c5074d05e60bc83d502ca0efa4c5c34702f211624c3c51b01f5260e2b4856492d7095c0d5466b801a19aa3eac0090fa917ce00785f2828b06640a240d78d36035a06ac56901a91a8e00486a2865b169c196424b8d2e092a0acc42b02b10d562d28354929708c416881ee858f0b1c156493b8cfa199a48ec1c10a7d237e370817e819b1bac06648c180ba00e243bc41106c51bbe33e90608dcb1bbc372834e818f000c063483b8b86178433348318cfa1712412c26b0f5107560d581ad037607740ea81b48cb3196470a40d1848603423f9c00f0d6d122e35b848a8f57073c0b347898cfa170a2a8cfb50d5112ce2a88504846f167c2d38f68818f031c1ef81ed0966253a05ac23701691e0633e8a730cd216bc3b1c31707591c9e3098596865318c43b183288e37004448e47118d663f8a218c67d086229ca378c6b30f51137633e8636865312fc32b4107878a380a06ac0d50652073c08384dc8dc7002c7fc46598376059a313cecf0c4a3b12311c8c11e4d187639281b682bf09940af44fb82d613ec35845dd82d6))))) (q (q (q (ReplayFast.packedGroup 6 0xffc1d2404b809206840ce802d0212004c2658003035201d402a855b0a9a0c9c195819f0b46159446d856b03a2127401b833f08ad012601680550ab615340d0819f00a2012c0068007143e30cc04f849d001a001c619819f005a068404f8cb101ce014c024848d1975012602a8327063209dc0d0819d13aa0124439405381ce06840cd819d033e03e434e80491089012e0298c6f033e00b40d0809f185a00240254053805a014c02540c996a223f2029cc650692039c02a855b0a9a0c9c0ce8319033e09dc63e849d091a09ac4ea80c112510146028805300cb11e4016405381ce0154193819b033a0c640298c6518ce09bc1308985019229c2028c02d01ce06840cd819d001a01940f98cab00a232a2032c0550899014e016804b83e6315a016c105050a014c2b4806500960c8418c82ad06be0eac016410580ca012c0a783df00a60ec4182896680a70194025814f07be259c0298c73001e08ac082836513fd08ae07383eb00ca0a1411580531926012c0a783df18e605ac2ad81a10336157c0cf839d188e026441e880d004a17bc419405387d60194025814f07be0a141158967078225542ac836513fe30b4618800f00a618042ac836513fe259c02583c112aa01940a783df033a067c616800f0fca117405d80e88ab301940a7804b07be259c1e08a1f14421f7a1f5c1a1033e0fac61b803712ce0194025814f07be317c007830487d70a144b3804b07822554670856900ca053c2d08564829f01940258967029e157c2aa83ea850b01940258967029e157c2aa828507d70fd402084ca850b012c4b3814f050a06a2065c11b0fb21bac065428580ca012c1ef828518de259c0dd8d3b01ce33fc2d6826b0c390a160258967029e0a14061806500960f7c14283b112ce04141b685b08763012c4b3814f001e002c0618c2c850b019402583df12ce053c142900914410a16025896707821f7c4b389510abe156c1cb89fe820b259c2ea804a80cb019422e855f0aaa012c1f5859f12ce053c2ad83270cfa159431786e70b890196032810512ce287409e804a80cb012c4b385550abe0fb40ce819f00ca000c81d413d87821f92082c3210aaa157c025896706320ab42ad81a1033e00dc0a783eb0b3e0ec41cb90570ad61e02028c261130a012441c404f94b603cc483404b83420674027813d00960414635404b86420c642ac80e7009e335c0288c8d02d60154193819b063234341428cfb04de09840258a6c850b013c0288cd7055217d2028c051027b004c09e405381ce1ac43828052827b013c03a8c6b1a1a06840cd819d06420c6409e8cd7055a0aa431c8974827b013c0f086ef1a4d013e02782b500ea2884009900880eb06840ce8284809f0ad4027405180860ac2027c1a1033a01d4027828518bd013e02783c50792350c00986ee809f01d40d0819b009e004c35b86ad0f161cdc66f83a50dde0fdc67287390125013e09e80130dde004c356873700021b340288d4303c2075c42b8079009d014600986b70f160e941d383f70992014401681f105463ffa39cc1e10ea904f664880130d6e1e2c1d386ef0992325c01681e1054623ba029c16b027a285402946e78afe195a03ac07500261bbc8048013033a1b9c6598d43028e0f240f089b08dcf1fcc3c58321063226a42acc4c913d101d60d0819d0dce004c03a8c710d5a1cdc0ed81f10d6e1e2c0d0819d00ea066c39c8c5301260fdc2ac86ef18ed1ce67fe8c648dcf06840ce82a9002601d463346c780862012027c1a103360674525897f009e20d209fc59d204d014e0b5813e809706840ce80530096208a357c2a90bd10836009832b0632168c106803f099507ce05d81f2885f10bc04146a786ca0d12332c92f01ea2e922fac05519ae32342ee8cc48bdf0c9c0d0832b033e00dc0e843b183420ec2073c05501cd17063128d0e8b6330ec3128c4e8ac3002449b453995a6212401088d48a4f2b74584807f1489129600386b6869f06840cd85c080a306840cd819d00a212941a78b23009a26f21a7c07900fa2a7a188c0110d6d05b63f683ec80df05b47fe406583420674265806500dd0ad6190831909b227a2142c01300e907ce0ce819f20bd0646357808282df0dfc1a2410f8cca159202ac0bd144501460d0819b021e01440b78055106a01fc42a416f8342066c0ce882100fe2072028c19b033a014403d804f12fd043e087804f0e71043e0d0819d10b20154413408d811a2e3407a8a6a811b03dc0798a92802f24bc494863f1265004e00b80130119005e00b80031445004e00980e7998218946674013864e0c6413780130ab61534087849d0026005c001855b064e06842af832b033e039c0d581d1006e26e41cb413584c209ac68f40e781ce07740d0819f034600d40c88135196231046998009123904d6130819f034200d409a8c3302de30c401f8c37185a00342ca413584c2156c2af839b12a61fb409a41918ab6157c1cd819f1a1e30ec68a8cab06e2070436340e78006039a087c0170006004c0ee80e70866043a09ac9511a460dc461e410f826a000c0cd819f0322044408784871a02341c67f874103fa1b9a0c8c1a1033615342af841f06560c641048093026a06440f9828503ee07f468342858342066c0cf81d71206218c52b87351f5a0d3c1a98365004203d401b8c3483e70cac18c8209033a) (q (ReplayFast.packedGroup 6 0x192c2dc45cf81ea03dc538434f86960d3a276c199032a20a2275c4eb09da139c27489fc89db13ac4fb84ef17d113ae27284eb09da284a043c2e5010d17061aa8e728a1f085c00f88e285bf14342878b0a8543131c150865685af0b5c17182df15bd16ee2dd8a3310f916ee011801f128503ce4488843102e21c417380f3010d16e617186888b63148c2c7440b88160dec1ae416f8b4e1bf40f58feb087605ba2c7c59f12750f8e12b900912d6279c31a419b8086066a1e9c1ed07c61bba149c409077506061b0835f052606021a8c3d306a115ce166899c8abf1af40f742cf859e034a030c0032012095c23e806101d9156e6b586251ac915662d5845a8aab1004372454d8022002c314452d8a5a0044007800b1abd14b62968d7d000e3792296c00d0012359a0f2c3630f66079228dc169090e045a28bc45b09e3115c1b18a8d0a3613c40f480fa867f0db43ef42498cee092423341b1858a06c2189c51b087203ea0c0c521030105be2d3816f067e135c1de420786260c7c1034501879207842db44e180ce3eca067c1ad0352090c0dd80cf0d46117435344d18f5a100429644b187fe0f141d2448389060dac44b44838eee3c52202c49309061aea1e9c48711ba0cea1e5c4c90ffd03ae1e185fa81d303ac074438189b21162192c50f07a50c8e1618695032a0c5c16a870f0e1a411c3fe8687047a172c2d4861e861f169c19141e3832e13a406281e286170f2c01185750bf1021e28b807f0ba6021a0acc15900fe0b9419242e1885617440ac900f0809060e17085150305047e01082810962047a100c355070239c20b0c16106160c3c090c2010241132e14f80e088ff11f40fd447b8a2610a43d84455832a13bc364823c889b08e42c78716885b147c0c64423832610b403d84218a2a0a2a20cc2a1098e40b21f5c43f01f50f7e221809e87a7192c34243b387660f4c47280f911b10f4e07980f515cd0ece51e88b301ee28c218dc43706350ace16282ed01c107967f581e505650ec61fc81f91fed0e76135848d01fd0e2e2b38726870309948254325864a060a1abc6d506e20ddc7a8435584c2098c740434f9dbe3b941bb8d8c865b3cdc3128f228657042422d432783ee07e401942f585ea0632191c4d107790c867ab83c51ed1029e01180a68637089c0524319817611ec009405d82460ecc02e8034860b1edc169c16b20490156088811709820152080c1b92006040205cc0b90246044215ac50105a62672149c439050b0e2c1a1428388f2004a107c0c3039e03541078277871200e2139c1f70f9109be26484548027004c22b422b80060242106cff3036907ce1aa81e789a203ea009c01313150606009818083cb004c4d741b180260f4a0bcc01302f1068600984e0833f004c464419d802610620cdc013065905ee009832282df004c23f4151802605420b2c01303c9053e00981e68273004c495401b8026006a09ac013050504ce00981b08213004c0bd410580260592072c01301c903ee00980fa81c3004c07040e7808604e204fc069090101d60d481ab06860d142df80658c56166a02ac2930265013e00980bd0702126c1ae836100960d1404d831b087211b44c3404b86ae0d0a024c6ad0f0e1a4a016c69d13a9004e15a8012802f169c51b869e8027005c024802d01ce012c03a83c10026013c6478c9f091a1d34029c3650fd9013e00b80490d6e1e2c0278d491a760fec1d2404f8092005c02786a920621adc3be854d0abe10842ad8055093a170407380490342066c0cf85ed091a05c442289350bbe0d9401080371889013e00b80e719da336c66f8c85091a1dc2009c03f0026132a025c065141e005c2ad80550a9a12742aa802d08ae012c2af83270cae014c1f8867d0c5d012e2ad80550a9a005c24e8555005a115c264804901ce157c02983f11ff21ab409d87250f0e107c0a781350209005e190831913d2012c0279027005a012c00b844b0aca0d641a2401786560c9c0cf802d0342027c0e880168097169c016855f0b3e012c00985a306320154193827301ce15342af84cb007e08342118105021204d40fb834e809f00b43d0844b02dd005e193831900aa09dc016854d06561a44104826f1486067400b822b03e6173c02740178ab60c9c32b83190a9a1a44073801713da2d2c5d28ae70b9e15cc6a740178ab60c9c32b83190a9a1a440cd801714a229e453a85cf0c7e356a00bc55b064e195c073819f01ea199400b88d90ae635420cec0e70336067c0ce891513f109be2af832b0c3e188409bc56920ad013e073819b033e04dc02741f381ce07cc683422b81ce066c0cf89ed01f203dc46841f384d6356a0cec0e70336067c4fc80f901ee232a09bc0e70336067c09b414f8342066c19583190412024c08281b903ee324464d85bb075104160d0819b06560c641048093020a321a084c0550b72326a029c44f068d012e52f8b5e80930124016819d03420424073819f002606a426581bb007e07cc0258c81001230c404f8037191e321c1b280fd193d012e024802d033a06840848013099600fc2a6855f06560c6402982070096108c082c0e7033634046698d0707fe05ac0fe8a5680a70cac18c8049005a06740d081090026132c01f8207035206ec03a83c101ce01542a683270abe09dc025842303ee06d41a7872504d62d446a48d5b00a3) (ReplayFast.packedGroup 6 0x115c0fd81ed0006023c07b824b0416054c4a38079094e0ec425c40d7822a00f40b680170b2e15a41c5867d0c5e19542cf85c3009a137414d85a9057e024c22981fb0fda0574264851d034214b407b8153128e129c25c80d7024214e452781f91d9503de23580f682db005c33e862f0caa167c2e184dd009a0b2c1e883db01f6135c2c78a730d1e0ab200bc67d0b3e170c26e862f0536195c14b89c502da005c15941219b0e35840a38d7481eb065c28682e7144a2dcc27480c500fa058203fc4e9018a01fc4408bd717ba2f345ab8a970d2e0b9407a842280ff1a6c090885f10f620f421582e500fe21fc0cb850d01ea0a2a090c2250512007c52a8437024103be4a680c517a9035e25c80ef10962bf457b8af915e613bc06b40ef84aa123c21a8697047a11543fc827b01de2c542868b0684ab213c426825510a512e64d189a1103e26944d389ab0a1a10a40cc82e6891f2c4458b8b09163613a406b43258a1a0c92242c82d018a22321d5c23d018a302a06bc50d01ad0ba640c880b102a204c12a881a82db19f44e284dd0c5e0a6c32b859f0b8605b433783ab056701341a281ed05d105b60b6867d0c5e137414d86570a8e0bc434885f1124505b633e862f09ba0a6c32b85570a9e27142cf85c3009a163c0f682b3075605b21d8c3b115ca192c58943b185be0314117864b11b10c9621483228567137433e862f053601342cf85c3052e195c4e281ed068a005c1744227844e0aca079c325161a2b9451d80f901e50c9611786851006201c128871905f22c5c5758a450a4e2c2407c8182845f2c645908b0b163a26b4250869708561152079cb1314762b5c0438b0280f3024c11780f702a603cc03c80c5064a12e2117c093005a08bc24784850a6a051c6ec8dd707623752117c22f12b24134461422f845e03145fb407982a603cc062898d104e01e44df44b9930201ec410448f82a60314079432582a603cc03f807d018a2072191c4a105cd0c2e254845485f3139c33a42e78d2e139c17342e98a9e155c1f642e78e2a094433a42c58a8a13cc21842c181f2056215fc2fb00350ace13f81af061509f6279851901f503ce079827d155601e45b1427d80f601f452c40f3911203cc432415382a62054406807f101d03de71c8e3b1c660ec471b402d805a190407c80f71139092e73f8e711cee0ec473c40a78c7e029a026c04d20ad056e3b18620809b167c33e85c50c5e15fc026866f0c3e19a2026c04d090e07ec0ad422f818a173a10ac49f098609f20adc6ef09ba19f4317859f0b8a18642798a2f0cc60b14151857f009a121c220829b048616a40ad8547093e131c26187e7045e172c30b85e30ad6179407081b105de04540d481bb03a2136422b83ed05f2011c13e8627042a092c15982be849724944e98b97172a031412542b38566189471a42b3836e1c8c3a482411daa0fec769421585aa170415981930a22085415f82631daa3b4c1fd8e34857f3b9c77583fb1c79085616a82bf1412282c45489b3137e1a5c2dc8281058208543ac42bf857e25844b1823d12fa16e215fc0c505022fec5fe8b63166a085419142b38566230c4c680c515550ace159898f1332266c44e898909ce192c24742b385662ad406288ce8567143434b823d08aa1fc42149047064a2a7213ec27d01f203dc46188bf113a0954467427d8c8209f428880f50a76248449289310d2a10a422a427d94de29ac53b82558a1a10a434b8454845f1104314415b89ba19f4317859f0b8a15fc4dd404d8b3e19f42e2862f09ba0a6c02686e720ad0136377859f0cfa1714220862f09ba1954026831f058a18840ad8668809b137433e862f0b3e171412a861920ae19f431784b90986131c32a849f0dde13cc2cf85c50882137414d85a90c3e19a4517804d01c210f40d882b30c420bbc2e5827d180e302459c8b6917a225945068bf717362abc161821509de08ba13ec63f0c72029c50c8a1b13de22b44da89c3140627544c882c1042a08be214828105d1029e0ca80c5128a25bc4b689590d2a19d423d87fa809b084c11c822f047613b431f80a717b22cec4b68b17112628641448025009a0afc062827c814f1a5c33a87f70ff21ff439583a108ce029c45689b5134e270c0cb82c105121c341738a1a814f03144a288f7103223940268435014d13b660384ed18122ce45868b6912ca283434b82c105120b9c47c823c8c330a6c2cf858f14e60bc416280e10c32185c32b85470861095630e86ef0b3e19f42e284410c5e095427980fb097207ea31fc4e909ce286231cc467023b1e6408190470ff619d455c811d183118a631083170559187e2cf867d0b8a198c2f0878084ab137412a859f0cfa1714317829b0b1e29cc17880e10c2e1a4230ec5470b3e19f42e2862f09ba0a6c37385648c03139c12444c187220d1426080368bf3169c26c83b6825f06243e383930186227c0e78069007a0a6409745f583ba030a2f7c10908a5031e02080c70009177e1b683f90d7d0dfe00780111bda39c436f806180c20012096c2610259032e00480ca80eb073c1c980748147123413580a283030dfc0c0418b8562169c26c83c1077e0fdc4864091811e062c04845d580060a0a29dc93301f223421a7caf516060d3c586448f88520d2c28681970d2e1b0c3d2848e84db192c171828101ee16e429d826c8b73))) (q (q (ReplayFast.packedGroup 6 0x137433e862f0536013401980bf03da167c2e182cb002e195407980e50036021c2b2813b01ee161408f80790ade163c0ab801f084e03ec26b8186803f02fc035829b003616a404f8225030a00bc3ee87d300ee036c12880ef02a60a240e285bb004a007c17c8882813f027c1118217090a203a0abc039073103be28f82ef0319027e0b0809f02ae271a04fc27f035e027c50b8a07144e22c42e9826c813f03bc3fb8713038616ec062896912e62574286809e82c324b45ce80c513b1011626e867d0c5e0a6c02681ed0b3e170c16580170caa03cc072801b010e04ec081858f04fa0f442288045029d055e5b580c5121503be1d5823d12e500be34d802f030a06543ed87d304a208f402f814501de06fc06284e908f625ea022c01b05de024c02280048167051411e87f10ff20c7413d81850165042e0ab819913ea20bc51289c9044e276a081c52307f900ce00b813b0b3e00cc081858f0a4610c2081c0330cfa18bc26e829b009a0b2c2cf85c3002e195407980e50036021c2b2813b01ee16144c1811f00f215bc2d4827d0a32198c0ae8427093a11440788161037a017c0a284e90206042c0df84670f461e7c0bb827b030a22545b9850f12e506fe25684a91299040e0498102828b2f546058b9f111e089c5b64103832a13a40df8225028a1f6c081846709522d640f18882837f2b1c5ee889516e6308c172807b09521a5421041bd81e216a4277823d0fe21fdc3fc831d0e5609ec0d081850166119c29884a911022d5c1488a9681672fe45598b9d016622320d0c2ef058d058607881a102160bbc46680e100ee084c0178a07144a289c4f9882d142222c428984a90046139c0b0402f8c221f443ed87d3208e00bc12881bf05f206f402f41bf905216ec05241bd9452276c17185130b9a1a1a0d0c09302ae066402f882f144a078c4e441998cea0be42978a11140227040ac898e82af1fc43fc831d04f6055c0c2c2250c21055e50389d9132a20b4059c07b030500ce33e862f09ba0a6c02682cb0b3e170c00b865501e6039400d80870546159409d80f70b0a260c08f81850a920f4421881a102ba00cc264845703f602f401c8419005a092a019c67d0b3e170c31780170caa03cc07284dd05360134165801b010e04ec0c283d10342024c2a48431099200cc34b82a30aca16144c1811f00f20f040ee85a9032a0b0c11e81570ffa115c0fd80bd0072053c125819905aa02cc0df81bd0e19061633e8185002e18bc32a8108830b19f42cf85c30c5e005c32a80f301f6163c3478184833335fc6c180631ad9061626e804d05960ab2059ce971d2a17a4714409f832a1a5c22a832309462f4a043c4430466027c03480b301f603843e383ed030a2442019c4dd0cfa18bc14d804d0036167c00b8565027603dc2c285c30caa03cc072811f00f216a402f808701f6140c01940878b5219f42cf85c30c5e005c32a80f301ca1374026811f00f215942c2829b027603dc00d805f130615bc213854908620684331809301ae304c5b98bab158e308c07c864b010d035e11281990c221f6c39880d703c7095c0f1405f979e2e5c5b3888b044e3002019c0170cfa18bc2cf85650b0a170c32a80f301ca047c03c856f00662f7444a8c1318162dcc25484290046088c03e830d00be0292019c67d09ba167c317829b002e159409d80f70b0a260c2e1865501e6039408f80790ade16a40cc83450065078e2e8807d1c590666441889310ea21a41a581af0ba23cf2019c225028a1f6c39887d10f2610ac01980d796da2dbc5ac84a100460c32019c42b0ba201f42018033073e035a0b6c66f0a3a19a20a2c42b0c21047e2cf85870ac903ce09d825481cb10e418980e50b1d01e633e862f002e19542b7859f0b86137402682cb053616a403c8565130604ec2c280f704aa0514334858f0036057413e8519084e110c24e80f101e6042c17780e10426047c0b68b1116422bf457589ab11da1a5425482811612144c0f1416d85f208f44d2411f8fee1fe42ff827b0c222be44748851023e2ba20a2c56f0b520c0415f852301f61274213844301e20574079c0f30a5e05143e982510cea2c2428a8a44828b051428a884d055e2c1a0a2ca4108d228b2079c0f313462bcc4268b0716062c2427784a9028903ce0b680f316362b740ac8a4482db28ec56b8159161d03ce0c982f905ce1fc4254831d146a2b4c148884a80f3005c33e862f0b3e01e42c2856480f305b433e84dd0b3e18bc14d8017071603dc2b785c3009a16a40d08079084e110c07982bf032606645828a3d15ee2c3458b8515051506660cc850d0a2228e20ccc19906462c2458d8afd15ba149c1a582e083332b9451d8ad716060b0458741938326066441940f380f2109c00b838b034219f426e859f0c5e0a6c07b856f0b8601342d486690036057416b82b305be03cc1388697045e192c4cf8ae306162b92117c22f16250ace5828b1915ee2c3458b8b150606144c145c4a905cd01e600b838b034201e433e859f0b86095402681ed07d909c6590864b15d501e633e84dd0b3e18bc14d8017071603dc2e1804d0f8e0af41ef8399076601e212ac59f0589068633e859f060219a42c789010aa503de17b82eb04e1006e176801a81af011c1f64079809a19f42cf85c301ae19a42c7815d09920a8c08a816d002e165c2b4838b0b52) (ReplayFast.packedGroup 6 0x124423c8227042a03ea14bc8df0ded0a4e05e8292852b05fc370879484db09b41af429389e2026a148c49b0e150a2e26789e085130dac07542138722084a140c77d1fea1dd438e81c10dee18f42be427f84c60984775427d9ad236ec1e28dc684e30d544bc85c084db12440ce425584c2092a128c1f91f25092e7f981b6849312242ac40238552008a088c2f5022108f61c280fa828b16941db8407028905662048158847702f47f74235817a01520dfc607037d08c630381f902d907be16581ee845f11e422941e3917608ec0f1422d89fe28ba114c43f072d079e11a859a8097012c06e40b78706010c0f383b902f602da035c043012201ac1af422786e613f45af4225842e03ea111c47916be085c1f5834484430f841a1421788e60f920dfc795124e06fa10ac37b068210e43d94213871a03ea103c2f1058d05e62ea8b5f02f21fb205bc091016e23fc18b88d2820309ac080420380860a4a0fdc479002d07ce07d81090932116a0c0c78b030106c62b48a8d03620d820e2c00f079207120f5c00b0dc21cb20f4c1e10aed079e26981e683cb0f6c1e880fa83c722ec305831f00e1074e007863b06710716399829c8387394c0fb8f22837f07042bd41bd9ae207dc6d041b1870e03ea0d7c1d303de08d42fe41a383ee1e520d0c25301c1066611884ca820305ac0fb8100832f098c154806e832b100437a888683271894707418d890e1324376418783fe0b4c3f4418589921c0a0c1c6ad0d6e1e1c0c0c77311e505f6034885a82ef0984378416f83ee15420b6c1e10e3505861e38147001a19420a8c3f90df5012e00183d91fd607ac0a8817d0442012c0f4837b0822103c16480fa82a305442b183b503c9057e1b586be82bb000c7f581eb0dfa0f3425e8159882a03ea0abc37d09220d820a9c1c1127d051620980fa828316ac83c852906c504ce0fe893c813b15f42bd86990c9e182404e41218c4a3c7a08fc26509f5047600686b0822b1894789410f8c4a3dfa043c261010d01de08780771c91043e0fb81fd1e69042e22e801681ff18c431b84bf052903e61b881c10e3e080a07ac229045a01c206dc0ff200606e2011c0db004503ce020816e81cb002c19f40db81e2057a06bc4d703e5034e21d8540817f004422f40b5817a04ca059c4f30625029e005850a81270f9c0f68093129d00c622380310169027e0fb83fb036a40a41d2409383520d1c1a1862d0b92171c2ce844c811b15a40c0408784ca3cda03fc8f51cb501f66fe807b8c4a381a03cc2a91ffd01de0fc8e6280d712dc22380fa80bf0984037401b811e107400d404d8c4a35ca022c23b101100f63128f7c80670684334402f83f23bc2016c1f703fa3d1a011cebd04c63b0a010c2ed040e0ab200dc40d01f5005e33e862f009a005c11a801b20ae15fc21e401b89ba013400b82350cfa18bc14d82cb01c2008c0d882ef0042006c22490570afe0a840d181ed00761202010c67d0c5e005c2c589c48037013400b85bf06821374165867d0c5e0a6c11a80e100460bc42c784c90546167c00f85a90036024c017802d057215ac32b82a1052e068c2a7849f076600f408a81fb03260d3c0f68a2f0c1a12e40908539004200cc4a3852700fa0c9442540339c4e37440a08e3080432bcc426802111c100be26e804d059619f4317829b002e08d4070802305e2163c2bf810e8047167c33e86690d1a008a00fc2fb05da19a200dc1bb009a005c2df834109ba0b2c33e862f053608d4070859f0b52024c01685cb0c261a34334858f05720a8c2b5865705420a5c2a7849f007a04540fd81ed145e13ac00f85bb005e085400d811d014e119a017c52d005e132426c80331d9a3b247198ecb07f626da019c1c11be61c0c760402f9cf60704738401f8cfa18bc00b802d0c26137414d801f000612aa00fc04d09ba0b2c33e862f0536005c11a80e10b3e00b434686690c260ae42c7829703f606ec150803d0b7e0d040f6852d022a024c2b584c905460eec00f8d8f1ade1cfc6c6401f837618bc150803d0126007c6b986251ae100b6026801709ba19f4317829b046a167c011c5650afe18842ab8656803f06ec01e81530bba023400f84831b29007e012808c80370b2c01684f520da034a00bc4dd009a0b2c33e862f0536167c2d485c3002e15bc32a80f301ca047c03c8565130604ec2c280f7003619bc334816d06020afc1d680fb010e0b542138023093a03c40ae810b0166065401980bf018a055c0a9802f008a08f4184827f0ff2007c408402f80be233c4b9802f121d00ce274803300be01ac23387990f3e0c7413d8185158e2eac0c1807b112901ae29884a915362f740ac8b58806713a40ca8045058608f413f82490fe214c4254831d10de29ac1488b46804719f426e859f0c5e0a6c00b8565027603dc2e180f30caa006c0b680fb0cde109c33483ad05aa013416580e5057e021c18085851306047c03c856f0b52008c12b81568047024c0ae8023032e0a24019804500be05140df80c500fe035c012889501ea304a022c697058608f43fc87fd04f61c340c282170446219a019c02d0215008e0a980330046088c00f87f905f208f4455403380be233c4b9893112da243c07c802f8a2a0562011c2e91032128440b401b8cfa1374317829b009a006c178814e803f0e8413d80a5030a008c4a4401b808a)) (q (ReplayFast.packedGroup 6 0x2c026401980a201240de805f1da203b4780816b1b56006407181c301021eda02fc1bd0092044418f862500be3c4a0dec04900a20b4c071800b037a0b72169c32b05a60446312811085a7002c02f82d28657002c2f342e38a9a36540048e86859f15346d580091d3508ee2a68d8b001239d210ec54d1b4600247494177809e368c0038dfe827f07dc1548faf03b6096439d823b0e0e05a41718142824b394c0058d7082233b8c0058d9281ff0dfc76340ed9eb6002c6db40e39b42002c79140618176018205cc0bb08fa093412b82cf01d9013e005804e80ff3cdc0078e06809f003c6b14049a06a012405c849b017a013c042809b08ae132426a845d02222a64195805106c20e141ae83f707521e0c3b5807f1f62152a028c49b017a026c26a811108ae02d402840b9809202e41af40d58e4a1cec10e40b981aa012405c813f01c6397c3b78e5c81df07e40dc40b9a06a0e7c0778377017103be06a8049206a038e31286d71cdd02e60248e5307aa396a042c59f026e19f407f80ee80a302e409280e30829012602481fb00a2035481a81771eb6101c042417780a2035481a8049026e167c0bb867d01fe03bc77883ff03fe0eb40ee858c81ff03dc07f40fb881a3b42028c62500a2035481a80490b3e3fe437887cd04b219f40778edb07fe07fc32385da80a30d0c06a4049a06a03541cf804906ee03ec02840859ef2102c76e40518d6e0fac3c5808500a23bbc1e18ee281f740d406a8ff90e4a0fac3f484071eb5012681a839f06ee0fcc207849b017a026c22b847f0516132426a836108de03ec1c2804906b90dde5af847906ee0d14482843f06b30d642f743f3a06a035413583f2882b229c0d543f38c4a0fca207c6251da20f5476c440d9eb2102e171840983fe191430d878502d23e8c307823a810b1ab48108711010a09640b4823a880f1adc3c58ff90e4a101c3d4826b1ef212c432c8918880f0f5419983f304d63dda0b7c58d0efe05ba042c3ff0109100e135871087fb0f0c3dc43f38e223dd41ea8f588363153c2a3849103610fb671583ff1d490fae7c283d51f310f9e3128f8284df117413740d581aa0a3a1efc06711e50c7e3128f3681ab1adc3c580d507be3c8c81a8b5f063e3cb21efc0d50d6e1e2c81a86251e6e0f7c7a740d581aa0f5435b878b206a18947a78f4d00a212c41e08e0703da1bba1f2c05d03510f7e5af831f87820142027c0bd009e0c641b0428f915e391a077c09b04760bf4077866881ab3fe41ea87cd1e5604fc09e8f2d0c0a0ffc547408981aa02240024145828a0a32093c547024d03d618f80f481ef0a3c07b43db8016177a14dc49105350f663128f4887ab019c0c1437781661e843d7849707e62d7a17cc1c106ee221417c8794837f07e40df4397927e249c3e542298f861f820bac7c102ea08a42598396804f046c01343d1878a194a1bec09b099e126c205837c879f415c33e861513c50a4676a8f5d05223daa1d5c1dd07550f3605e8ed2878f3e4c1ba8eea81b71234135811b01b508de7a98f5d00ce08da14dc569092e0a6a1ddc6251b7d0ede43c8e9e876b0a840f9413d8b3e005c33e845d027a170a09ac569051604d413641038cce040c33743898ad20e24145826c87671adc3c583c5135223c43f2414d829a180211bc23713050ec60fb8fff047e1bc21d7c6251bd50eb62cf86ef10620f0430283ae87570a8c539866d0ddd056e2cf867d14e61bbc41886690882056a1d2ca730206163a1ccc605151d05ce0b9862b002d0e2e1e0878f04f10e1e13086b487071894758437d88da07ca1b1c4331c590d8604d849b09aa115c088805515220c54216435f9c6a189471e410b821619aa1adc6b31f6d0d563128e56831b09340c6847e869f3e1c05a8ee88697370405a8d8e86871aa47d18824830f0ffc0c343418ad609a217ac4331f25048e76d8fb71ef102e604d849b024602e426a82f48173126c05c433f82d61602193c5a313050c963128e2486473dac3128f92863b36bc3128dc886273e243128f5c861f189470c430d8c4a39a215fc6b7057d043626c85a700060ac41df810d07aa114c0828344861714841ad84248613001c4db4303854a01040cf42738866390a0cac401032a146c13942fb82160cea125c26b091a092a0acc0410b4e05641dd83bf09ae05ea0acc041082a05640bd830e85f315ec193802885ef136407342ef821639b20bcc5a702f1064e0c98e2082f313640bc410d879e13dc1eb810c85db042c3f2406980d20242101c6251f01049e24a8127022105761ec820302b9017e154805e833f136417685a7077e2a2c1ad840f033d0bb6248859082f305e411742e985d219c20a2c4d90b4e17e40a285f109f10bae33886670b7a0ba6010815485cf3c342b58f1085cb3c242b58f0285c7132404d42e188fa005a16fc0bd1f6507ce05e81f285af03e435442c9849a0b2423f42d38c4a367a165c36507821192164c48709923f22162c48d0ed10b061e18938857f1e2c4d442bd87f20ae636087e31f9d0ace1fc8fa1055f1f8c1d442a1899e11da14dc0fb070609b2149c6b70cf1085639287b6816708540594277817a09d2136c26d06c109a624d829282970f140a5420f9e4218947844089839e087c107826904ee02244e642278022122a0abc45d09b502ce1178b5f02ae02cc1b14215892e) (ReplayFast.packedGroup 6 0x14b405a870b04d2158c222843f0f120d9422e84c900aa02bc7de89e511723842057cf231eb236ac7aa81bf1ead015600f849b003202f47d9845b099e115c23781f3033a0d741c2847f06fa14b402882690ac6111421f878900aa05a41b2845d099202d41a480af0166264c05b8f1f1b363c6c1318296816f0aa40a187090dfe0f1413e876b02fe387a059c3e701660b9c6ca81bf1e1d02ce1548633061d02be18f80af0a0e0cda057c8b5020d026e10e82cf0476026c1ba82e2814f003c0068e9a8123051c065408d848619aa044c1eb0ded019e1fa80af0121007e0598067003e029c7b68137011a3ddc7ad808901da0f52033c0b300ce007c00c8137011a3b640888ed080cf02cc00f80a700320d2404680b700ce08dc09a4067886604dc04680b9011215a400c80cf00ce0f0c28b829b054215343a840cf9eea36cc0fc86e3042902e613580191eb23d5c0fc80890f6e1e9c6d5872503c21d74704879b1f6502de046813700323cac0888f228167007c193801f0c4a02cc00c8137011a3bbc0888ee281671894059801f014e02dc1e38508816f023409b80b700323e141f58f99001e138471240b7811a0dd436b8f130112002c6cf40b3803e18940538f430ad2006409b808d1e9a3cdc033851705360e24150821d07a9029e00c81b10ad2104443b8801043e125c05b408f801e0eca00fd035003e11e40598345120a0dec1ac406b8c4a3d3a022c1dd019d007e047801f1d8a3b4475f8ed71db601ac76a80451b12054c00580e2808b3b6c76e81f9003202e47398011014e06ec0e581c701c606cc31e804504ba2d441ef8ed9002e415c33e846f0b5e195c0d240459dae3b6c39d87bb1f3e3f9c2bc82a303ba181c02240e38e4a1c8412e8b510e6e0f7c7cf8fe707563b62053ce73035221840ee85371fce02a439d8def0da20f147f4404582b63b6200fc08f003e3d647968f711ef209ac0538db500d63dac05c8ea500220d6c1ea81bb008a3dd200fc01f011e01ac0fc80e31eb63db416e8ea7002214cc4cb83d503ba0a8c0ad8f7681c7006413587b70e4a1c847d1873701c61e9c0ed81dd0546056c16e80190b5a1aa40088de309c23a8a071c7a705ba1aa40ee8e9b059e06b400682531c1200fc45e40a78dee1b8c392404590c204f40228536803f023c7918f2900d63c9c00f8da101c6029c1ea845d002e3caa00fcef31e463c9c00c80b91d22004407a8f2b002e19f42cf845d08de11d40ce801f1bfa279433584c9048629cc2c78207035903d6008801900ce060427086d302c237f200fc03f1f96007c07a8208811f023c2d9808f003218947618ecf1dc63bb43f587350e763e8c12e8b5100d6054c1e38d9301723a0400883df1dde005c22e8475067a0f041e285051be9023e04786251e423e147a785d9002202e475d410389b21662056c00f13c901ae081806a811f023c31280ad06ea07e478e8f131b3e0a54096845d07c63a3a056cda91e6e3d2400589550fea029c35b83c10f0e11743b9828d002e3d0c1ef8f4c811f189404783751e2602e40928e8e811f006477f8f37024e040c7a18141030e3d3400b846f08ea06740de8003089e163c539830105e2023c04a80ad041106f600b845d1f66381c4f284c9033f0e9422d41878032019c0c08fb30d7207a47034141802202e474c4127a0ae3d34033828b024d04fe11c85ae8267071c0d441038032010c0cf40b9803202ec7d980b880d70064021841110ee125c03584cd08ea040c1dc413187862552093c517092e124400c823d04d904460338134820713f41b9408591ce058200cc01900a3136418185a7206a15940cf80030d3e0e041d281030c5a06ac4a581ac8033014400c8e6900a200641aa4051a06a0ddc02880890ad200641a480b520320444042834f06963b840ff800b1daa045603c8508810b01442b490190032044408a8085024d045608880510ad240640448019022a18946d78f6b0016100a028c01900a204c428481111eda04fc7754131a06a0144088801904a20b74093cf7f1eda3e4c759812580221b5a042c565201225ac23e824d0cba0de2028d0350222006409281270c4a3dac7b38ed503fe01440428e9f1ed2004418886070e221f3c32385d6824f049408880190c4a3dac0ff82dd1d3e00442014125803204563128f528223044400c8f42822300643128f268137153404d40fb9d06004477a40b19d2e004479a409b9d5600246de4049809200240068d64809335ec0038de2803340d400c839f06ed00660248061003202c40088e2b1d4e3a4474280fb1ce6026c81a84c908123a9207dce2b03ee0404182848707ee04c41f640b18032394c7ad81c31e463c0405880fb06823b42058c101060a121c1fb83ff02623d6200cc061009200640588011001e0eba058c04900c2006431280819c320034756405f9d2600346ff401980c2006402f80490022226c02480110c4a3a0474c813f1d1d017e024801900c240d4008889b0c4a3aec74c81871d1d006681a80190102017c03b849b017a026c09384c902120e14058835d00720fdc0dd83a90f0a3e8c0da831e810303c413a820b00ee0444040854282230bf40a0848920564142030c061017302e48044081822a021c0b58a5080bf1894771404d87fe04ca00cc0490032153416786251b7e002475640198092006409280490a86)))) (q (q (q (ReplayFast.packedGroup 6 0x2067fc873b039e030c44f86bd03ba075c0f880cb0ace093c0d7830707ee0a1c01c4029814e378c0088e08804b006401480b9004900a600f802500ea07ec5af847905e60d14109867f13890096312801f00c200940408625013213640b78ddb01ce00a204cc0ef0c4a0ec4152810b0ada030c0ee85950132083a085c4d901ce10cc73281a51cd503be31280ee804b189403080250103042c0408061002237aa085c061001e0202046c08d1bce004470b408d801e003475440258c4a009404686b70ee6042c70e8e23005238641e184330bee3882085c01f0d5a1b3c312806102163e0c7568f7f02c23c4a085c6ad0d9e1adc3b9809907621894030810b1cd239b47178e6f0be60584139410b8d5a1b3c3128061030a0d941b5816301f23e5475b8f9102c23c7207cc1cf0abe030a046c62500c23e347c48eb11e2e386c0f082a902c21d5c0ec4025803e189404680990d6e1dcc0128e19064a04ec7108169002d009635886eb0132189403080f9021604ec7568f13002e19f4012410b8d621bac0308eab1e22005c0a3859508ba137a07cc0990c4a03e4061813b03ba165479040f9830a005c1b5845d02963e42046c6251c3618947be862500c203e47c48eb11e2e023400b40f9913e090c7c48eb102163c5a068c3c30bed01d603a81cf0186227c1c987c703de18ac0f34035839e030c44f86bd006a0c1c14c84e2811b19f422e808d0651032e0e78173113d02d605e8110804b051c22e80d10651007e012801f016a01246d540b5803e00941dd8049803202d200fc019003e009405a804900323d42024c061009238247fc8e9b13be03547ac8f5b086603e47aa401f803202d400f40b9821a0a0a05ac1fb0171007e00c80610a5a009400f86251ff203547c2401f80c214b431285cb1efa3ab470c80b513be3e04065801e817311e41418b5f068a02f408682f300a310fc52f83f1139e08ba015c5a511b500a67fc862501aa389200fcff90e4a00040958f811dc6007c7be81c1061202e41b887950346096401483f7090e00ac0f880511cc902d62198f8480a3025c08c822b022500960288025016a00646d640b58c4a00646e2402580a2009400c80610a9a382c74e821513be3e8c05a8237926e3d8a10ace0b1eba0f144aa8f5f034f06fc2198f62804b006402880610a9a0094312854d01df0ec426c8ff90e76399c78b80e70fd63e3a012c6251c3618947c483c5011e12940a587df017a1e2c22e8ee71352098429f84c9004a114c2438766816b136421980e71ebe068c72a405180a2156c02880610a9a02d40778daf078a0a4c3298db5086636c2077c54d0c4a026418e8dcf078a10cc3298dca81333fe43928098816b01842a684d9016a35ec3c8873b034a36c42198db503f23e7c06782a314e636ca05ac0610a9a18941d88ffb09b2367c6b987eb01ce373a04cc1f9016a03ba028c34900c2153419981a7013208546f18e0d06223fe400083db0ee61ef4392812b1c2610cc02842158c4a3fe435b80010e4a1eec3b9812b037e38740f18325086638820d3c36d00c2153404c818506da0ccc3f980e50ee60f2417d8320830b3fe411b874b030a1424130853f0b2a069c35a409986da136404c8003056208542cc41a58316000c0d241a783ba069a0c2c7f30e9a1dcc243833b08ba142422b8453055206143414237878a1adc3a6878b0ee6121c4d483370992235a112c3c5135209bc19b41298dd63f62074c1290176153c074403583521af41838034843f11f412b863680a30d5c02881e31c1d08561fb83c10ae108267af8e0b1caa02dc7b04137801e04da0c3c36b030e0a043248492840f09745a881ea83d307a47a94115801604520ffc0d507f22772064c0c901a9065e0cb8f50830f002c0c386f683d7003c1e283cb135107a606a877b16a20aca0d2c00f0349078e00582f8836706ac0d981ac838f05940d441979cc23df40cb8f0c835f168c0d786030d1a05920dfc00b126d06de0078936836b06dc0da825903e20bfa0dec0d507f21dec5a8874e836707740dd9006804f002401341b18882078a0d2c7f3022106761fd816c81d311c407441879fea04420bfc6b7022105ee2a483f482231dcc3be811082db11e45af82cb0689035e02085a701ae0ef41df841302f505a622e86a082bb29cc103858e82b70fec1b683fc82af13141cd405587920152031c59f07fe07f41d681dd0f5a018c39a83c10d560e643c4405583fa01520a9c6251f1d050e15d8224828302ac038413d8786039209bc3c90fbd01b603682cd00e104d60548536824f066c2d3815d0219049623c838b16bd04461b58350820f0f0c14940f5817a066a078c3e1050903b613285ec81c711bc198409988b611642438156800f001c04c842e8173001c05c40d987ae2d7a067c7910e760a72065c6cb0fa902e61b8874c816f0f240fb81e1038a1c6c2ba9006816b08fc7ff40b3801e0afa057c003015207b44a7870100da0fa406c40558c0e05b2028c00f0f39007e7c086f71b7d006600c801f017a126c22b837d08ba116c26782690ac6014405a870b01e20d2423f846f03e606741ae8365070a111421f87891f6614b402a80af1e4e3d9c6d78f69037e0a42057c10f06761db43128fa31f223d0c6e482510f29015600f849b017a116c267845708de07cc00c819d06ba0e1423f837d1f66) (ReplayFast.packedGroup 6 0x371200dc00d002a008c5af83e10036011423c834516be0f842ea82170506072c1c882130bde148429183730a4a15b413b86810aca026432f82ff0422082a032cf8f1dce0dd478b404588f20d145af83c1073612dc11784c9074e1e2c5a8876501aa370a00dc625050602f47738f1704c20aa40378e67003637140048044808f40642d1867d002e07b41e985c508de1784084858e8043072c030809305062d7c23c82170baa0f841a281b10722084c05385ef0a42148c13c83730a4a1df413b86811fea026418b80650396006c0aa8021031d008e0118047002a0034030808501061894735810b1f01020e04f8625010600441b5816f05de089a04fc5eb0c4a020e73283fb03ee3c4c154893d1ffa3b8c35c80bd00a1008e0238015001a018404981cb05062d7c23c82170baa049405e81b107c20d147fa86b90722084c2f785250a42148c1b982770d02026401180658ada159432f81b505fe06ec070820a808f005400680650106011c046c59f0cfa415c0b381ed027e1712041c5a3008e19f44a7816703da1714127861703a1011e02380830c4a05bc35b8ff90d521dcc3de87250d96023404f81e306da1d6c7ca409f9b9603446e6408d9b7e39947c0816905be3b8a041c0110c4a0642032c061012606f41418b5f08f2175409280bd03620f841a28ff50d721cbc3b2839b02da1f9c25b83f70c5e18d4117865b0486008c6c883871b39008e0aa81f10372008c0ed4015801a005403280831ea200440e68061011a36b406181cf03ba16340708e54811b020c0d38f508107024c21980f11ec600fc2b08dac80cb003400a8065011a073c0e6806108660384041801102de24dc72e408d80c20b3c7fc816f01aa10cc72e8db505be3b6c08e8f7880cb024c21980f1007e10cc0de809f1b6900fe06181cf113e1f1c1c988a100c9005600a803f1ea200447af800d00c205bc72a808d010a36b2046c9550a160f0c22e80171ec100fe00a8f5f001a00fc6d6808d1caa0a0c5af8479079a0f841a28f0307223d942f78487020102360498f6100363d8c0e5806108f203841a281bb06ca0e5a01fc009038205bc4898f651caa09ac16f8ed2802b023401f80150019020e7ac81ff02e607a200ac015002205bc35b8e591cbe1df41b58171016a38d200ac0610386394c7ad801507f606cc78083c1060a1d84028828b0db61ae42b980830f1a025c4b8408d801a023401f806101090236030803f059e0034065808c807f003401f80a9037a01840498b5f08f2085c2ea819d03620d1472e83910426168c0b680a70d160fdc17440a9807e0674057403f801a03040de80610036072c16f80e1024a06ec7fa8122803702a4260803f16be11e410b822307c217bc292801a818300340f38061001236dc16f8b5f08f204946c4827507c20d14379848d04d60e6c4e2839d096e0ad406089d4806311e41a2803100e1044e0fb801481c30b7c09a40cb8022011c030816f0d6e3fe400087730f7a1c9409580cb129e059c129824f10d6038472c81e31ae1038618b80ee819700040958ff90e4a1adc3de877301960db40f1875b1edd032e6d980d11b6102be6b8809f8eca0492046cf55001a01840b780011ca604ac16f8ed10faa36ac042c0af05be05d2028c3fb0efa1e2c1578740802b0fec04f400d802a0c4c0128051002a00347058f51078a021400b845d003e030c44f8f0303ba090c0d74085802a00347a8805108663d8c7b08e0b003e07e406181cf01f207141198365007101460128015001a382c7ae8f51003e072c028801708ba02b4264858f14e60bc4040c14f07de0382028c0151ebe00347a88f5d1c160f14030808d1ec201441188f6280a33d842e59019010a0b9200ac025002a01447b5800d1ea606dc7064051801a005400f8f531c1a01447b4867d002e032c22e832904860622028c3c90866194c7b34015804a02040288061001a00a400a8113078a0bb2089c9371c25020600a8051001a020204fc09f0efe1ed2040c0610052020400f81cb0cfa005c065845d015a0ca426482530b1e1a3407040818276383c1b5801708ba122a028c00d00a2058c7ac4051801a0054704801f027619f400b8f01065211741218112802b00940068051003e018401480151eae0c840db86531eea02047b74015801a22e402880610052007c00a814080a3007c03080291c22382445c8e1103061f7c05e836b006a383a006c00d00a200940fd8f68801b0094028800d03f63d82006c05103b200340f3c6b7024b1e2c3be812483b307ec708401388f2004a0e5c1cb10c101462d4828316be11e405e82f300a20d120d7cfe90dd23f620d1c00d11d506260898508802700641a2834700260bcc21f8a5f017a0fc44e7845282fb0e4c0e780c3031205f401c4191801236fa0c2c16f1cad02be0578fb282e707e41fc80c9126e035419a86d90ec2394c48d8f00825f04bc0618189017a41220b4c00912ee1f520b1c061037a03540148ff8828307842c686b7010a000406788ef0f8a1b340fa87530b6a016c25782c306360aac39486dc826707dc0c84129839e04d401a40458fb21aa447786eb0d96011208ec26b0589046600482d6822704a408e411183021b4c0b040e181c2053c099410d839e2304061410b802205ba077c03f02ca050407040a7842e135408482130441026607081650265)) (q (ReplayFast.packedGroup 6 0x1094229868f0ce2199c151862d113e06b40ea854d03ba07e42ca820e80470074006802b0042004c04c80410b4e159406e84d9017a2a2c2cc83f706161094229868f0cce18b40d581b303760092010c013003a026418b81cd001a0104063806100560b7c094815909b20ac42a7865508de16643eb845307ee0414243859b037600843128065041a0954017402180c2007c2a686c1046d007e00f8013001a03cc01e801d001a00ac00980f30132010401080770b4e159426c8a8b0b320c2c21284530d1e19c433382a30c5a0752010c01d001a00ac00980f3039a0104063806105be04a426c81590136166423783f70b25007e00e800d002603cc0158f511eb207e47ad801f1ca6028c3b080dc803f0184006801301e63a6c00e81cd018e0b7c0948ed101b636aa00ec019001a169c2b2856d001a169c2b280210046007c00e80130082018406e84d9017a16642f88671054614f40b7806f00220802010c023003a004c00680210096080a011c0190042003400985a70aca15b406b854f003e0074020806109b211bc2cc84530be212ec08286250ce20a8c011854d002200ec71781bb14c5008e00680130c4a01041d8818b1ccd008600680130b4e15942b680d701e6007c00e804109b211bc0cb859908a60fdc2f884870ce20d4c15187790e6e3ff42a1401f8032008a00ec019001a007c0108023001a004c0e5801d0082018406e84d90562035c05e859907ba151c23783f708a6034c06f8139006e06ec04b8133004b397c72a824b1c690086010800d0b4a018400e82cf0046004c020856509b20ac42cc85f10ce2199c151822d0d020ab418b807303ba23ba011c00d05ee0086006801f8ada0a9200ec01301e60032009c013003e005400684d90037163c1788a72802b072c0404013804a0054010833300c200a4009801d126e3a92009c00d00420ccc00a801f00c23a8c6f1801b1d42004c05b8e2a8037005403080251d46378c750801b1d4900860308015001a009405c8e9a802b009400c8014803b00ac006401b879208c200ac00d00c2005400f80c3113e03e418b85a709b200d416380bd118a0e0200ac00d054a15b4006801f0172004c00a806100520824006816f1cb206946e940159eae38240e180ce8027010c073841701ea1b1c26984cd00cd0036006801300c20eda009c01b0026008c00a401b802a006c009401580320094030800d1d3a378c009801f002a01d40618e9b03ba0f144f8813b1d490056030800d1d3a378c750801507a23a6a00ac1fb0027018400683b7001a004c01f80190042007400a8013001a18940308eb10c4a07340308031039e038475683c3022603241b140318c4a018402283c3019210cc018404580c23ab2010c01900260034010803f80c22422010c01d002a004c312802080633aac09e8d82804301840068ead1d623adc1e1828912aa38bc0428d84803b00640188019001a007403080151d5e3ad414180210cf636044eb8eb8803b006400e8031801a004c03086251d6206f42198eba803b004c00a801d00c200340108382803b11e41a28b5f07c20f04030839b0fce12dc3178635045e19cc340824f099200740ee8267074d00762ea81a900e207440558030802b0094009c00d00c23a8c009801d003201840068e9d1d360f0c01f81cd002a01140e780e1022638aa022ce9b078635ec167815b080a38ac24682df1ce500fe030800d1d3a3a6c1e18ea1051238ac04282df1af609c4044401d80c200340098e9b0052007400c8e9c803b01846f18ea300c20074750810708663a9200ec3c30ca5004e00c8015002601840068e9d007e01841418479025e1be41a28d7b091a0d9409280fd0e9a1bcc00e839c807f0054009800d00c23a8474e82830df200844eb8d7a802b0184753800d8032005400683128037011c046400d801a00fc022862502ce024c00a801b039e04ec7bf8dc9037e3e4a01fc01506260114312800d002a00fc0228083039a01847bf801102de39a416f81291b920bd40fc811481070a0c05e850904fe0aa47d781f90c4a0bd2022c0151eda00fc0228f53002210cc49b8f6a808b00540068283025e1d1c08e8dae807f0054189801b801a005400d803f021e00440308045010a05bc1864045802a006c01f810f002205bc00a800d0c4a0c747c88e69025a0b7c775403f802a006c00680611ea6004401f8085030900fe7b68f671b5e275c3a3818680370054006806105062d7c23c8021017a09dc1f083450a120e6c0ab89c5096e0ad41178661003609fc1548b8713a2031448f401b9ece3db408c8dae802b003400d80150047167c33e816703da17142c19056802b003400d8023039a0054030803f0106011406181cf03ba027c2c680e10ab9027e0088f7b1efa07e413187a6808b020c01f8023002a01143128f8f037e3712041c03f0046005414180bd0c4a019201fc00d0036008c0e68015007e020c06181cf03ba0184070809f002205bc49b88a4813f01dc3d3825904c2098c7718f851cca02f411f8194813307340b281c7035a07240d040838c4a020c49b86b71f0a373c7cc87730fdd020e00480111b7d00fe078803f037a04943b286251b9d008e219801b801a008c046801a808b36e42b08f7a80470034023801b8046006c00a800d00c2011404286251efa042c73340458c4a3df47c68f8b0262) (ReplayFast.packedGroup 6 0x1840ee801f0b2a3bf2004c00b000a188c004848700220a3c029801b0d5a01bc3a686cf1b4e38141b280c3039e0f1401c81dd00b1006e199862500fd00463b883c30c4a01c40318f4e8013188c00d828f00da0a3c0028333002211fc10e8e9701860774004401f8022003c027802f1bc1006e002800100a6006c027800f0022073c6f080e90f2e0e541da401b800a01bc70280430165002e002801900160db435b878b0ee61afc3a68487003e188c00d806f0106014c702401f800a0db4005874d000f121c0254005800200340038005003e014c03a831e803f030c0ee81cf001a0174147817d1e6a20ac268805f06ca0432003c031001a368c79a801f051e01dc20080071bfe019431180510d72106c77a401f801a014c009817700dd000600680230082007c0008027006a00f406c839f00260a3c0258029090e003c354858920623bf40768f4e807b0e7c7028013007a0a3a01ac0270046010400f8001073e004c147817900ce012c22e8487005200d4702803d8d5e37da01ac00f08c216247a540299dea1abc79a4027800216941cf8019004e004c03384d90096415c25a849d028a1a2c20982ea804f000401180270666169400c80670096159425a849d028a15140bd4027800205e418f402380ca000200fc00100ca000402080191c0200641cf801302f2012c0108f311dee121c007811f1e7d0006000800d006900060068623008200c4011801f00021ab4037806d0ed61e1c79a828f00a601e4702401f8062188c00f8f350592017c029828f009a3bd200fc0310c46003c008801f05923784029828f009a03ea00fc00f006202c4702818d00a60082009c0610c45000e219800d004600c402b802700260b7c010801f0006003400c806d0051007e01e800d0022228c748401380ae00f40068013004e015c01e800d108e168c00f807100d201f436986251c0e058474c401f804e015c011801f00d619f40f983cf002e18541e0845d0b8a3ef4264815c80fb3a440408dfc80e323ec79540578062011e006832c804b3c946d080251e55008e00680230c4500f623e825712d610cc31a829f00ad008e0068031065a008c01e800d00a601f2011c00d0c460224038800d00320a3c77b8ec902d6008c74a821f049a00ac13a86611e7e0aa41328a688047006400680311e62008c79d8017008e11740a58e008113003404480210c4606341fd800d0062022c03680ff067e3a640088f36811700c475e80fb0d8a3bfa044c00d0c460034147818d00623c8c748801100d900ae00c802a810f006472a406d87f601b2021c4c90085000e00c8f251e463ca4001817e8047000c01140858006081a028c00300a1020e00182248103000c0884079800607aa039c003033d01c6001824880df000c15e406d80060ae2035c003051501a6001818080cf000c1c0406580060372030c0030335015e00184aa80a7000c7d9404b80061a7a022c00308ad010e001845a807f000c08b40058006001201ec003011d00be0e783e51fc9006e00d8534804f0034311400983fa0fe426887b5066a20aa001c00d008a000c05d88a28007011400480490006009c42386251b52010c311859503ba06b41218ff90e961ad401886250d6e00bc04387730bd617dc1e086ef1e9900be2ca81dd01860f62001c0490bce000c013c03100220c7a001c03d108e009c001804305521adc2ca8ff90d621dcc3de81dd03be18943a586eb035206b40dd824304821a9412d825f1e920dac05f809c8007000c35b87730c4a00bc2d08f490006022c0af402f83163d12013c8470096030a004c031008a009c02488470012012c1b68043035206ec01f4027801201140218ef519fa33e40178dff009606b402981a9012e06ec4bb802680a702ec001806c809707742ca402f8012011402180490122051c3568243048a091c01786cf035a06ac22e81dd03760de40d18057007e18d416884e501420dbc0cc846305aa1c343d14045809600c40228f22809702ec748801100623c8a024c019006d011679780191e4a010c24680030d6e1b143a6877d07ee0dac79484331e5a05440818622808702f4020c00d0c4d00fe351800912ed00f6018831e8077171c2e284410c8500c600681790c46003401d803d004211e400c819d1e4a00c4024403d88f20d141c683910bde0a0c05e85d50032127402485250a42084201dc05302f2188c01d802116be0f0400c85fb006d00ee0248479068a2d7c21f81270baa0c6400c8623007610cc1c781430bde14942438521012a07c401e8e951b4a3c9477b800900f100f61a6806b1e5900ee093862303f611e4024834516be10fc00c8319007a0c5c0a4831507820b7c2ea839b138a00ec0e884b70ce6081434681a908a605540ee84c907ee0e8c3c187bf02da16dc79d403d868a02641cd89c50fce1a0431a824f01dd00ee18b8315087e0e6c0e885470352107c03440379e7e18947924031868a0e341c88b5f078217547f582230c46085c0188035803200a2018c5ef090e041429282110ee20a3a017c11b019a1f62015c00d1e4900a63128f3e804b002c0ad401b80363ce41ff8f3c803710041fd8f40802b006c00a40238022060a010c00d051d007e05e80e2803b158c41d4013801e00446f0400d8032008400f8013003a0264006804100c200ac01185a70aca136454585990616))) (q (q (ReplayFast.packedGroup 4 0x3c0c940118022003c009800d1bf9004e006807a80230194029802106d60024075832303fa1552007c00d001e00140008f2a801f00140058001024100161e4800b001e0784230801103a6016c1b3836b0da21cec3e1829d0c9a14042da82b709ce086c002832f0ebe1f4a002c4e70ce61cec14e864d05b20adc22e81e10b963f9c33b87f1008a406c155800506e5004600780110a023fe43e14011826e0b6c3fc827b07420f24072800f06ce0dac00888e710ad00467fd81e1053a08640528ff90f5a1f0c48b85b48017003c00483c90fca00241e4800f08ba0114243800b06721d143b6400b8792078400783690d6e1f14280800b0da21cec32682a703461802005cfe9029a016a004c00d00e2000601880010b3e159400c800909b2000c2b64009802a0042000c011113e1eac061859f0aca159c023800d002e19f400a800908ba112c07b800b0992188c01f80ad000237f2008c0110013136402585b10011004617080110002011c2a6800d0006188c796806f0055004600b846f0cfa01ac170859f03e615241e98009000601cc225803b046a002e2cf83010065002600b846f0cfa415c26c81e5003a01ca003c00d000b00140008009000e03d4032801e800f0004002800b001200441cf800700260a3a003c0070b1100466d380c300ca) (ReplayFast.packedGroup 3 0xc435c8f2303ae17d401240119bfa0014791400f801a0122004c0310012006400780111ea23d7c00c8f6300023d843038053010e07f40328f5d0a56231a008c009001e0044043800100323d847a88e0b1ec601547af4011801e002400080191ec23d447058f631ebe07841e487e10f8602140308f5c801f0024312801100020064030800f1f163df47c68f8900a60f0c70d81e1010a08a2008c0090042003c31281fd000200647c58f7d1f1a01543038e1b00ca3e241e1883e801f002400c8152801300c4006832d0026003c0088009001a014c7a3828f005a10040328ef90c460aa4160401380220034794400f8022)) (q (ReplayFast.packedGroup 2 0x188c01880650002001c3128f37000a381a000c00100323cec7018f3300163bea003c0091e45000e003839f000500266fe80050055001e00a8021001e0034004800700023cac009817900ca004200ac00f001a002400380011e5600c4791800500a637f2009c00f001a0024003800100323cb431181fd00a2) (ReplayFast.packedGroup 0 0x1a006401b800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27202 : (runProg 6 (evenMask 217) (s27202,get4 s27202 0) p27202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h50 h57 h66 h67 h77 h82 h83 h85 h89 h105 h114 h122 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s27202 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3881,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1168,Z5165,Z1168,Z1168⟩,⟨Z1996,Z5833,Z1996,Z1996⟩,⟨Z2838,(R Z6962 u83 83),Z2838,Z2838⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4864,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z5261,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2179 122),Z6102,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u125 (R u122 Z3191 122) 125),(R Z7186 u123 123),(R u125 (R u122 Z3191 122) 125),(R u125 (R u122 Z3191 122) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4970,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1628 32),Z5389,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z6418 u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3443,(R (R Z7434 u77 77) u89 89),Z3443,Z3443⟩⟩,⟨⟨Z746,Z5059,Z746,Z746⟩,⟨Z1848,Z5624,Z1848,Z1848⟩,⟨Z2660,Z6759,Z2660,Z2660⟩,⟨Z3660,(R Z7757 u123 123),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z159,Z4754,Z159,Z159⟩,⟨(R u32 Z1216 32),Z5185,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨Z2891,(R Z7025 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z365,Z4907,Z365,Z365⟩,⟨(R u96 Z1458 96),Z5280,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6164 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7242 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z591,Z4992,Z591,Z591⟩,⟨(R u96 Z1650 96),Z5417,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z6536,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,(R (R Z7484 u77 77) u123 123),Z3501,Z3501⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,Z5692,Z1873,Z1873⟩,⟨(R u113 Z2713 113),(R (R Z6807 u83 83) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4776,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5204,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z5994,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3006,(R Z7074 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z470,Z4928,Z470,Z470⟩,⟨(R u32 Z1534 32),Z5305,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2281 112),(R Z6250 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3337,(R Z7301 u77 77),Z3337,Z3337⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5013,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5505,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2469 48),Z6608,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3530,(R Z7608 u83 83),Z3530,Z3530⟩⟩,⟨⟨Z999,Z5108,Z999,Z999⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨Z2780,Z6848,Z2780,Z2780⟩,Z3813⟩⟩,⟨⟨⟨Z281,Z4817,Z281,Z281⟩,⟨Z1374,Z5236,Z1374,Z1374⟩,⟨Z2154,(R Z6043 u77 77),Z2154,Z2154⟩,⟨(R u125 Z3141 125),Z7128,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z498,Z4944,Z498,Z498⟩,⟨(R u32 Z1578 32),Z5342,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R Z6326 u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3395,Z7354,Z3395,Z3395⟩⟩,⟨⟨(R Z719 u77 77),Z5034,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5558,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6715,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7700 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1105 21),Z5139,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1963,Z5786,Z1963,Z1963⟩,⟨Z2818,(R Z6904 u83 83),Z2818,Z2818⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5170,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2007,Z5842,Z2007,Z2007⟩,⟨Z2853,(R Z6982 u89 89),Z2853,Z2853⟩⟩,⟨⟨Z330,Z4876,Z330,Z330⟩,⟨(R u32 Z1430 32),Z5266,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2207,(R Z6120 u83 83),Z2207,Z2207⟩,⟨Z3236,(R Z7193 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z544,Z4974,Z544,Z544⟩,⟨(R u32 Z1636 32),Z5395,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R (R Z6442 u83 83) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3449,(R (R Z7440 u77 77) u89 89),Z3449,Z3449⟩⟩,⟨⟨(R Z772 u77 77),Z5063,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1854,Z5658,Z1854,Z1854⟩,⟨Z2664,(R Z6768 u89 89),Z2664,Z2664⟩,⟨Z3668,(R Z7774 u123 123),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4761,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1229 96),Z5192,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2035 48),Z5887,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 Z2985 122),(R Z7040 u83 83),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z380,Z4913,Z380,Z380⟩,⟨(R u21 Z1483 21),Z5284,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2253 48),(R Z6182 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3319,Z7248,Z3319,Z3319⟩⟩,⟨⟨Z606,Z4996,Z606,Z606⟩,⟨(R u96 Z1654 96),Z5455,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6552,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3509,(R (R Z7582 u83 83) u89 89),Z3509,Z3509⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z5083,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5702,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R (R Z6816 u83 83) u123 123),Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨Z258,Z4785,Z258,Z258⟩,⟨(R Z1328 u18 18),Z5212,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2076 112),Z6008,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3015 57),(R Z7097 u83 83),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z477,Z4932,Z477,Z477⟩,⟨(R u96 Z1548 96),Z5309,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3351,(R Z7323 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z677,Z5017,Z677,Z677⟩,⟨Z1765,Z5524,Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R Z6622 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,(R (R Z7621 u83 83) u123 123),Z3559,Z3559⟩⟩,⟨⟨(R u82 Z1028 82),Z5113,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R Z2786 u114 114),(R Z6861 u123 123),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3821⟩⟩,⟨⟨⟨Z289,Z4824,Z289,Z289⟩,⟨Z1379,Z5247,Z1379,Z1379⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6059 u89 89),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7150 u123 123),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩,⟨⟨(R Z507 u66 66),Z4948,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1582 32),Z5359,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6334 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3415,Z7373,Z3415,Z3415⟩⟩,⟨⟨Z724,Z5043,Z724,Z724⟩,⟨Z1820,Z5566,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6726,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7707 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R u82 Z1138 82),Z5145,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1970,Z5800,Z1970,Z1970⟩,⟨Z2822,Z6912,Z2822,Z2822⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5174,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2016,Z5857,Z2016,Z2016⟩,⟨Z2866,(R Z6987 u89 89),Z2866,Z2866⟩⟩,⟨⟨(R Z349 u67 67),Z4888,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z5270,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2217 105),Z6138,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨(R Z3262 u123 123),(R (R Z7216 u83 83) u89 89),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z560 u67 67),Z4978,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1642 32),Z5401,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z6500 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3455,(R Z7449 u77 77),Z3455,Z3455⟩⟩,⟨⟨Z777,Z5067,Z777,Z777⟩,⟨Z1859,Z5676,Z1859,Z1859⟩,⟨Z2674,Z6775,Z2674,Z2674⟩,⟨Z3677,(R Z7806 u123 123),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z186,Z4767,Z186,Z186⟩,⟨(R u96 Z1238 96),Z5196,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z5958,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7053 u77 77),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z392,Z4917,Z392,Z392⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),Z6198,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3323,(R Z7263 u123 123),Z3323,Z3323⟩⟩,⟨⟨Z616,Z5000,Z616,Z616⟩,⟨(R u96 Z1658 96),Z5478,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2457 48),Z6570,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3515,(R Z7588 u83 83),Z3515,Z3515⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5093,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1906,Z5707,Z1906,Z1906⟩,⟨Z2754,(R Z6833 u89 89),Z2754,Z2754⟩,Z3762⟩⟩,⟨⟨⟨Z263,Z4795,Z263,Z263⟩,⟨(R u82 Z1350 82),Z5223,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u105 Z2122 105),(R Z6024 u123 123),(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨Z3077,(R (R Z7105 u83 83) u123 123),Z3077,Z3077⟩⟩,⟨⟨(R Z484 u9 9),Z4936,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1560 96),Z5328,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u125 Z2329 125),(R Z6288 u123 123),(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨Z3378,(R Z7343 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z689,Z5021,Z689,Z689⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5533,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6666 u123 123),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3566,(R Z7688 u89 89),Z3566,Z3566⟩⟩,⟨⟨(R Z1040 u83 83),Z5127,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨Z2797,Z6885,Z2797,Z2797⟩,Z3826⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4842,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5251,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R u105 Z2166 105),Z6070,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7175 u83 83),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩,⟨⟨Z512,Z4952,Z512,Z512⟩,⟨(R u96 Z1602 96),Z5368,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R (R Z6405 u83 83) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3427,(R Z7393 u123 123),Z3427,Z3427⟩⟩,⟨⟨Z738,Z5051,Z738,Z738⟩,⟨Z1828,Z5581,Z1828,Z1828⟩,⟨Z2645,(R Z6737 u89 89),Z2645,Z2645⟩,⟨Z3639,(R Z7719 u89 89),Z3639,Z3639⟩⟩,⟨⟨Z1148,Z5152,Z1148,Z1148⟩,⟨Z1974,Z5814,Z1974,Z1974⟩,⟨Z2830,Z6922,Z2830,Z2830⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨Z153,Z4745,Z153,Z153⟩,⟨(R u32 Z1209 32),Z5181,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨Z2879,(R Z6999 u123 123),Z2879,Z2879⟩⟩,⟨⟨Z354,Z4901,Z354,Z354⟩,⟨(R u96 Z1451 96),Z5274,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2228 105),Z6152,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7225 u83 83) u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z565,Z4983,Z565,Z565⟩,⟨(R u96 Z1646 96),Z5407,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R Z6516 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,(R (R Z7466 u77 77) u123 123),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5071,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1866,Z5686,Z1866,Z1866⟩,⟨(R Z2678 u114 114),(R Z6787 u77 77),(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3707,(R Z7844 u123 123),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4772,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5200,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z5978 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z7060,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4924,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1530 32),Z5301,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2274 112),Z6220,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3328,(R Z7285 u123 123),Z3328,Z3328⟩⟩,⟨⟨Z628,Z5004,Z628,Z628⟩,⟨(R (R Z1735 u33 33) u50 50),Z5488,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z6586,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3522,(R Z7597 u83 83),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5101,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1919 u97 97),Z5733,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2764,Z6839,Z2764,Z2764⟩,Z3794⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4805,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1360,Z5228,Z1360,Z1360⟩,⟨(R (R u105 (R Z2134 u97 97) 105) u121 121),Z6035,(R (R u105 (R Z2134 u97 97) 105) u121 121),(R (R u105 (R Z2134 u97 97) 105) u121 121)⟩,⟨(R u125 Z3133 125),(R Z7122 u89 89),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z491,Z4940,Z491,Z491⟩,⟨(R u32 Z1574 32),Z5334,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u125 (R u105 Z2338 105) 125),(R Z6312 u77 77),(R u125 (R u105 Z2338 105) 125),(R u125 (R u105 Z2338 105) 125)⟩,⟨Z3388,(R Z7348 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z695,Z5030,Z695,Z695⟩,⟨Z1799,Z5549,Z1799,Z1799⟩,⟨(R u112 Z2482 112),(R Z6684 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3595,(R Z7693 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5134,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R (R Z2810 u51 51) u53 53),Z6897,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3830⟩⟩,⟨⟨⟨Z308,Z4854,Z308,Z308⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5257,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R u122 (R u105 Z2170 105) 122),Z6084,(R u122 (R u105 Z2170 105) 122),(R u122 (R u105 Z2170 105) 122)⟩,⟨(R Z3182 u61 61),Z7180,(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z531,Z4966,Z531,Z531⟩,⟨(R u96 Z1606 96),Z5378,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z6409 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R (R Z7417 u77 77) u83 83),Z3436,Z3436⟩⟩,⟨⟨Z742,Z5055,Z742,Z742⟩,⟨Z1843,Z5585,Z1843,Z1843⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6751 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3645,(R (R Z7728 u89 89) u123 123),Z3645,Z3645⟩⟩,⟨⟨(R u21 Z1161 21),Z5160,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1989,Z5819,Z1989,Z1989⟩,⟨Z2834,(R (R Z6935 u77 77) u89 89),Z2834,Z2834⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,Z5166,Z1173,Z1173⟩,⟨Z2001,Z5836,Z2001,Z2001⟩,⟨Z2839,(R Z6966 u83 83),Z2839,Z2839⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4866,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1420 32),Z5263,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2180,Z6106,Z2180,Z2180⟩,⟨Z3211,(R (R Z7189 u77 77) u83 83),Z3211,Z3211⟩⟩,⟨⟨Z539,Z4971,Z539,Z539⟩,⟨(R u32 Z1630 32),Z5390,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2401,(R Z6428 u83 83),Z2401,Z2401⟩,⟨Z3445,(R (R Z7435 u77 77) u89 89),Z3445,Z3445⟩⟩,⟨⟨Z749,Z5060,Z749,Z749⟩,⟨Z1850,Z5649,Z1850,Z1850⟩,⟨Z2661,Z6760,Z2661,Z2661⟩,⟨Z3661,(R Z7761 u123 123),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,Z4756,Z160,Z160⟩,⟨(R u32 Z1218 32),Z5186,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z5871,Z2027,Z2027⟩,⟨Z2892,(R Z7029 u123 123),Z2892,Z2892⟩⟩,⟨⟨Z377,Z4909,Z377,Z377⟩,⟨Z1466,Z5281,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z6174 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7243 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z593,Z4993,Z593,Z593⟩,⟨(R u96 Z1651 96),Z5422,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z6546,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,(R (R Z7578 u83 83) u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u82 Z920 82),Z5080,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5694,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6808 u83 83),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4777,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,Z5205,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5996,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3009,(R Z7076 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z471,Z4929,Z471,Z471⟩,⟨(R u32 Z1535 32),Z5306,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2285 112),(R Z6252 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3338,(R (R Z7305 u77 77) u123 123),Z3338,Z3338⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5014,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5506,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2471 48),Z6610,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,(R (R Z7610 u83 83) u123 123),Z3531,Z3531⟩⟩,⟨⟨Z1014,Z5109,Z1014,Z1014⟩,⟨Z1930,Z5749,Z1930,Z1930⟩,⟨(R Z2781 u114 114),Z6852,(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3816⟩⟩,⟨⟨⟨Z282,Z4818,Z282,Z282⟩,⟨Z1375,Z5237,Z1375,Z1375⟩,⟨(R (R Z2157 u41 41) u58 58),(R Z6044 u77 77),(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u125 Z3147 125),Z7133,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z501,Z4945,Z501,Z501⟩,⟨(R u32 Z1579 32),Z5353,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R Z6328 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3397,(R Z7360 u123 123),Z3397,Z3397⟩⟩,⟨⟨(R Z720 u77 77),Z5035,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5559,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),(R Z6718 u83 83),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R Z7701 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R Z1121 u18 18),Z5141,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1966,Z5787,Z1966,Z1966⟩,⟨Z2819,(R Z6906 u89 89),Z2819,Z2819⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5171,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2010,Z5848,Z2010,Z2010⟩,⟨Z2862,(R Z6983 u89 89),Z2862,Z2862⟩⟩,⟨⟨Z341,Z4881,Z341,Z341⟩,⟨(R u32 Z1431 32),Z5267,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2208,(R Z6126 u89 89),Z2208,Z2208⟩,⟨(R u125 Z3251 125),(R Z7194 u77 77),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩,⟨⟨Z545,Z4975,Z545,Z545⟩,⟨(R u32 Z1638 32),Z5396,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2405 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3451,(R (R (R Z7442 u77 77) u89 89) u123 123),Z3451,Z3451⟩⟩,⟨⟨(R Z773 u77 77),Z5064,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1856,Z5659,Z1856,Z1856⟩,⟨Z2671,Z6769,Z2671,Z2671⟩,⟨Z3670,(R Z7785 u123 123),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4763,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1232 96),Z5193,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2038 48),(R Z5903 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2988 122),(R Z7042 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z382,Z4914,Z382,Z382⟩,⟨(R Z1489 u61 61),Z5285,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2254 48),(R Z6190 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,Z7253,Z3320,Z3320⟩⟩,⟨⟨Z612,Z4997,Z612,Z612⟩,⟨(R u96 Z1655 96),Z5459,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6556,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3510,(R (R Z7583 u83 83) u89 89),Z3510,Z3510⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z5086,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1899,Z5703,Z1899,Z1899⟩,⟨Z2748,(R Z6829 u89 89),Z2748,Z2748⟩,Z3759⟩⟩,⟨⟨⟨Z260,Z4789,Z260,Z260⟩,⟨(R (R Z1333 u18 18) u58 58),Z5213,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u105 Z2110 105),Z6012,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3018,(R Z7098 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u9 9),Z4933,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1556 96),Z5310,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2304,Z6276,Z2304,Z2304⟩,⟨Z3352,(R Z7324 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z678,Z5018,Z678,Z678⟩,⟨Z1770,Z5526,Z1770,Z1770⟩,⟨(R u112 Z2475 112),(R Z6624 u123 123),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,(R Z7623 u83 83),Z3560,Z3560⟩⟩,⟨⟨(R u82 Z1029 82),Z5114,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1948,Z5760,Z1948,Z1948⟩,⟨Z2787,(R Z6872 u123 123),Z2787,Z2787⟩,Z3823⟩⟩,⟨⟨⟨Z293,Z4825,Z293,Z293⟩,⟨Z1380,Z5248,Z1380,Z1380⟩,⟨(R Z2162 u58 58),Z6062,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7161 u123 123),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z509 u66 66),Z4949,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1599 96),Z5361,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z6336 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,(R Z7375 u123 123),Z3417,Z3417⟩⟩,⟨⟨Z735,Z5044,Z735,Z735⟩,⟨Z1821,Z5568,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6729 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7708 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R u82 Z1139 82),Z5146,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1971,Z5804,Z1971,Z1971⟩,⟨Z2827,(R Z6915 u123 123),Z2827,Z2827⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),Z4741,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨Z1201,Z5176,Z1201,Z1201⟩,⟨Z2017,Z5858,Z2017,Z2017⟩,⟨Z2867,(R Z6988 u89 89),Z2867,Z2867⟩⟩,⟨⟨(R Z351 u67 67),Z4892,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z5271,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2219 105),Z6146,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3264,(R Z7217 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R Z562 u67 67),Z4979,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1643 96),Z5402,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R Z6504 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R (R Z7451 u77 77) u123 123),Z3456,Z3456⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5068,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1860,Z5679,Z1860,Z1860⟩,⟨(R Z2675 u114 114),(R Z6777 u123 123),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3680,(R Z7813 u123 123),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z187,Z4768,Z187,Z187⟩,⟨(R u96 Z1241 96),Z5197,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z5962,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z7055 u83 83),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z403,Z4921,Z403,Z403⟩,⟨(R u32 Z1521 32),Z5294,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2261 48),Z6202,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R Z7270 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z617,Z5001,Z617,Z617⟩,⟨Z1712,Z5480,Z1712,Z1712⟩,⟨(R u48 Z2458 48),Z6578,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3517,(R Z7592 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5094,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1907,Z5720,Z1907,Z1907⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6834 u89 89),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3763⟩⟩,⟨⟨⟨Z265,Z4797,Z265,Z265⟩,⟨(R u122 (R u82 Z1351 82) 122),Z5224,(R u122 (R u82 Z1351 82) 122),(R u122 (R u82 Z1351 82) 122)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z6030,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨(R Z3078 u58 58),(R Z7118 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z486,Z4937,Z486,Z486⟩,⟨(R u96 Z1561 96),Z5330,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2332 105),(R (R Z6298 u77 77) u83 83),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3380,(R Z7344 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z692,Z5026,Z692,Z692⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5537,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6668 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3579,(R Z7689 u89 89),Z3579,Z3579⟩⟩,⟨⟨(R u21 Z1044 21),Z5130,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1954,Z5770,Z1954,Z1954⟩,⟨Z2807,(R Z6890 u89 89),Z2807,Z2807⟩,Z3827⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4843,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5254,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u105 Z2167 105),Z6078,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3158,(R Z7177 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z518,Z4956,Z518,Z518⟩,⟨(R u96 Z1603 96),Z5374,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R (R Z6406 u83 83) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,(R (R (R Z7412 u77 77) u83 83) u89 89),Z3430,Z3430⟩⟩,⟨⟨Z739,Z5052,Z739,Z739⟩,⟨Z1830,Z5582,Z1830,Z1830⟩,⟨Z2646,(R Z6746 u123 123),Z2646,Z2646⟩,⟨Z3641,(R (R Z7721 u89 89) u123 123),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1151 21),Z5153,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1975,Z5815,Z1975,Z1975⟩,⟨Z2831,Z6926,Z2831,Z2831⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z154,Z4749,Z154,Z154⟩,⟨(R u32 Z1210 32),Z5182,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨Z2887,(R Z7007 u123 123),Z2887,Z2887⟩⟩,⟨⟨Z357,Z4903,Z357,Z357⟩,⟨(R u96 Z1452 96),Z5275,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2230 105),Z6154,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7238 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z567,Z4985,Z567,Z567⟩,⟨(R u96 Z1647 96),Z5413,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6518 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,(R Z7474 u77 77),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5072,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1869,Z5687,Z1869,Z1869⟩,⟨(R Z2680 u114 114),(R Z6788 u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4773,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1247 96),Z5201,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z5986 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3000 57),Z7064,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z4925,(R u105 (R u65 Z441 65) 105),(R u105 (R u65 Z441 65) 105)⟩,⟨(R u32 Z1531 32),Z5302,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2275 112),(R Z6226 u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3331,(R Z7288 u123 123),Z3331,Z3331⟩⟩,⟨⟨Z634,Z5006,Z634,Z634⟩,⟨(R (R Z1736 u33 33) u50 50),Z5497,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),(R Z6594 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3524,(R Z7600 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z989,Z5104,Z989,Z989⟩,⟨(R Z1920 u97 97),Z5743,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2770,Z6843,Z2770,Z2770⟩,Z3799⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4812,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1363,Z5229,Z1363,Z1363⟩,⟨(R (R u105 (R Z2135 u97 97) 105) u121 121),Z6036,(R (R u105 (R Z2135 u97 97) 105) u121 121),(R (R u105 (R Z2135 u97 97) 105) u121 121)⟩,⟨(R u125 Z3134 125),(R Z7123 u89 89),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z492,Z4941,Z492,Z492⟩,⟨(R u32 Z1575 32),Z5337,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,(R Z6314 u77 77),Z2348,Z2348⟩,⟨Z3390,(R Z7349 u89 89),Z3390,Z3390⟩⟩,⟨⟨Z697,Z5031,Z697,Z697⟩,⟨Z1808,Z5555,Z1808,Z1808⟩,⟨(R u112 Z2483 112),(R Z6694 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3613,(R (R Z7695 u89 89) u123 123),Z3613,Z3613⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5136,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1958,Z5783,Z1958,Z1958⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6899 u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3831⟩⟩,⟨⟨⟨Z309,Z4860,Z309,Z309⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R u105 Z2171 105),Z6086,(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R Z3184 u58 58),Z7182,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4967,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),Z5379,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6410 u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R (R Z7418 u77 77) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z743,Z5056,Z743,Z743⟩,⟨Z1845,Z5586,Z1845,Z1845⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6753 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3649,Z7737,Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1162 21),Z5161,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1990,Z5821,Z1990,Z1990⟩,⟨Z2835,(R Z6936 u77 77),Z2835,Z2835⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3884,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1194,Z5167,Z1194,Z1194⟩,⟨Z2002,Z5837,Z2002,Z2002⟩,⟨Z2840,(R Z6967 u83 83),Z2840,Z2840⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4868,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5264,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2182 122),(R Z6110 u77 77),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3234 u61 61),(R (R Z7191 u77 77) u89 89),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z541,Z4972,Z541,Z541⟩,⟨(R u32 Z1633 32),Z5391,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R Z6432 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3446,(R (R Z7436 u77 77) u89 89),Z3446,Z3446⟩⟩,⟨⟨Z770,Z5061,Z770,Z770⟩,⟨Z1851,Z5652,Z1851,Z1851⟩,⟨Z2662,(R Z6762 u123 123),Z2662,Z2662⟩,⟨Z3663,(R Z7764 u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z161,Z4757,Z161,Z161⟩,⟨(R u32 Z1219 32),Z5188,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7032 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z378,Z4910,Z378,Z378⟩,⟨Z1472,Z5282,Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R Z6175 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3317,(R Z7244 u89 89),Z3317,Z3317⟩⟩,⟨⟨Z594,Z4994,Z594,Z594⟩,⟨(R u96 Z1652 96),Z5430,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6548,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,(R (R Z7579 u83 83) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5081,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5695,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2719 113),(R Z6809 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4778,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1310,Z5206,Z1310,Z1310⟩,⟨(R u112 Z2073 112),Z5998,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3011 57),(R Z7078 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨(R u96 Z1546 96),Z5307,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2286 112),Z6254,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,(R (R Z7321 u83 83) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z671,Z5015,Z671,Z671⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5508,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),Z6612,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3533,(R Z7618 u83 83),Z3533,Z3533⟩⟩,⟨⟨(R Z1015 u18 18),Z5110,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨(R Z2782 u114 114),(R Z6854 u123 123),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3817⟩⟩,⟨⟨⟨Z283,Z4819,Z283,Z283⟩,⟨Z1376,Z5239,Z1376,Z1376⟩,⟨(R Z2158 u41 41),(R Z6050 u83 83),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u125 Z3151 125),(R Z7135 u123 123),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩,⟨⟨Z504,Z4946,Z504,Z504⟩,⟨(R u32 Z1580 32),Z5356,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R Z6330 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3399,Z7364,Z3399,Z3399⟩⟩,⟨⟨(R Z721 u77 77),Z5036,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1818,Z5563,Z1818,Z1818⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z6720 u89 89),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3618,(R (R Z7703 u89 89) u123 123),Z3618,Z3618⟩⟩,⟨⟨(R u82 Z1133 82),Z5143,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨Z2820,Z6907,Z2820,Z2820⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4734,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u85 85),Z5172,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2013,Z5849,Z2013,Z2013⟩,⟨Z2864,(R Z6984 u89 89),Z2864,Z2864⟩⟩,⟨⟨(R Z347 u67 67),Z4885,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),Z5268,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,Z6130,Z2209,Z2209⟩,⟨(R u125 Z3252 125),(R Z7196 u77 77),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨Z548,Z4976,Z548,Z548⟩,⟨(R u32 Z1639 32),Z5397,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2406 48),(R Z6494 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R Z7444 u77 77),Z3452,Z3452⟩⟩,⟨⟨(R Z774 u77 77),Z5065,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨Z2672,Z6770,Z2672,Z2672⟩,⟨Z3672,(R Z7789 u123 123),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z184,Z4764,Z184,Z184⟩,⟨(R u96 Z1235 96),Z5194,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2039 48),Z5954,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2991 122),Z7049,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z385,Z4915,Z385,Z385⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5287,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6192 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3321,(R Z7255 u123 123),Z3321,Z3321⟩⟩,⟨⟨Z613,Z4998,Z613,Z613⟩,⟨(R u96 Z1656 96),Z5472,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2453,(R Z6562 u123 123),Z2453,Z2453⟩,⟨Z3512,(R (R Z7584 u83 83) u89 89),Z3512,Z3512⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z5087,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1900,Z5704,Z1900,Z1900⟩,⟨Z2749,(R Z6830 u89 89),Z2749,Z2749⟩,Z3760⟩⟩,⟨⟨⟨Z261,Z4791,Z261,Z261⟩,⟨(R u82 Z1347 82),Z5217,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u105 Z2113 105),Z6016,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨Z3052,(R Z7099 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R Z481 u9 9),Z4934,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1557 96),Z5312,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u105 Z2326 105),Z6278,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3372,(R Z7326 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R (R Z1786 u33 33) u51 51),Z5528,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6656,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,(R (R Z7625 u83 83) u123 123),Z3561,Z3561⟩⟩,⟨⟨(R u82 Z1030 82),Z5116,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1950,Z5764,Z1950,Z1950⟩,⟨Z2795,(R Z6876 u123 123),Z2795,Z2795⟩,Z3824⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4838,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1385,Z5249,Z1385,Z1385⟩,⟨(R u105 Z2164 105),Z6064,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u125 Z3155 125),(R Z7165 u123 123),(R u125 Z3155 125),(R u125 Z3155 125)⟩⟩,⟨⟨(R Z510 u66 66),Z4950,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1600 96),Z5362,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R (R Z6342 u77 77) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3420,(R Z7386 u123 123),Z3420,Z3420⟩⟩,⟨⟨Z736,Z5045,Z736,Z736⟩,⟨Z1822,Z5570,Z1822,Z1822⟩,⟨(R (R Z2626 u83 83) u123 123),Z6731,(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,⟨Z3633,(R (R Z7710 u89 89) u123 123),Z3633,Z3633⟩⟩,⟨⟨(R u82 Z1140 82),Z5147,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1972,Z5811,Z1972,Z1972⟩,⟨Z2828,(R Z6919 u83 83),Z2828,Z2828⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨Z141,Z4743,Z141,Z141⟩,⟨(R u32 Z1203 32),Z5178,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5859,Z2018,Z2018⟩,⟨Z2869,(R (R Z6990 u89 89) u123 123),Z2869,Z2869⟩⟩,⟨⟨(R Z352 u67 67),Z4899,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),Z5272,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7218 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z563 u67 67),Z4981,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1644 96),Z5404,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z6510 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R Z7455 u77 77),Z3460,Z3460⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5069,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1863,Z5680,Z1863,Z1863⟩,⟨(R Z2676 u114 114),(R Z6783 u77 77),(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3684,(R Z7835 u123 123),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4769,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5198,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z5966,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7057 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z404,Z4922,Z404,Z404⟩,⟨(R u32 Z1522 32),Z5296,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2269 112),Z6212,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3326,Z7278,Z3326,Z3326⟩⟩,⟨⟨Z621,Z5002,Z621,Z621⟩,⟨Z1725,Z5481,Z1725,Z1725⟩,⟨(R u48 Z2460 48),Z6580,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3519,(R Z7593 u83 83),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5096,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1911,Z5721,Z1911,Z1911⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6835 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3764⟩⟩,⟨⟨⟨Z267,Z4799,Z267,Z267⟩,⟨(R u122 Z1352 122),Z5225,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6032,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨(R u122 Z3092 122),(R Z7119 u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z488,Z4938,Z488,Z488⟩,⟨Z1572,Z5332,Z1572,Z1572⟩,⟨(R u125 (R u105 Z2333 105) 125),(R (R Z6306 u77 77) u89 89),(R u125 (R u105 Z2333 105) 125),(R u125 (R u105 Z2333 105) 125)⟩,⟨Z3384,(R Z7345 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z693,Z5028,Z693,Z693⟩,⟨Z1796,Z5543,Z1796,Z1796⟩,⟨(R u112 Z2480 112),Z6674,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3589,(R Z7691 u89 89),Z3589,Z3589⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5132,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1955,Z5772,Z1955,Z1955⟩,⟨(R (R Z2808 u51 51) u53 53),Z6892,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3828⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4847,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5255,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R u122 (R u105 Z2168 105) 122),Z6080,(R u122 (R u105 Z2168 105) 122),(R u122 (R u105 Z2168 105) 122)⟩,⟨(R (R Z3179 u58 58) u61 61),Z7178,(R (R Z3179 u58 58) u61 61),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨Z519,Z4958,Z519,Z519⟩,⟨(R u96 Z1604 96),Z5375,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z6407 u83 83) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,(R (R Z7413 u77 77) u83 83),Z3433,Z3433⟩⟩,⟨⟨Z740,Z5053,Z740,Z740⟩,⟨Z1832,Z5583,Z1832,Z1832⟩,⟨Z2647,Z6748,Z2647,Z2647⟩,⟨Z3642,(R Z7723 u89 89),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1159 21),Z5155,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1976,Z5816,Z1976,Z1976⟩,⟨Z2832,(R Z6930 u123 123),Z2832,Z2832⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z155,Z4751,Z155,Z155⟩,⟨(R u32 Z1212 32),Z5183,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2023,Z5868,Z2023,Z2023⟩,⟨Z2888,(R Z7014 u123 123),Z2888,Z2888⟩⟩,⟨⟨Z359,Z4904,Z359,Z359⟩,⟨(R u96 Z1456 96),Z5276,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u123 123),Z6156,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7239 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z588,Z4986,Z588,Z588⟩,⟨(R u96 Z1648 96),Z5414,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6520 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,(R (R Z7477 u77 77) u123 123),Z3498,Z3498⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5074,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1870,Z5689,Z1870,Z1870⟩,⟨(R u113 Z2708 113),(R Z6789 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4774,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1255,Z5202,Z1255,Z1255⟩,⟨(R u112 Z2064 112),Z5990,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3003 57),(R Z7066 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4926,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u32 Z1532 32),Z5303,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2279 112),(R Z6242 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,(R (R Z7294 u77 77) u83 83),Z3333,Z3333⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5007,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5502,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R Z6596 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3525,(R Z7601 u83 83),Z3525,Z3525⟩⟩,⟨⟨Z995,Z5106,Z995,Z995⟩,⟨(R Z1922 u97 97),Z5744,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2774,Z6844,Z2774,Z2774⟩,Z3800⟩⟩,⟨⟨⟨Z276,Z4814,Z276,Z276⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨Z2136,Z6040,Z2136,Z2136⟩,⟨(R u125 Z3139 125),(R Z7124 u89 89),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z495,Z4942,Z495,Z495⟩,⟨(R u32 Z1576 32),Z5338,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R Z6316 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3393,(R (R Z7351 u89 89) u123 123),Z3393,Z3393⟩⟩,⟨⟨Z715,Z5032,Z715,Z715⟩,⟨(R (R Z1813 u67 67) u97 97),Z5556,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6696 u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,(R Z7697 u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1095,Z5137,Z1095,Z1095⟩,⟨Z1959,Z5784,Z1959,Z1959⟩,⟨Z2816,Z6901,Z2816,Z2816⟩,Z3832⟩⟩,⟨⟨⟨Z310,Z4861,Z310,Z310⟩,⟨(R u32 Z1414 32),Z5259,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u122 (R u105 Z2172 105) 122),(R Z6094 u123 123),(R u122 (R u105 Z2172 105) 122),(R u122 (R u105 Z2172 105) 122)⟩,⟨(R u125 (R u122 Z3189 122) 125),Z7183,(R u125 (R u122 Z3189 122) 125),(R u125 (R u122 Z3189 122) 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4968,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),Z5380,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6411 u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R (R Z7419 u77 77) u83 83),Z3439,Z3439⟩⟩,⟨⟨Z744,Z5057,Z744,Z744⟩,⟨Z1846,Z5597,Z1846,Z1846⟩,⟨(R (R Z2652 u50 50) u51 51),Z6754,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3651,(R Z7739 u123 123),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1164 21),Z5163,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1991,Z5822,Z1991,Z1991⟩,⟨Z2836,(R (R Z6960 u83 83) u89 89),Z2836,Z2836⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5168,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2006,Z5841,Z2006,Z2006⟩,⟨Z2841,(R (R Z6969 u83 83) u123 123),Z2841,Z2841⟩⟩,⟨⟨Z329,Z4875,Z329,Z329⟩,⟨(R u32 Z1426 32),Z5265,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R Z6118 u83 83),Z2189,Z2189⟩,⟨(R Z3235 u61 61),(R Z7192 u77 77),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z542,Z4973,Z542,Z542⟩,⟨(R u32 Z1635 32),Z5393,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2403 48),(R Z6434 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3447,(R (R Z7438 u77 77) u89 89),Z3447,Z3447⟩⟩,⟨⟨(R Z771 u77 77),Z5062,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1852,Z5656,Z1852,Z1852⟩,⟨Z2663,(R Z6764 u77 77),Z2663,Z2663⟩,⟨Z3665,Z7772,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4760,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,Z5883,Z2030,Z2030⟩,⟨(R u122 Z2984 122),Z7037,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z379,Z4911,Z379,Z379⟩,⟨(R u21 Z1474 21),Z5283,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2249 48),(R Z6176 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3318,(R (R Z7246 u89 89) u123 123),Z3318,Z3318⟩⟩,⟨⟨Z600,Z4995,Z600,Z600⟩,⟨(R u96 Z1653 96),Z5453,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6550,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,(R (R Z7580 u83 83) u89 89),Z3506,Z3506⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z5082,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5697,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z6814 u83 83),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩,Z3756⟩⟩,⟨⟨⟨Z247,Z4779,Z247,Z247⟩,⟨Z1313,Z5211,Z1313,Z1313⟩,⟨(R u112 Z2074 112),Z6006,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3012 57),(R (R Z7096 u83 83) u89 89),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z475,Z4931,Z475,Z475⟩,⟨(R u96 Z1547 96),Z5308,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2287 112),Z6262,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3341,(R Z7322 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z676,Z5016,Z676,Z676⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5522,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),Z6614,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3542,(R Z7619 u83 83),Z3542,Z3542⟩⟩,⟨⟨(R u82 Z1027 82),Z5111,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1934,Z5758,Z1934,Z1934⟩,⟨(R Z2785 u114 114),Z6858,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3820⟩⟩,⟨⟨⟨Z287,Z4822,Z287,Z287⟩,⟨Z1377,Z5242,Z1377,Z1377⟩,⟨(R (R Z2159 u41 41) u58 58),(R Z6058 u89 89),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7143 u123 123),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩,⟨⟨(R Z506 u66 66),Z4947,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1581 32),Z5357,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R Z6332 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3412,(R Z7368 u123 123),Z3412,Z3412⟩⟩,⟨⟨Z723,Z5042,Z723,Z723⟩,⟨Z1819,Z5564,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6721,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R Z7706 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R u82 Z1134 82),Z5144,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1969,Z5793,Z1969,Z1969⟩,⟨Z2821,Z6908,Z2821,Z2821⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u83 83),Z5173,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2014,Z5852,Z2014,Z2014⟩,⟨Z2865,(R Z6986 u89 89),Z2865,Z2865⟩⟩,⟨⟨(R Z348 u67 67),Z4887,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),Z5269,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2210 u41 41),Z6134,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u125 Z3253 125),(R (R Z7200 u77 77) u123 123),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R Z559 u67 67),Z4977,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1640 32),Z5399,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2407 48),(R Z6498 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7447 u77 77),Z3454,Z3454⟩⟩,⟨⟨Z775,Z5066,Z775,Z775⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨Z2673,Z6771,Z2673,Z2673⟩,⟨Z3675,(R Z7792 u123 123),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z185,Z4766,Z185,Z185⟩,⟨(R u96 Z1236 96),Z5195,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z5956,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7051 u123 123),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z386,Z4916,Z386,Z386⟩,⟨Z1519,Z5292,Z1519,Z1519⟩,⟨(R u48 Z2259 48),Z6196,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3322,Z7260,Z3322,Z3322⟩⟩,⟨⟨Z614,Z4999,Z614,Z614⟩,⟨(R u96 Z1657 96),Z5477,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2456 48),(R Z6564 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3514,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3514,Z3514⟩⟩,⟨⟨Z941,Z5091,Z941,Z941⟩,⟨Z1901,Z5706,Z1901,Z1901⟩,⟨Z2750,(R Z6831 u89 89),Z2750,Z2750⟩,Z3761⟩⟩,⟨⟨⟨Z262,Z4793,Z262,Z262⟩,⟨(R u122 (R u82 Z1348 82) 122),Z5221,(R u122 (R u82 Z1348 82) 122),(R u122 (R u82 Z1348 82) 122)⟩,⟨(R u105 Z2116 105),(R Z6022 u123 123),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R Z3075 u58 58),(R Z7103 u83 83),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z483 u9 9),Z4935,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1559 96),Z5327,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u125 (R u105 Z2327 105) 125),(R Z6286 u123 123),(R u125 (R u105 Z2327 105) 125),(R u125 (R u105 Z2327 105) 125)⟩,⟨Z3375,(R (R Z7330 u83 83) u123 123),Z3375,Z3375⟩⟩,⟨⟨Z680,Z5020,Z680,Z680⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5531,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6658,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3564,(R (R Z7628 u83 83) u123 123),Z3564,Z3564⟩⟩,⟨⟨(R u82 Z1031 82),Z5122,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨Z2796,(R Z6879 u123 123),Z2796,Z2796⟩,Z3825⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4839,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1407 u83 83) u89 89),Z5250,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u122 (R u105 Z2165 105) 122),Z6066,(R u122 (R u105 Z2165 105) 122),(R u122 (R u105 Z2165 105) 122)⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7168 u123 123),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩,⟨⟨(R Z511 u66 66),Z4951,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1601 96),Z5363,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z6344 u77 77) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3424,(R Z7390 u123 123),Z3424,Z3424⟩⟩,⟨⟨Z737,Z5046,Z737,Z737⟩,⟨Z1827,Z5575,Z1827,Z1827⟩,⟨Z2628,Z6732,Z2628,Z2628⟩,⟨Z3635,(R Z7718 u89 89),Z3635,Z3635⟩⟩,⟨⟨(R Z1145 u85 85),Z5151,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1973,Z5813,Z1973,Z1973⟩,⟨Z2829,(R Z6921 u89 89),Z2829,Z2829⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨Z152,Z4744,Z152,Z152⟩,⟨(R u32 Z1206 32),Z5179,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2019,Z5860,Z2019,Z2019⟩,⟨Z2870,Z6992,Z2870,Z2870⟩⟩,⟨⟨Z353,Z4900,Z353,Z353⟩,⟨(R u96 Z1450 96),Z5273,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2226 105),Z6150,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7223 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z564 u67 67),Z4982,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1645 96),Z5406,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R Z6512 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,(R (R Z7459 u77 77) u123 123),Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5070,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1865,Z5685,Z1865,Z1865⟩,⟨(R Z2677 u114 114),(R Z6784 u77 77),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3688,(R Z7838 u123 123),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4770,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5199,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z5970 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),Z7059,(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z405,Z4923,Z405,Z405⟩,⟨(R u32 Z1523 32),Z5299,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2273 112),Z6216,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3327,(R Z7281 u123 123),Z3327,Z3327⟩⟩,⟨⟨Z622,Z5003,Z622,Z622⟩,⟨(R Z1734 u33 33),Z5487,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2461 48),Z6584,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3521,(R (R Z7595 u83 83) u123 123),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5097,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1918 u97 97),Z5723,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6837 u89 89) u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3793⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4802,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z5227,(R u122 (R u82 Z1353 82) 122),(R u122 (R u82 Z1353 82) 122)⟩,⟨(R (R u105 (R Z2133 u97 97) 105) u121 121),Z6034,(R (R u105 (R Z2133 u97 97) 105) u121 121),(R (R u105 (R Z2133 u97 97) 105) u121 121)⟩,⟨(R Z3103 u123 123),(R Z7120 u89 89),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z489,Z4939,Z489,Z489⟩,⟨(R u32 Z1573 32),Z5333,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u125 Z2335 125),(R Z6310 u77 77),(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3385,(R Z7347 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z694,Z5029,Z694,Z694⟩,⟨Z1797,Z5547,Z1797,Z1797⟩,⟨(R u112 Z2481 112),Z6676,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3591,(R Z7692 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5133,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1956,Z5775,Z1956,Z1956⟩,⟨(R (R Z2809 u51 51) u53 53),Z6893,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3829⟩⟩,⟨⟨⟨Z300,Z4848,Z300,Z300⟩,⟨(R (R Z1411 u83 83) u123 123),Z5256,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u105 Z2169 105),Z6082,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R (R Z3181 u58 58) u61 61),Z7179,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z522,Z4960,Z522,Z522⟩,⟨(R u96 Z1605 96),Z5376,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R (R Z6408 u83 83) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R (R Z7414 u77 77) u83 83),Z3434,Z3434⟩⟩,⟨⟨Z741,Z5054,Z741,Z741⟩,⟨Z1834,Z5584,Z1834,Z1834⟩,⟨Z2648,(R Z6749 u77 77),Z2648,Z2648⟩,⟨Z3644,(R (R Z7725 u89 89) u123 123),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1160 21),Z5158,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨Z2833,(R (R Z6933 u77 77) u83 83),Z2833,Z2833⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨Z158,Z4752,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5184,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2024,Z5869,Z2024,Z2024⟩,⟨Z2890,Z7022,Z2890,Z2890⟩⟩,⟨⟨Z360,Z4905,Z360,Z360⟩,⟨(R u96 Z1457 96),Z5277,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,(R Z6162 u123 123),Z2242,Z2242⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7240 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z590,Z4991,Z590,Z590⟩,⟨(R u96 Z1649 96),Z5416,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R (R Z6526 u89 89) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,(R (R Z7481 u77 77) u123 123),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5076,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,Z5691,Z1871,Z1871⟩,⟨(R u125 (R u113 Z2712 113) 125),(R (R Z6791 u77 77) u123 123),(R u125 (R u113 Z2712 113) 125),(R u125 (R u113 Z2712 113) 125)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4775,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u57 Z1267 57),Z5203,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2067 112),Z5992,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3005,(R Z7073 u77 77),Z3005,Z3005⟩⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R u32 Z1533 32),Z5304,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2280 112),(R Z6244 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3335,(R (R Z7296 u77 77) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5012,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1749,Z5503,Z1749,Z1749⟩,⟨(R u48 Z2467 48),Z6606,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3528,(R (R Z7603 u83 83) u123 123),Z3528,Z3528⟩⟩,⟨⟨Z997,Z5107,Z997,Z997⟩,⟨(R Z1923 u97 97),Z5745,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2776,(R Z6846 u123 123),Z2776,Z2776⟩,Z3810⟩⟩,⟨⟨⟨Z277,Z4816,Z277,Z277⟩,⟨Z1372,Z5231,Z1372,Z1372⟩,⟨Z2151,(R Z6042 u77 77),Z2151,Z2151⟩,⟨(R u125 Z3140 125),(R (R Z7126 u89 89) u123 123),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩,⟨⟨Z497,Z4943,Z497,Z497⟩,⟨(R u32 Z1577 32),Z5339,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),(R Z6318 u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3394,Z7353,Z3394,Z3394⟩⟩,⟨⟨(R Z718 u77 77),Z5033,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5557,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),Z6714,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,(R Z7699 u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u21 Z1104 21),Z5138,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1960,Z5785,Z1960,Z1960⟩,⟨Z2817,(R Z6902 u77 77),Z2817,Z2817⟩,Z3854⟩⟩,⟨⟨⟨Z320,Z4862,Z320,Z320⟩,⟨(R u32 Z1418 32),Z5260,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u122 Z2176 122),(R Z6096 u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u125 (R u122 Z3190 122) 125),Z7184,(R u125 (R u122 Z3190 122) 125),(R u125 (R u122 Z3190 122) 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4969,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1624,Z5381,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R Z6414 u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3441,(R (R (R Z7421 u77 77) u83 83) u123 123),Z3441,Z3441⟩⟩,⟨⟨Z745,Z5058,Z745,Z745⟩,⟨Z1847,Z5603,Z1847,Z1847⟩,⟨Z2659,Z6756,Z2659,Z2659⟩,⟨Z3658,(R Z7746 u123 123),Z3658,Z3658⟩⟩,⟨⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z1993,Z5832,Z1993,Z1993⟩,⟨Z2837,(R Z6961 u83 83),Z2837,Z2837⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27202 ok27202)
