import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 9076464691784659927048) (lf 57349)) (node (lf 3959791627) (lf 981880387217866798) (lf 1062931982679687190) (lf 3959791627)) (node (lf 120410416455883) (lf 8855148809891132719132) (lf 120410416455883) (lf 120410416455883)) (node (lf 974953) (lf 9298113888429124780108) (lf 974953) (lf 974953))) (node (node (lf 81000834017453136196747268) (lf 3424633) (lf 8707529812508821061644) (lf 81000834017453136196747268)) (node (lf 7852154917) (lf 1135019267223158860) (lf 13288407110) (lf 7852154917)) (node (lf 5436465225) (lf 6862972508620426952734) (lf 5436465225) (lf 5436465225)) (node (lf 8389566549) (lf 945832893064945676) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 115458251046926) (lf 14161207443)) (node (lf 499771) (lf 6862900443329807499280) (lf 91266444836902) (lf 499771)) (node (lf 9003002017000365523092) (lf 981877083784003624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 13288128545) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224588) (lf 954852741804097566) (lf 882786895388885012) (lf 990895282853224588)) (node (lf 1614019) (lf 7822194189957278826520) (lf 945866979402203210) (lf 1614019)) (node (lf 8389369885) (lf 9371783759039157452854) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 107762944901188) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 9127657480) (lf 4630683653)) (node (lf 130304812884109) (lf 981891933365026870) (lf 945838392099880982) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 774704903586414620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 1144030862041071700) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3506557) (lf 747674506507878412) (lf 1171471)) (node (lf 65424633258023) (lf 1135023667417153620) (lf 15838576744) (lf 65424633258023)) (node (lf 16174948553) (lf 837756397881344030) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511255) (lf 1157562552718147598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237015) (lf 981891931351760920) (lf 78072305303566) (lf 1237015)) (node (lf 1135011022429847708) (lf 7527091316375616405520) (lf 909834881834975282) (lf 1135011022429847708)) (node (lf 1777753) (lf 8043618180232095678508) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 17248977012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843072142) (lf 878304193193394216) (lf 9224254823753788719124) (lf 8191210140627843072142)) (node (lf 954875284611965122) (lf 7822239225953552613400) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054863) (lf 9298113876334496874550) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 1098987171535028294) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 747672308289945608) (lf 40134926016521)) (node (lf 12819226791) (lf 981891933633462330) (lf 16375513124) (lf 12819226791)) (node (lf 130305886822541) (lf 7822320292945868685340) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399170220) (lf 9372081032898448162936) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113810124955787) (lf 878294295977984016) (lf 76972793675788) (lf 113810124955787)) (node (lf 1107986675685179542) (lf 1144034165206794330) (lf 107756703334436) (lf 1107986675685179542)) (node (lf 1744981) (lf 9372026940224896368670) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 141297177133076) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100066162565266) (lf 878304192388087836) (lf 7748308132271480815636) (lf 100066162565266)) (node (lf 12819292335) (lf 6420169582758764707864) (lf 1126010965704917042) (lf 12819292335)) (node (lf 16711884953) (lf 9298113870836938735660) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 115454224138273) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3154452519) (lf 1144021519011135528) (lf 9003074038853966594068) (lf 3154452519)) (node (lf 44535120453701) (lf 9371846792941266337816) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 8043699252721969889338) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 1098993765584617505) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 7748524298456525225992) (lf 5033271307)) (node (lf 11879702697) (lf 1080973872671359048) (lf 14093533234) (lf 11879702697)) (node (lf 14027448519) (lf 9372026939125384740892) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 1157540562082611208) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 9003074034455920082956) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 7822104113566684741648) (lf 108858631045156) (lf 16711622839)) (node (lf 134705007206611) (lf 837761895439482920) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727731871803) (lf 88520753217558) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6789122479188201341064) (lf 1144003926019784732) (lf 747678904554389524) (lf 6789122479188201341064)) (node (lf 1564861) (lf 7600770210677578252312) (lf 9002920942854914785348) (lf 1564861)) (node (lf 9224371956933029675210) (lf 7822320302841473335342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 141300532297778) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 981879287706239020) (lf 747680004066017302) (lf 57727112224777)) (node (lf 119310502125705) (lf 1134990677303279640) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105561) (lf 9372026955618059157562) (lf 2105561) (lf 2105561)) (node (lf 3391797) (lf 6124949611188743929864) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3342663) (lf 675614714251886600) (lf 1335435)) (node (lf 163831125213194) (lf 1135002774548742190) (lf 7748515298953851863062) (lf 163831125213194)) (node (lf 8043708269824413548682) (lf 6346436651858344083484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974887) (lf 9298140910026889052236) (lf 974887) (lf 974887))) (node (node (lf 95118293049483) (lf 3539321) (lf 675616913275142156) (lf 95118293049483)) (node (lf 7852236837) (lf 954876383787122766) (lf 137452242026566) (lf 7852236837)) (node (lf 7583965261) (lf 9150368773764572102686) (lf 7583965261) (lf 7583965261)) (node (lf 139104664576213) (lf 1157507577135939598) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46731190542357) (lf 837759151089598488) (lf 135249460641806) (lf 46731190542357)) (node (lf 499757) (lf 7822131135164449013776) (lf 7748515307749944885286) (lf 499757)) (node (lf 65426915254295) (lf 9372026945722454507560) (lf 65426915254295) (lf 65426915254295)) (node (lf 114852675792889672658419772) (lf 13557309514) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882882575) (lf 981891931754414110) (lf 81370840186900) (lf 52228882882575)) (node (lf 1613893) (lf 9297933715856727310360) (lf 9076897078030818508882) (lf 1613893)) (node (lf 14832853149) (lf 8043681236124437119030) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 1107993271278157892) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 137448081276936) (lf 2617319431)) (node (lf 1062952877965025420) (lf 1135014320695902262) (lf 1098960780235964438) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 9297942725255005323292) (lf 130306155323595) (lf 130306155323595)) (node (lf 1639378441399271468) (lf 9372081013107238862932) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 43432789811215) (lf 3408255) (lf 909804095509135372) (lf 43432789811215)) (node (lf 93696104730989123407855638) (lf 119859854393430) (lf 134156257230956) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 900806792664645662) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 747678910661312532) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447000599) (lf 1135014318682636312) (lf 8707754993589701623822) (lf 47832447000599)) (node (lf 4228341791) (lf 8855274904083629555728) (lf 1098986069003108402) (lf 4228341791)) (node (lf 5973401625) (lf 7822320301741961707564) (lf 5973401625) (lf 5973401625)) (node (lf 2089087) (lf 16778535034) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 918841537642201128) (lf 9002902902068126203924) (lf 270361)) (node (lf 1630279) (lf 9371765728147973521432) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 1144014369366655030) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 945866977925742625) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 3539287) (lf 747672311913824264) (lf 92919001391241)) (node (lf 1450033) (lf 1135014320964337722) (lf 107763280150566) (lf 1450033)) (node (lf 8707854109071898132620) (lf 7822338307344378200092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 141303619682337) (lf 16174932143) (lf 16174932143))) (node (node (lf 927828394321764490) (lf 819744752043212816) (lf 7453367388276404027404) (lf 927828394321764490)) (node (lf 466999) (lf 1144046259834699888) (lf 6979731492) (lf 466999)) (node (lf 64327135158341) (lf 7527046293573482151976) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554777) (lf 1107966880112713748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 48932092846101) (lf 918841536836894748) (lf 9932406804) (lf 48932092846101)) (node (lf 17114325167) (lf 7526974227183351070744) (lf 1108000964973576242) (lf 17114325167)) (node (lf 52232909905995) (lf 1135001672419557420) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 135247849357345) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 878301994438541356) (lf 10066624534) (lf 100617059377319)) (node (lf 57729796874311) (lf 8043699234030272217112) (lf 57729796874311) (lf 57729796874311)) (node (lf 663585) (lf 954865381355978810) (lf 663585) (lf 663585)) (node (lf 3195179) (lf 135247849914401) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 1107960283043528712) (lf 9597722763)) (node (lf 11879686289) (lf 1135017070347386952) (lf 16509747250) (lf 11879686289)) (node (lf 13893198023) (lf 6715371534432717832222) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 639588115115261964) (lf 16174948529) (lf 16174948529))) (node (node (lf 97316511015049) (lf 1134996725959720976) (lf 666610817155891214) (lf 97316511015049)) (node (lf 1531963) (lf 6346382602065745772560) (lf 945866977925742628) (lf 1531963)) (node (lf 134704470319253) (lf 7822320299542938452008) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204713140467) (lf 1107967979624341526) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1286173) (lf 774708756708950046) (lf 945837291111481364) (lf 1286173)) (node (lf 2105535) (lf 8855148807692109463576) (lf 1062957271447568452) (lf 2105535)) (node (lf 1126020867820241098) (lf 954858784286212142) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3416479) (lf 17247830066) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678582280) (lf 1135001675037114412) (lf 82470351699990) (lf 89464347826477860678582280)) (node (lf 7969930299079227113608) (lf 9372026936926361485336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 9298077857433082495048) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424567) (lf 9076428662987640897544) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 106663500726410) (lf 3490121) (lf 9076473698983914684424) (lf 106663500726410)) (node (lf 4094009381) (lf 900819991971561526) (lf 891795196571336726) (lf 4094009381)) (node (lf 1679437) (lf 756690505076899868) (lf 1679437) (lf 1679437)) (node (lf 7584161833) (lf 9372081008709192351820) (lf 7584161833) (lf 7584161833))) (node (node (lf 112710479126669) (lf 3277179) (lf 9395650572) (lf 112710479126669)) (node (lf 11363716799950966112276) (lf 1135020366734786638) (lf 134153975529546) (lf 11363716799950966112276)) (node (lf 7583965201) (lf 7527091324072197799966) (lf 7583965201) (lf 7583965201)) (node (lf 139104664461525) (lf 88520215789582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235091) (lf 918823944382414872) (lf 909805195020763150) (lf 117108257235091)) (node (lf 8389107757) (lf 9297870661063897497616) (lf 7748524314949199642662) (lf 8389107757)) (node (lf 47834326425623) (lf 7527091331768779194412) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067245805) (lf 17248698450) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960982613844549646) (lf 1134996726899245086) (lf 1125981278890770452) (lf 10551960982613844549646)) (node (lf 1459212463857270853) (lf 7822203197156533583896) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353229) (lf 7822338321638029361206) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 909835987185123398) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3227987) (lf 891787497707962376) (lf 4764852231)) (node (lf 3288719399) (lf 900827140340645946) (lf 11140382756) (lf 3288719399)) (node (lf 112713566560397) (lf 7822239228152575868956) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1144052852273938518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81605370723245044522893318) (lf 3539327) (lf 1107962482066227212) (lf 81605370723245044522893318)) (node (lf 135802102669463) (lf 138551552344150) (lf 137455329034356) (lf 135802102669463)) (node (lf 185823505596499) (lf 954849988193189918) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905775538359) (lf 891801246838079508) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777044239291965446) (lf 878288799225069596) (lf 9002920913168100835342) (lf 10256777044239291965446)) (node (lf 8523341879) (lf 9371864802941729341456) (lf 108858631045170) (lf 8523341879)) (node (lf 8120901705) (lf 9371846803936382615596) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577273406) (lf 91270269943844) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319065) (lf 92369916182568) (lf 945837292588253204) (lf 1319065)) (node (lf 4899528711) (lf 8043618169236979400728) (lf 4899528711) (lf 4899528711)) (node (lf 17114587343) (lf 9372062982216054931510) (lf 17114587343) (lf 17114587343)) (node (lf 3522847) (lf 1062960569982205985) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92369178460297) (lf 3318163) (lf 882780298319118344) (lf 92369178460297)) (node (lf 7583703087) (lf 927851485340483656) (lf 11140923430) (lf 7583703087)) (node (lf 43435743043599) (lf 9371864809538799108124) (lf 43435743043599) (lf 43435743043599)) (node (lf 16107815086) (lf 74769206878216) (lf 16107815086) (lf 16107815086))) (node (node (lf 1187857) (lf 900827137522073616) (lf 8707754992490189996044) (lf 1187857)) (node (lf 466985) (lf 1144052856904466556) (lf 891820483057057828) (lf 466985)) (node (lf 102762974726248130400632900) (lf 7527055300772736909352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315284696) (lf 141297310793750) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252200188107194376) (lf 89620667351068) (lf 108861583835156) (lf 84628054252200188107194376)) (node (lf 516129) (lf 8043483061248158040088) (lf 1099008059235991602) (lf 516129)) (node (lf 12765696389844770185290) (lf 9298239971626505338924) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2105593) (lf 1157533967026012198) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 900827139401121836) (lf 108861718052886) (lf 1384489)) (node (lf 57729259970569) (lf 927825091894034456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827025) (lf 981886979388653626) (lf 1827025) (lf 1827025)) (node (lf 3326251) (lf 1157560360003092588) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1155085) (lf 3457393) (lf 8707502790911056789516) (lf 1155085)) (node (lf 16174686353) (lf 954875282128011340) (lf 115461874925636) (lf 16174686353)) (node (lf 13893197967) (lf 756691604588527646) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 1157507577001721868) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 734172511369134104) (lf 6124994650483552600078) (lf 114908697043081)) (node (lf 8254873651) (lf 7600761199080276983824) (lf 1108000964973576228) (lf 8254873651)) (node (lf 134705007206597) (lf 7600977385056530694184) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067229371) (lf 2105380) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736230924) (lf 819744752982736926) (lf 1107966880112738324) (lf 85837127663781805736230924)) (node (lf 2105533) (lf 6715371531134182948888) (lf 8707773038774536716358) (lf 2105533)) (node (lf 6241869901) (lf 1135002771931185198) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 137447141163041) (lf 3547567) (lf 3547567))) (node (node (lf 828759099802173576) (lf 837765199141748782) (lf 7453232285785140805654) (lf 828759099802173576)) (node (lf 972891882211803272) (lf 6420178592157042720796) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1990851) (lf 9371900862525073948744) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 81372987424776) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 107761266884616) (lf 4630585349)) (node (lf 26941055082509) (lf 927848737836482614) (lf 7748542320551616135190) (lf 26941055082509)) (node (lf 42336231399437) (lf 6862963500321660567580) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 9372026966613175435342) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095555379338) (lf 3391869) (lf 129751768203276) (lf 918820095555379338)) (node (lf 34638307680295) (lf 981901280086278228) (lf 129756465823826) (lf 34638307680295)) (node (lf 14027448465) (lf 9371765731446508404766) (lf 14027448465) (lf 14027448465)) (node (lf 1117027414004498644) (lf 1157533965415399438) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954848893111279762) (lf 954852741401444376) (lf 747675606824828942) (lf 954848893111279762)) (node (lf 16980091067) (lf 774698306516647952) (lf 9076743931454231822374) (lf 16980091067)) (node (lf 103367511432038939215151174) (lf 8855256905078282829868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139105067180221) (lf 15839010924) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 855771900802154638) (lf 783718705078321192) (lf 882786897804951572) (lf 855771900802154638)) (node (lf 117111747322053) (lf 6863008534118911098904) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 9371864823832450269238) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 108862456528966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1062924286098178056) (lf 1122313)) (node (lf 11142112670088899641358) (lf 954865386523361338) (lf 13556596772) (lf 11142112670088899641358)) (node (lf 130306155323589) (lf 7527109337371195686940) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 9372063002007264231514) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 878287698908119056) (lf 882782497342373900) (lf 96217938927759)) (node (lf 135801968320663) (lf 1117012565295038554) (lf 945847186716147748) (lf 135801968320663)) (node (lf 981901281160872082) (lf 8855419026968287068190) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136356019716278) (lf 945844442366623764) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 819742003801809042) (lf 878296495806578716) (lf 6124994653782087483412) (lf 819742003801809042)) (node (lf 12819325111) (lf 9372080975723843518480) (lf 111057654333490) (lf 12819325111)) (node (lf 16711885013) (lf 9298077842039919706156) (lf 16711885013) (lf 16711885013)) (node (lf 17114816735) (lf 107756703219745) (lf 17114816735) (lf 17114816735))) (node (node (lf 3020201989) (lf 1080956280485314600) (lf 1062930883168501780) (lf 3020201989)) (node (lf 113263121064130) (lf 7822320290746845429784) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 8043681238323460374586) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 115455700910113) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 1107960283043086344) (lf 900812294652559497)) (node (lf 3288670225) (lf 109962102227016) (lf 137450094542886) (lf 3288670225)) (node (lf 12322848423588720590862) (lf 9371900838335818137628) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129722695761) (lf 1157532865501102088) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361882121) (lf 954852740864573456) (lf 945832894541742092) (lf 44531361882121)) (node (lf 8120639529) (lf 6346364587667236257808) (lf 1062957271447273508) (lf 8120639529)) (node (lf 119311307530437) (lf 7822239234749645635624) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410180837560) (lf 882787998994300950) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 119307280507017) (lf 1080953531236483100) (lf 129752305074196) (lf 119307280507017)) (node (lf 466993) (lf 6346391613663047041048) (lf 1126034055449444402) (lf 466993)) (node (lf 122610245066955) (lf 9372080991117006307372) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 91266444738593) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 954857689941966892) (lf 129752439291926) (lf 57727112241189)) (node (lf 114912455614661) (lf 8043735262827291246616) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 9150566947541339553850) (lf 1810641) (lf 1810641)) (node (lf 3522863) (lf 1157562559697469558) (lf 3522863) (lf 3522863)))) (node (node (node (lf 42334217707533) (lf 3309941) (lf 7231790286609372577804) (lf 42334217707533)) (node (lf 4094058533) (lf 981896879892283468) (lf 135253084520516) (lf 4094058533)) (node (lf 14966972559) (lf 7527046288075924013086) (lf 14966972559) (lf 14966972559)) (node (lf 2007157) (lf 76968230133772) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850312) (lf 756694357796782104) (lf 9529868302) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9371648630159615164432) (lf 1108019656671526948) (lf 137451705696443)) (node (lf 9003002018649834406084) (lf 9371864816135868874792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144052860663513274) (lf 2105394) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 121508719730829) (lf 900827138461597726) (lf 7748380189865518874644) (lf 121508719730829)) (node (lf 1450145) (lf 9371702677753190219800) (lf 9002956972751445442630) (lf 1450145)) (node (lf 8389369941) (lf 7527109351664846848054) (lf 8389369941) (lf 8389369941)) (node (lf 3244301) (lf 891820487016497220) (lf 3244301) (lf 3244301))) (node (node (lf 828759099802173576) (lf 918841538044854318) (lf 891795194289471510) (lf 828759099802173576)) (node (lf 1486237360290627659) (lf 7600770212876601507868) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443613413) (lf 9372026963314640552008) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 7231790284410349322248) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 82472499068936) (lf 90117)) (node (lf 1342104577880981514) (lf 981891932828155950) (lf 1098960780235522070) (lf 1342104577880981514)) (node (lf 113813212455051) (lf 9150296715071022415900) (lf 113813212455051) (lf 113813212455051)) (node (lf 860231) (lf 9371900864724097204300) (lf 860231) (lf 860231))) (node (node (lf 86321394720907) (lf 3449251) (lf 9002677717688710758412) (lf 86321394720907)) (node (lf 7852154901) (lf 1135019269370642508) (lf 129755660517446) (lf 7852154901)) (node (lf 7583965263) (lf 7379481342685233922078) (lf 7583965263) (lf 7583965263)) (node (lf 1675407239156768852) (lf 1157540562351046668) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 115458788458643) (lf 878297595049787416) (lf 9530310670) (lf 115458788458643)) (node (lf 4094124077) (lf 7379409277394614468624) (lf 1062940778772709414) (lf 4094124077)) (node (lf 9003002018649834291348) (lf 1144006672785260584) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727732084845) (lf 13288874054) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615890572) (lf 954870333990141982) (lf 891794094777843732) (lf 8117414157133615890572)) (node (lf 1630403) (lf 774702704563159064) (lf 9003074068540780544074) (lf 1630403)) (node (lf 14832853205) (lf 7527172402059630149686) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 141300398358596) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 129751499767816) (lf 4630814725)) (node (lf 103365905588364) (lf 1080963977066709046) (lf 9002956946363166375958) (lf 103365905588364)) (node (lf 100344827939109294114947084) (lf 8043555121041219354652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 9298140914424935563348) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204107) (lf 3539325) (lf 76969169682444) (lf 17043571204107)) (node (lf 65424633258007) (lf 1144030864524427348) (lf 16375513192) (lf 65424633258007)) (node (lf 14027399313) (lf 8043618172535514284062) (lf 14027399313) (lf 14027399313)) (node (lf 69827109511223) (lf 10805739540) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17044108140551) (lf 1080953530968047640) (lf 1062927584633176078) (lf 17044108140551)) (node (lf 1564735) (lf 9371765723749927010320) (lf 945863679390810162) (lf 1564735)) (node (lf 5973401685) (lf 8855274919476792344620) (lf 5973401685) (lf 5973401685)) (node (lf 9445872513900345000124) (lf 16510099574) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 900812295390167080) (lf 7453376399873705295892) (lf 1318945)) (node (lf 1026932878649893058) (lf 819738700836945944) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523604055) (lf 9371900852629469298742) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1157559257941311558) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 7231871349203642138632) (lf 40134926082057)) (node (lf 11745419407) (lf 1080966176089964602) (lf 16509747236) (lf 11745419407)) (node (lf 130306960629901) (lf 900805693153017884) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413527748780) (lf 1319041) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113811198697611) (lf 774708755769425936) (lf 1062926485121548300) (lf 113811198697611)) (node (lf 9076653869361651826838) (lf 1117024659922944112) (lf 108856349179940) (lf 9076653869361651826838)) (node (lf 48933972369477) (lf 9298275992726942973982) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 1157554856539291668) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 900809546141335580) (lf 675621314945531924) (lf 1253401)) (node (lf 12819292319) (lf 6715317487938654404632) (lf 115455700910130) (lf 12819292319)) (node (lf 1117012018828214424) (lf 9371900847131911159852) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2105473) (lf 17247830052) (lf 2105473) (lf 2105473))) (node (node (lf 30239724199943) (lf 783720904101576748) (lf 9076897043945958047764) (lf 30239724199943)) (node (lf 48933166964805) (lf 7600977376260437671960) (lf 48933166964805) (lf 48933166964805)) (node (lf 761889) (lf 9298077849736501100602) (lf 761889) (lf 761889)) (node (lf 3506473) (lf 1108000967859552338) (lf 3506473) (lf 3506473)))) (node (node (node (lf 122891) (lf 3244397) (lf 891787499989942280) (lf 122891)) (node (lf 11879702673) (lf 1080973874818842696) (lf 852018) (lf 11879702673)) (node (lf 114912858267791) (lf 9372062967922403770396) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279994892218925104) (lf 74773770280968) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 981891930814890000) (lf 9076861010750892507148) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 8043465042451602014224) (lf 1062958370958917668) (lf 12416524441)) (node (lf 121510330785941) (lf 8043618178033072422952) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827243499579) (lf 141297311350806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7969822190145161576596) (lf 1144021518205829148) (lf 882786895388770324) (lf 7969822190145161576596)) (node (lf 1564857) (lf 7822131139562495524888) (lf 945863680867319876) (lf 1564857)) (node (lf 999920078253867210) (lf 7822338317239982850094) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 141300800766002) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 981891932693938220) (lf 82466727821334) (lf 57727649128457)) (node (lf 114912455598217) (lf 1143997876692238360) (lf 114912455598217) (lf 114912455598217)) (node (lf 1777825) (lf 9298276008120105762874) (lf 1777825) (lf 1777825)) (node (lf 3424565) (lf 7453115184498247565320) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597579) (lf 3408201) (lf 7305586267904576503816) (lf 1597579)) (node (lf 163831125229578) (lf 1135014320159031342) (lf 882787997316579350) (lf 163831125229578)) (node (lf 927853687049044106) (lf 7379454319987958022172) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 581671) (lf 9371927886321861476428) (lf 581671) (lf 581671))) (node (node (lf 112710479093899) (lf 3187075) (lf 7305586270103599759372) (lf 112710479093899)) (node (lf 7852040213) (lf 113260637110350) (lf 115462277578826) (lf 7852040213)) (node (lf 5436448785) (lf 9297942726354516951070) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028069) (lf 10805690382) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5704458261) (lf 878304192119652376) (lf 137448483930126) (lf 5704458261)) (node (lf 499741) (lf 711647911733346320) (lf 882796793409601574) (lf 499741)) (node (lf 52232641470535) (lf 9372080988917983051816) (lf 52232641470535) (lf 52232641470535)) (node (lf 114852675792889672658288700) (lf 17248632906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431767) (lf 1080953531370700830) (lf 1062930883168059412) (lf 52231030431767)) (node (lf 46734412161093) (lf 9371720692151699734552) (lf 9224471044914414518380) (lf 46734412161093)) (node (lf 14832804045) (lf 9298059833138968330294) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 1126007667169984545) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 747672307484622856) (lf 4764803079)) (node (lf 129754989961356) (lf 1144014371850010678) (lf 1107967979624923158) (lf 129754989961356)) (node (lf 114912724082829) (lf 6863008536317934354460) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 1135026961187029078) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863553039) (lf 3441023) (lf 945832893064970252) (lf 43433863553039)) (node (lf 93696104730989123407757334) (lf 131952334995542) (lf 135255768875116) (lf 93696104730989123407757334)) (node (lf 50033618231379) (lf 8043681222930297585694) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 141297176690708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447049751) (lf 1144003925751349272) (lf 9002902898769591320590) (lf 47832447049751)) (node (lf 8523341883) (lf 9297996761853464100880) (lf 1107993268392067122) (lf 8523341883)) (node (lf 5973385289) (lf 900814489246040108) (lf 5973385289) (lf 5973385289)) (node (lf 14093889002893577470046) (lf 16778272890) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 270353) (lf 927833893154439208) (lf 9076689878363098628116) (lf 270353)) (node (lf 47834058006599) (lf 7527109335172172431384) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070927) (lf 9298140897932261146678) (lf 14967070927) (lf 14967070927)) (node (lf 3440927) (lf 945866983227408458) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 9002758780282980319240) (lf 110511187435657)) (node (lf 3288719405) (lf 1144016570873266234) (lf 108862791794726) (lf 3288719405)) (node (lf 8707854109071898083468) (lf 918820091662532636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114456239) (lf 1157502079175065608) (lf 17114456239) (lf 17114456239))) (node (node (lf 927837190414786698) (lf 837759150552727568) (lf 882782499758440460) (lf 927837190414786698)) (node (lf 3825655849) (lf 1135043456478969976) (lf 129749620244516) (lf 3825655849)) (node (lf 46734814781461) (lf 7822194198753371848744) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 1107966880851607572) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84626873552489231146975240) (lf 927831143905607708) (lf 91269397528596) (lf 84626873552489231146975240)) (node (lf 17114325151) (lf 7600761203478323494936) (lf 129749620686898) (lf 17114325151)) (node (lf 67626072694859) (lf 1144008871808516140) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056881) (lf 141303753916452) (lf 1056881) (lf 1056881))) (node (node (lf 95668787273890) (lf 837764099630121004) (lf 91269531746326) (lf 95668787273890)) (node (lf 57729259986953) (lf 9298077831044803428376) (lf 57729259986953) (lf 57729259986953)) (node (lf 106390194915959185433296928) (lf 8043735281518988918842) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 141303753916520) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13624254603) (lf 3375473) (lf 1125974681821446152) (lf 13624254603)) (node (lf 16174686381) (lf 1144024267454660680) (lf 16778215474) (lf 16174686381)) (node (lf 113813078204559) (lf 6862945487022662680606) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011597390000) (lf 666609719321985036) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 114908697059465) (lf 1135014318145765392) (lf 9002677718788222386190) (lf 114908697059465)) (node (lf 4228341811) (lf 6420169578360718196752) (lf 1062960569982205988) (lf 4228341811)) (node (lf 134704738771141) (lf 900812290222784552) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204713140443) (lf 1157560354231730198) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10478020867438799912972) (lf 878296495940796446) (lf 81370840072212) (lf 10478020867438799912972)) (node (lf 1548473) (lf 9150296712871999160344) (lf 1098986069003403332) (lf 1548473)) (node (lf 1126021967331868874) (lf 8043735274921919152174) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3449251) (lf 141303082745906) (lf 3449251) (lf 3449251))) (node (node (lf 89464347826477860678565896) (lf 1144008874291871788) (lf 1098960780235407382) (lf 89464347826477860678565896)) (node (lf 936859236700815496) (lf 9372080980121890029592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1990885) (lf 9371864833728054919240) (lf 1990885) (lf 1990885)) (node (lf 3522871) (lf 78074452492296) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 872488965) (lf 3539273) (lf 9127100424) (lf 872488965)) (node (lf 3020201997) (lf 900827140072210486) (lf 9002902903167637831702) (lf 3020201997)) (node (lf 44535388921925) (lf 8043537106642709839900) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047028777) (lf 954876376472256590) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552868493) (lf 3309947) (lf 108861046964236) (lf 112711552868493)) (node (lf 11363716799950965997588) (lf 1144027565989544014) (lf 135253487173706) (lf 11363716799950965997588)) (node (lf 14027448525) (lf 7822239229252087496734) (lf 14027448525) (lf 14027448525)) (node (lf 9298276040563618513108) (lf 78073982910478) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 117108525670547) (lf 918841536568459288) (lf 78072305188878) (lf 117108525670547)) (node (lf 8389107741) (lf 756683908007133200) (lf 891803992664358950) (lf 8389107741)) (node (lf 65426781003799) (lf 7822239236948668891180) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105067245789) (lf 1319016) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614550765582) (lf 1144003926154002462) (lf 7305793440084505690132) (lf 86441664369572614550765582)) (node (lf 1459208065542299652) (lf 783709903817916440) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832738461) (lf 918834385313693750) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 945864778902454305) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 909801896485879816) (lf 2617434119)) (node (lf 3288719375) (lf 918836589504331834) (lf 409636) (lf 3288719375)) (node (lf 130306960629963) (lf 9297978754052024352796) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 9298239996915272777818) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 87420906365067) (lf 734170311808974864) (lf 747674507313201164) (lf 87420906365067)) (node (lf 105015642742935) (lf 139648916504662) (lf 137455463252086) (lf 105015642742935)) (node (lf 120410819158163) (lf 9298113863140357341214) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204444672183) (lf 891794098737430548) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615582834835) (lf 756694358065217564) (lf 1107963581578412046) (lf 100615582834835)) (node (lf 4228243487) (lf 954842291611795472) (lf 1062958370958917682) (lf 4228243487)) (node (lf 5973286937) (lf 7822338316140471222316) (lf 5973286937) (lf 5973286937)) (node (lf 14093889002893308837950) (lf 91268122460196) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319057) (lf 107213658701864) (lf 8707809040083765051412) (lf 1319057)) (node (lf 5302181895) (lf 9297996766251510611992) (lf 5302181895) (lf 5302181895)) (node (lf 14966972575) (lf 9372080996614564446262) (lf 14966972575) (lf 14966972575)) (node (lf 3178789) (lf 1098989367538040865) (lf 3178789) (lf 3178789)))) (node (node (node (lf 109961364504713) (lf 3375457) (lf 891787497708077064) (lf 109961364504713)) (node (lf 3288703017) (lf 927851487487967304) (lf 129753513033766) (lf 3288703017)) (node (lf 52232104534031) (lf 954848888681562140) (lf 52232104534031) (lf 52232104534031)) (node (lf 139654084542638) (lf 88519813136392) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 9346855575561) (lf 918823943845543952) (lf 9076689873965052117004) (lf 9346855575561)) (node (lf 466969) (lf 5756068777307456864272) (lf 909834881834975268) (lf 466969)) (node (lf 102762089264516544363790356) (lf 6863008542915004121128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153058410315284664) (lf 747680004065992726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 107212853395484) (lf 111060607123476) (lf 84122774184073)) (node (lf 1056831) (lf 9297861658262689251352) (lf 1108015258624950322) (lf 1056831)) (node (lf 121510733439179) (lf 9372026947921477763116) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 909818394999078950) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663461) (lf 918828892922937388) (lf 111060741341206) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 9298086838244058185752) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105567) (lf 1135009369000951866) (lf 2105567) (lf 2105567)) (node (lf 3391789) (lf 1157562559026380908) (lf 3391789) (lf 3391789)))) (node (node (node (lf 15944059559941) (lf 3482023) (lf 81373255860236) (lf 15944059559941)) (node (lf 3959873587) (lf 954875284275494988) (lf 13154189380) (lf 3959873587)) (node (lf 14966972615) (lf 6420241643651337650206) (lf 14966972615) (lf 14966972615)) (node (lf 16846348531) (lf 9395511308) (lf 16846348531) (lf 16846348531))) (node (node (lf 114910844559497) (lf 878287699444989976) (lf 7305586271203111387150) (lf 114910844559497)) (node (lf 12752224443) (lf 7822122127965194256400) (lf 135247849914404) (lf 12752224443)) (node (lf 121510330671253) (lf 7822338313941447966760) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067032763) (lf 11141390374) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 103914386137229) (lf 837759151492251678) (lf 1125981278890655764) (lf 103914386137229)) (node (lf 1515697) (lf 7527028270378879615000) (lf 9002920943954426413126) (lf 1515697)) (node (lf 8389369947) (lf 9298140893534214635566) (lf 8389369947) (lf 8389369947)) (node (lf 3383707) (lf 141304022384690) (lf 3383707) (lf 3383707))) (node (node (lf 101166882300070) (lf 900815593925050414) (lf 7748380190965030502422) (lf 101166882300070)) (node (lf 1663051) (lf 6862900449926877265948) (lf 1663051) (lf 1663051)) (node (lf 1990819) (lf 1135017065582346312) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 666607514057605128) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 108860778528776) (lf 2483134469)) (node (lf 59926403915789) (lf 954863187500105782) (lf 909809595080851478) (lf 59926403915789)) (node (lf 59928551710733) (lf 7379472334386467536924) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500509225) (lf 9372081009808703979598) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891648401546) (lf 3416479) (lf 134149814779916) (lf 918828891648401546)) (node (lf 34638307680279) (lf 1080980469741125716) (lf 134154512400466) (lf 34638307680279)) (node (lf 14027432137) (lf 7379535385880762466334) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513980628) (lf 88520216346638) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558434312338) (lf 954870333587488792) (lf 747675610448707598) (lf 116558434312338)) (node (lf 12684992669) (lf 8043555114444149587984) (lf 1107976775717945382) (lf 12684992669)) (node (lf 103366625961301253300994070) (lf 9371765739143089799212) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664527069) (lf 15838748780) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999887088878010510) (lf 819747502097350696) (lf 8707745989688981749780) (lf 999887088878010510)) (node (lf 125907840344261) (lf 7379517368183718068248) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 7822347328837284118582) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 141300532576326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3424597) (lf 1098953083654012936) (lf 13745036271623)) (node (lf 11879702695) (lf 954870335869190202) (lf 14093533220) (lf 11879702695)) (node (lf 130306155323533) (lf 7822257242551085383708) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366860) (lf 9372081016405773746266) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 113810124972175) (lf 734173610343907344) (lf 891789696731332620) (lf 113810124972175)) (node (lf 855785096552431766) (lf 1135026963804553306) (lf 91266444738596) (lf 855785096552431766)) (node (lf 1089987672217763986) (lf 9298140884738121613342) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 139654621749430) (lf 1157540562887917588) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 86871620378770) (lf 783715955829489692) (lf 675621311321653268) (lf 86871620378770)) (node (lf 12819325103) (lf 5829873772398985314328) (lf 1062960569982206002) (lf 12819325103)) (node (lf 14564368537) (lf 9371864818334892130348) (lf 14564368537) (lf 14564368537)) (node (lf 17114816703) (lf 108862456250404) (lf 17114816703) (lf 17114816703))) (node (node (lf 1315075283132653572) (lf 1116985077504344104) (lf 1098959680724336660) (lf 1315075283132653572)) (node (lf 13423403202) (lf 900803494129762328) (lf 13423403202) (lf 13423403202)) (node (lf 778321) (lf 9371846811632964010042) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 115459526295634) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3490145) (lf 7305793433487435923464) (lf 1138699)) (node (lf 7583703081) (lf 109964249710664) (lf 13153894450) (lf 7583703081)) (node (lf 114912858300615) (lf 1134992876326535196) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132188991568) (lf 891801246032773128) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 82208726765350394861289480) (lf 954870333050617872) (lf 8707809035685718540300) (lf 82208726765350394861289480)) (node (lf 8120639513) (lf 6420151563962208682000) (lf 1098986069003108388) (lf 8120639513)) (node (lf 134704738771155) (lf 819747496929968168) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 1157532866440626198) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007063) (lf 1116982328255512604) (lf 134150351650836) (lf 119309428007063)) (node (lf 466977) (lf 6420178589958019465240) (lf 7453376426261984362564) (lf 466977)) (node (lf 138003676356819) (lf 7822257252446690033710) (lf 138003676356819) (lf 138003676356819)) (node (lf 3227907) (lf 91270270484518) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 954870334929666092) (lf 134150485868566) (lf 57727112241161)) (node (lf 119310502125765) (lf 9298113859841822457880) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105565) (lf 9298140900131284402234) (lf 2105565) (lf 2105565)) (node (lf 3277107) (lf 5460866824533992112136) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 7453151215494289850380) (lf 42334217805837)) (node (lf 4094058517) (lf 981896882039767116) (lf 137452107808836) (lf 4094058517)) (node (lf 8191291231262545068174) (lf 7822194193255813709854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 88520081571852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252833928) (lf 878294296514854936) (lf 107761669537806) (lf 7674638256168252833928)) (node (lf 16778756283) (lf 6198817656675055681552) (lf 882796790993535014) (lf 16778756283)) (node (lf 8117540287063797563540) (lf 954855485751328808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144052860663316666) (lf 13153894433) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 846764701413179532) (lf 918823944785068062) (lf 747678908983590932) (lf 846764701413179532)) (node (lf 2105521) (lf 6715389545532692463640) (lf 9076743949046417866822) (lf 2105521)) (node (lf 6241820701) (lf 7822257256844736544822) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 1157533969039278148) (lf 3293453) (lf 3293453))) (node (node (lf 101166882300040) (lf 927837191689322542) (lf 909809593067388950) (lf 101166882300040)) (node (lf 1486230763086635018) (lf 7822131141761518780444) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15906676933) (lf 9372081006510169096264) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7305577260705321746440) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 141837671120900) (lf 3342661) (lf 675614713312362504) (lf 141837671120900)) (node (lf 163831125229612) (lf 1080959579020197934) (lf 1107967979624480790) (lf 163831125229612)) (node (lf 120410416439435) (lf 9297870667660967264284) (lf 120410416439435) (lf 120410416439435)) (node (lf 860199) (lf 1135019264605601868) (lf 860199) (lf 860199))) (node (node (lf 95117487743115) (lf 3473785) (lf 9076464693983683182604) (lf 95117487743115)) (node (lf 7852204069) (lf 1144026468625399884) (lf 134153707094086) (lf 7852204069)) (node (lf 5436465169) (lf 7527055295275178770462) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1157554856002420748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 819744752580083736) (lf 129751902421006) (lf 1220629)) (node (lf 4094124061) (lf 7526983229984559317008) (lf 1098969576328544294) (lf 4094124061)) (node (lf 48934106587207) (lf 9298140890235679752232) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084829) (lf 17248600134) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1302559) (lf 89620801568798) (lf 909808493555761172) (lf 1302559)) (node (lf 1663171) (lf 8043555118842196099096) (lf 1062964968028962898) (lf 1663171)) (node (lf 14832853197) (lf 7822320307239519846454) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 1098986069003108385) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 134149546344456) (lf 1006706695)) (node (lf 129754989985965) (lf 1116992774085738550) (lf 9076743922658138800150) (lf 129754989985965)) (node (lf 100344827939109294114897932) (lf 9371720694350722990108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 9371927890719907987540) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17043571204103) (lf 3359103) (lf 882782497342259212) (lf 17043571204103)) (node (lf 65424633159703) (lf 1144030866671910996) (lf 16509747304) (lf 65424633159703)) (node (lf 16174948497) (lf 8855274911780210950174) (lf 16174948497) (lf 16174948497)) (node (lf 66528440148023) (lf 141297176576020) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30238650343447) (lf 1116982327987077144) (lf 1098956382189010958) (lf 30238650343447)) (node (lf 4228341815) (lf 7527109330774125920272) (lf 107759119401010) (lf 4228341815)) (node (lf 5973401673) (lf 9297996777246626889772) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513899808129212) (lf 17248993398) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270367) (lf 900827139132686376) (lf 7748524305053594992660) (lf 270367)) (node (lf 1026937276696404162) (lf 8043600154838469885976) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6376054815) (lf 981884780365398070) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 1157560357452955718) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 7305658325498614562824) (lf 79791760533807327459983364)) (node (lf 12819226767) (lf 1116994973108994106) (lf 16778215460) (lf 12819226767)) (node (lf 8707854109071898132676) (lf 9298059818845317169180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114734799) (lf 141301337702433) (lf 17114734799) (lf 17114734799))) (node (node (lf 113811198828687) (lf 878296495001272336) (lf 1098955282677383180) (lf 113811198828687)) (node (lf 1107989974220062870) (lf 1135039058432458864) (lf 111055640870948) (lf 1107989974220062870)) (node (lf 64327403610195) (lf 9372080983420424912926) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445145505848) (lf 1098959680723755028) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13745439023113) (lf 900827138327379996) (lf 9002686729286012026900) (lf 13745439023113)) (node (lf 17114325175) (lf 6862891440528599253016) (lf 1062964968028782642) (lf 17114325175)) (node (lf 1794139) (lf 981879282807259180) (lf 1794139) (lf 1794139)) (node (lf 1056895) (lf 141303082745892) (lf 1056895) (lf 1056895))) (node (node (lf 3154436103) (lf 878297596391964716) (lf 9224470996535902896148) (lf 3154436103)) (node (lf 57729259987013) (lf 7822338305145354944536) (lf 57729259987013) (lf 57729259987013)) (node (lf 729169) (lf 9371864826031473524794) (lf 729169) (lf 729169)) (node (lf 3522857) (lf 141303082745960) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5033287691) (lf 3309933) (lf 945830695518486536) (lf 5033287691)) (node (lf 16174686383) (lf 1117002669690388552) (lf 15838576690) (lf 16174686383)) (node (lf 14027448463) (lf 9372080982320913285148) (lf 14027448463) (lf 14027448463)) (node (lf 16175177937) (lf 141296371826696) (lf 16175177937) (lf 16175177937))) (node (node (lf 79724190736521) (lf 1080953530431176720) (lf 9076897039547911536652) (lf 79724190736521)) (node (lf 16711622825) (lf 9297843639466133225488) (lf 1098987168514752548) (lf 16711622825)) (node (lf 134704470319301) (lf 9297996775047603634216) (lf 134704470319301) (lf 134704470319301)) (node (lf 1702428837122097210) (lf 1157554856673509398) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969822190145161576584) (lf 756694358199435294) (lf 891794094777729044) (lf 7969822190145161576584)) (node (lf 1564849) (lf 711652309779857432) (lf 9002956971651933814852) (lf 1564849)) (node (lf 1126021967399051474) (lf 8043699246124900122670) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3326211) (lf 115454224252961) (lf 3326211) (lf 3326211))) (node (node (lf 89462576903014139050622984) (lf 1080958479508570156) (lf 891795194289356822) (lf 89462576903014139050622984)) (node (lf 119310502109321) (lf 9298140881439586730008) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105553) (lf 9372062984415078187066) (lf 2105553) (lf 2105553)) (node (lf 3506485) (lf 630578721601978376) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 675614717875765256) (lf 1335443)) (node (lf 1417261) (lf 1144009973803499566) (lf 9002893895968383074326) (lf 1417261)) (node (lf 981896882577490058) (lf 7527028272577902870556) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121098345) (lf 9372026965513663807564) (lf 8121098345) (lf 8121098345))) (node (node (lf 112711552835723) (lf 3219847) (lf 675616916899020812) (lf 112711552835723)) (node (lf 11363464596172407341076) (lf 1080977171206242382) (lf 13556842570) (lf 11363464596172407341076)) (node (lf 7583965257) (lf 6863008537417445982238) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028053) (lf 17248141326) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5704491029) (lf 900809545872900120) (lf 747675606019506190) (lf 5704491029)) (node (lf 1024061) (lf 8043492064049366286352) (lf 9002893904764476096550) (lf 1024061)) (node (lf 65427317907539) (lf 9297942734051098345516) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672121417788) (lf 14093533217) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551960966121102950414) (lf 1080971123556745246) (lf 1098959680723894292) (lf 10551960966121102950414)) (node (lf 42336097181701) (lf 7379481339386699038744) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353237) (lf 9371846809433940754486) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 1157562556342026308) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3162451) (lf 74770146426888) (lf 1543626759)) (node (lf 1062952877965025420) (lf 1144021519950659638) (lf 1125982378402840598) (lf 1062952877965025420)) (node (lf 121509793849541) (lf 7379517370382741323804) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823949) (lf 1144034160575987798) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43433863667727) (lf 3473791) (lf 1062926485121433612) (lf 43433863667727)) (node (lf 101717107859607) (lf 136350381572182) (lf 137454792163436) (lf 101717107859607)) (node (lf 185823237144659) (lf 918821191174160414) (lf 185823237144659) (lf 185823237144659)) (node (lf 7986667575) (lf 882786895388745748) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256632915856673923078) (lf 1144021517937393688) (lf 9076689875064563744782) (lf 10256632915856673923078)) (node (lf 4228309039) (lf 9371783738148436525072) (lf 1126007667169984562) (lf 4228309039)) (node (lf 8120901717) (lf 8043681230626878980140) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577470014) (lf 17249026170) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1319071) (lf 954855490918711336) (lf 909808495569223700) (lf 1319071)) (node (lf 5302198343) (lf 7822257240352062128152) (lf 5302198343) (lf 5302198343)) (node (lf 17114587355) (lf 9371927874227233570870) (lf 17114587355) (lf 17114587355)) (node (lf 3473695) (lf 111061479784522) (lf 3473695) (lf 3473695)))) (node (node (node (lf 110512261177481) (lf 3391835) (lf 9076545756577952743432) (lf 110512261177481)) (node (lf 3288719401) (lf 918844286085726280) (lf 111061815083046) (lf 3288719401)) (node (lf 1695823) (lf 8043699236229295472668) (lf 1695823) (lf 1695823)) (node (lf 17047617742) (lf 725157614459142152) (lf 17047617742) (lf 17047617742))) (node (node (lf 927837191354318991) (lf 878304191582781456) (lf 8707745985290935238668) (lf 927837191354318991)) (node (lf 3825655833) (lf 1144050655733727352) (lf 134148203626532) (lf 3825655833)) (node (lf 64327135158293) (lf 774711500656181288) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775325369) (lf 10805755926) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84628054252200188107210772) (lf 954852741669879836) (lf 9932521492) (lf 84628054252200188107210772)) (node (lf 516157) (lf 7822122132363240767512) (lf 134148204068914) (lf 516157)) (node (lf 104576584825608357357961290) (lf 9298140892434703007788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105599) (lf 137449758998564) (lf 2105599) (lf 2105599))) (node (node (lf 100066833784994) (lf 878304193461829676) (lf 10066739222) (lf 100066833784994)) (node (lf 57729796874309) (lf 9371864807339775852568) (lf 57729796874309) (lf 57729796874309)) (node (lf 1827037) (lf 9298113878533520130106) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 141304022384744) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624270987) (lf 3408241) (lf 639588115316588556) (lf 13624270987)) (node (lf 11879653521) (lf 1144024269602144328) (lf 108864805060676) (lf 11879653521)) (node (lf 14966972619) (lf 7379454321087469649950) (lf 14966972619) (lf 14966972619)) (node (lf 16577896691) (lf 1157506477490077708) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559503) (lf 1144003925214478352) (lf 82472901722126) (lf 114910844559503)) (node (lf 67624193450035) (lf 6862891436130552741904) (lf 1098989367538040868) (lf 67624193450035)) (node (lf 119311307415701) (lf 8043681228427855724584) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204713140411) (lf 294945) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10478164998020239958036) (lf 783715955963707422) (lf 1062930883167944724) (lf 10478164998020239958036)) (node (lf 1548465) (lf 9297870665461944008728) (lf 1126007667170279492) (lf 1548465)) (node (lf 1810525) (lf 9298113871936450363438) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 141303619682354) (lf 3482023) (lf 3482023))) (node (node (lf 97318121824393) (lf 1144021519279570988) (lf 1107967979624366102) (lf 97318121824393)) (node (lf 972888033719779464) (lf 6198817663272125448220) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1876163) (lf 954873077937373256) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 639585920856735752) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409359877) (lf 3162443) (lf 91268592222216) (lf 1409359877)) (node (lf 7315234853) (lf 918834390481076278) (lf 9076689879462610255894) (lf 7315234853)) (node (lf 51132458688581) (lf 9371702679952213475356) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 9371900865823608832078) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3342715) (lf 111060070252556) (lf 112711552966797)) (node (lf 1499191) (lf 116559171993684) (lf 137452510462026) (lf 1499191)) (node (lf 14027448521) (lf 8855256897381701435422) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982863588) (lf 1157516373229092878) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108525703317) (lf 927831143637172248) (lf 1062927584633061390) (lf 117108525703317)) (node (lf 12685107373) (lf 6862963493724590800912) (lf 9076689888258703278118) (lf 12685107373)) (node (lf 65427317907479) (lf 819749695953223724) (lf 65427317907479) (lf 65427317907479)) (node (lf 139105067245757) (lf 2105448) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 122606218043535) (lf 774711505823563816) (lf 7453367392674450538516) (lf 122606218043535)) (node (lf 1459212463588810756) (lf 8043564126041450856472) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16980353181) (lf 8043699250522946633782) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 945864784204152902) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764917767) (lf 3293523) (lf 945830694041714696) (lf 4764917767)) (node (lf 4228243495) (lf 918841538850160698) (lf 13153894436) (lf 4228243495)) (node (lf 121509793849485) (lf 9371765730346996776988) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 9372026973210245202010) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 878285499884830736) (lf 8707610877302113878028) (lf 96216999387275)) (node (lf 135802505322663) (lf 139651063988310) (lf 91262820859940) (lf 135802505322663)) (node (lf 133605361344659) (lf 9371900839435329765406) (lf 133605361344659) (lf 133605361344659)) (node (lf 139654621749490) (lf 909808493555621908) (lf 139654621749490) (lf 139654621749490))) (node (node (lf 100615985504407) (lf 878294296783290396) (lf 82473304375316) (lf 100615985504407)) (node (lf 8523341871) (lf 9298113855443775946768) (lf 1098987168514752562) (lf 8523341871)) (node (lf 8120901657) (lf 918828887755554860) (lf 8120901657) (lf 8120901657)) (node (lf 17114816759) (lf 3355738145) (lf 17114816759) (lf 17114816759))) (node (node (lf 1368227) (lf 981877088682983464) (lf 9002956945263654748180) (lf 1368227)) (node (lf 5839052807) (lf 9371783742546483036184) (lf 5839052807) (lf 5839052807)) (node (lf 17114587295) (lf 7822320309438543102010) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 1157560357721391178) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109962438246537) (lf 3408225) (lf 74773770420232) (lf 109962438246537)) (node (lf 3288702993) (lf 954873083104755784) (lf 134151559610406) (lf 3288702993)) (node (lf 12322848423588720623686) (lf 8043735265026314502172) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17047339182) (lf 747672307484598280) (lf 17047339182) (lf 17047339182))) (node (node (lf 26939175854093) (lf 918841536031588368) (lf 909804097522712588) (lf 26939175854093)) (node (lf 991289) (lf 5829855753602429288464) (lf 945863679390810148) (lf 991289)) (node (lf 102762974726248130400632852) (lf 7379517376979811090472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812229816) (lf 1157516373765963798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462613) (lf 981874339434151964) (lf 115458653700116) (lf 101715094462613)) (node (lf 499761) (lf 9371648634557661675544) (lf 1126029657402867762) (lf 499761)) (node (lf 138003542139091) (lf 9298276000423524368428) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 1157536166049300518) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 918841537910636588) (lf 115458787917846) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 9371873814539030609944) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 1144016568389910586) (lf 1826977) (lf 1826977)) (node (lf 3506477) (lf 1108019656671526945) (lf 3506477) (lf 3506477)))) (node (node (node (lf 24740957921293) (lf 3506545) (lf 666609713080860684) (lf 24740957921293)) (node (lf 168229171806259) (lf 112161125482572) (lf 129755526299716) (lf 168229171806259)) (node (lf 122609439662223) (lf 6862963501421172195358) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 10805673996) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674566190327676371080) (lf 734173610880778264) (lf 9076473702282449567758) (lf 7674566190327676371080)) (node (lf 137451705696443) (lf 702640712478588944) (lf 137447141605412) (lf 137451705696443)) (node (lf 134705007206549) (lf 918826688732299304) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204578660539) (lf 1318962) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121506572181645) (lf 878304192522305566) (lf 747678905359712276) (lf 121506572181645)) (node (lf 1515681) (lf 7822176175558769311768) (lf 9076707920249398837318) (lf 1515681)) (node (lf 6241869853) (lf 9372026949020989390894) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 891820483057057825) (lf 3211529) (lf 3211529))) (node (node (lf 96768366002312) (lf 900827139535339566) (lf 747680008495218710) (lf 96768366002312)) (node (lf 50033081294923) (lf 7379409283991684235292) (lf 50033081294923) (lf 50033081294923)) (node (lf 1597603) (lf 9298140907827865796680) (lf 1597603) (lf 1597603)) (node (lf 3473729) (lf 6124985639985762959368) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 111059801817096) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 100066497577014) (lf 9002920917566147346454) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 7527046286976412385308) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 981901273039814740) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3441021) (lf 135249326424076) (lf 918828892453707914)) (node (lf 65425170161715) (lf 1117009266760155220) (lf 135254024044626) (lf 65425170161715)) (node (lf 16174948557) (lf 7527109338470707314718) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982748884) (lf 1098966829294845966) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558702747794) (lf 89620398915608) (lf 891790796242960398) (lf 116558702747794)) (node (lf 16980091053) (lf 9297933711458680799248) (lf 9076897053841562697766) (lf 16980091053)) (node (lf 103367511432038939215151126) (lf 7379535393577343860780) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664527037) (lf 17248911468) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581619609750) (lf 878301994170105896) (lf 9002893894868871446548) (lf 999903581619609750)) (node (lf 125908377247941) (lf 7527091320773662916632) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604059) (lf 9298086854736732602422) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 1157554859894734918) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 1107960283042971656) (lf 22541666230281)) (node (lf 11879702671) (lf 102265520832570) (lf 852004) (lf 11879702671)) (node (lf 130306960629957) (lf 8043618171436002656284) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399366828) (lf 9372063014101892137072) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 113811198713999) (lf 878288798419763216) (lf 909804095509250060) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 1135026965952036954) (lf 1062940778772611108) (lf 1107989974287311014)) (node (lf 8929206032956583854226) (lf 9150666011339979096094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139654554599606) (lf 81370840047636) (lf 139654554599606) (lf 139654554599606))) (node (node (lf 100065759912082) (lf 819744752848519196) (lf 7231799298206673846292) (lf 100065759912082)) (node (lf 12819325087) (lf 6198808653873847435288) (lf 1098989367538040882) (lf 12819325087)) (node (lf 16711885001) (lf 954857684774584364) (lf 16711885001) (lf 16711885001)) (node (lf 17114783967) (lf 141300532297764) (lf 17114783967) (lf 17114783967))) (node (node (lf 1368103) (lf 1134999476013858856) (lf 1107966880113295380) (lf 1368103)) (node (lf 13826056386) (lf 8043681219631762702360) (lf 13826056386) (lf 13826056386)) (node (lf 1056863) (lf 7822338323837052616762) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 141301337882706) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3514795) (lf 7748515291257270468616) (lf 1006739467)) (node (lf 7583703057) (lf 981894680869027912) (lf 13288128562) (lf 7583703057)) (node (lf 14027448523) (lf 1144000075715493916) (lf 14027448523) (lf 14027448523)) (node (lf 13577380161132188991536) (lf 1157533965012746248) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 82209907356971112272592904) (lf 89619862044688) (lf 1098955282677825548) (lf 82209907356971112272592904)) (node (lf 12416639145) (lf 6862873421732043227152) (lf 1126007667169984548) (lf 12416639145)) (node (lf 119311307530389) (lf 9371765736944066543656) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827377979483) (lf 1157533965952270358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101715094446217) (lf 1134996726765027356) (lf 135249863294996) (lf 101715094446217)) (node (lf 401441) (lf 6862900447727854010392) (lf 9002902928456405270596) (lf 401441)) (node (lf 138003676356811) (lf 8043618181331607306286) (lf 138003676356811) (lf 138003676356811)) (node (lf 3252619) (lf 1157554857747251238) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 94568939438124) (lf 135249997512726) (lf 26940786647049)) (node (lf 110514274869385) (lf 9371900836136794882072) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 9371927876426256826426) (lf 1810593) (lf 1810593)) (node (lf 3309875) (lf 76974940848136) (lf 3309875) (lf 3309875)))) (node (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7748299120674179547148) (lf 80999653353768227677749252)) (node (lf 7852236851) (lf 1080976071694614604) (lf 111063962566726) (lf 7852236851)) (node (lf 1712209) (lf 8043555122140730982430) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 141296639705100) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 774708756306296856) (lf 108861181181966) (lf 10134659219)) (node (lf 16778772667) (lf 6346391609265000529936) (lf 891803990382493734) (lf 16778772667)) (node (lf 9003002018649834406036) (lf 8043735271623384268840) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135045111048782010) (lf 13154656324) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 990879889489035404) (lf 918841536971112478) (lf 9002758786880050085908) (lf 990879889489035404)) (node (lf 2105505) (lf 7379472332187444281368) (lf 1107994367903989830) (lf 2105505)) (node (lf 8389369933) (lf 837769592020877366) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 945863679390810145) (lf 3326221) (lf 3326221))) (node (node (lf 3959808045) (lf 954858789453594670) (lf 945838390623223830) (lf 3959808045)) (node (lf 1486237360156401674) (lf 711654508803112988) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16443547845) (lf 954875276960628812) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 666607518621007880) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 1204363) (lf 3211591) (lf 6124994647185017716744) (lf 1204363)) (node (lf 163830319906826) (lf 1116988376039227438) (lf 7305793441184017317910) (lf 163830319906826)) (node (lf 981897982156300482) (lf 9371657643955939688476) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974919) (lf 1144026463994560588) (lf 974919) (lf 974919))) (node (node (lf 112709673787531) (lf 3506553) (lf 675616912335618060) (lf 112709673787531)) (node (lf 4093943829) (lf 954876381639639118) (lf 135253218738246) (lf 4093943829)) (node (lf 5436448841) (lf 7822203200455068467230) (lf 5436448841) (lf 5436448841)) (node (lf 136905641320661) (lf 725160913396727822) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946361877) (lf 878301993096364056) (lf 134149948997646) (lf 1946361877)) (node (lf 8389107771) (lf 7600770206279531741200) (lf 1107976775717503014) (lf 8389107771)) (node (lf 65426915254355) (lf 9371927866530652176424) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084797) (lf 13556596769) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 34636696838159) (lf 981874339568369694) (lf 945837291111596052) (lf 34636696838159)) (node (lf 1728707) (lf 8855211858086892765208) (lf 1098993765584797778) (lf 1728707)) (node (lf 16980353243) (lf 900819986804178998) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 1107993268392067105) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 135249057988616) (lf 1543577607)) (node (lf 129754184654988) (lf 1135007172595253302) (lf 1062931982680129558) (lf 129754184654988)) (node (lf 114912724082885) (lf 6862972507520915324956) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 9372026969911710318676) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603766799) (lf 3383707) (lf 891789696731217932) (lf 25840603766799)) (node (lf 93696104730989123407855654) (lf 119857706909782) (lf 16778215528) (lf 93696104730989123407855654)) (node (lf 8855378520966094717072) (lf 9297996769550045495326) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800663) (lf 747678904554364948) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836387863) (lf 1134996726496591896) (lf 9002893891570336563214) (lf 47830836387863)) (node (lf 4228341807) (lf 8043618164838932889616) (lf 1062957271447273522) (lf 4228341807)) (node (lf 8120901719) (lf 9371783753541599313964) (lf 8120901719) (lf 8120901719)) (node (lf 9445872510601273245884) (lf 16778215457) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 270365) (lf 918826693899681832) (lf 891794097059708948) (lf 270365)) (node (lf 1026937276964839618) (lf 9297978751853001097240) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523604047) (lf 1135007169977696310) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 1157562556476244038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 7748380183268449107976) (lf 79791760605864921497911300)) (node (lf 855780697969049742) (lf 1135009371618508858) (lf 11140481062) (lf 855780697969049742)) (node (lf 8117504253868195217548) (lf 9371846795140289593372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734767) (lf 141303082745889) (lf 17114734767) (lf 17114734767))) (node (node (lf 783713206245908618) (lf 783715955024183312) (lf 1107962482066341900) (lf 783713206245908618)) (node (lf 1515577) (lf 1144046257687216240) (lf 115454224252964) (lf 1515577)) (node (lf 51132995625029) (lf 6715389554328785485864) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955257345633878072) (lf 1157559254585868308) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 9076473705580984451092) (lf 48929945329673)) (node (lf 12819226783) (lf 7379400274593406222360) (lf 1098993765584617522) (lf 12819226783)) (node (lf 67626206978131) (lf 1080958476085805100) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056893) (lf 134151224066084) (lf 1056893) (lf 1056893))) (node (node (lf 10846928735012546469894) (lf 819749701120606252) (lf 9224480003735157653524) (lf 10846928735012546469894)) (node (lf 40136939708425) (lf 918817892639277080) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 8043708259921224646714) (lf 729121) (lf 729121)) (node (lf 3162411) (lf 141303619682408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 614411) (lf 3342701) (lf 1098953083654569992) (lf 614411)) (node (lf 11879686313) (lf 1135017068199903304) (lf 16375513138) (lf 11879686313)) (node (lf 122609439695047) (lf 6420223629252828135454) (lf 122609439695047) (lf 122609439695047)) (node (lf 16175177905) (lf 1157559253780561928) (lf 16175177905) (lf 16175177905))) (node (node (lf 114908697059469) (lf 1116982327450206224) (lf 666610813532012558) (lf 114908697059469)) (node (lf 16711622809) (lf 5829873768000938803216) (lf 1107994367903711268) (lf 16711622809)) (node (lf 117112149942421) (lf 9371783751342576058408) (lf 117112149942421) (lf 117112149942421)) (node (lf 1702429936633724986) (lf 1157559254720086038) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7969822190145161560200) (lf 878294296917508126) (lf 909808493555646484) (lf 7969822190145161560200)) (node (lf 1564833) (lf 8043492068447412797464) (lf 9076743947946906239044) (lf 1564833)) (node (lf 1126021967399051466) (lf 9298077843139431333934) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3350935) (lf 115459526115378) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582308) (lf 1116987276527599660) (lf 945838390623109142) (lf 89464347826477860678582308)) (node (lf 972891882211819716) (lf 9371927857734559154200) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1712289) (lf 9372080998813587701818) (lf 1712289) (lf 1712289)) (node (lf 3359031) (lf 8707493781512778776584) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3457353) (lf 9002686722688942260232) (lf 1597587)) (node (lf 3288703013) (lf 837769597188259894) (lf 9076680872263355498518) (lf 3288703013)) (node (lf 981897982089117834) (lf 7822176177757792567324) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584161865) (lf 9372062994310682837068) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293082253) (lf 3244411) (lf 9395535884) (lf 95118293082253)) (node (lf 11363716799950966112292) (lf 1117005968225271886) (lf 129755928952906) (lf 11363716799950966112292)) (node (lf 5436416017) (lf 7379517371482252951582) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 78067741761550) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 891790796242845710) (lf 86321931657363)) (node (lf 4094009373) (lf 9150296708473952649232) (lf 9076680881059448520742) (lf 4094009373)) (node (lf 65426781003847) (lf 7379517379178834346028) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792886373586534460) (lf 14094180434) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549654) (lf 1116982328389730334) (lf 1107966880112853012) (lf 10551960982613844549654)) (node (lf 46734143692805) (lf 7527055291976643887128) (lf 46734143692805) (lf 46734143692805)) (node (lf 14832803997) (lf 7600977392753112088630) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 909835981346619425) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3195219) (lf 882780298319003656) (lf 2617368583)) (node (lf 1433647) (lf 900822190994817082) (lf 9076897045045469675542) (lf 1433647)) (node (lf 130305886871749) (lf 7527091322972686172188) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1144046255204073558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 1098955282677268492) (lf 81605370723237347941498886)) (node (lf 135802102669479) (lf 138549404860502) (lf 135256305746036) (lf 135802102669479)) (node (lf 185823505580115) (lf 9150512888952648220702) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672243) (lf 882786899482673172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10256777044238889312262) (lf 734173611149213724) (lf 8707773007988211138574) (lf 10256777044238889312262)) (node (lf 4228309023) (lf 7822320286348798918672) (lf 909835981346619442) (lf 4228309023)) (node (lf 5973385241) (lf 9298059827641410191404) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186634616894) (lf 91262015537185) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 954870334661230632) (lf 8707773011286746021908) (lf 1319069)) (node (lf 5839069255) (lf 837753099346460696) (lf 5839069255) (lf 5839069255)) (node (lf 14967070879) (lf 9372026953419035902006) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 141300801011786) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 9224119709167897591816) (lf 110512261243017)) (node (lf 3288719377) (lf 918844288233209928) (lf 115459861659686) (lf 3288719377)) (node (lf 52232104534087) (lf 9298077833243826683932) (lf 52232104534087) (lf 52232104534087)) (node (lf 17047617710) (lf 10805641224) (lf 17047617710) (lf 17047617710))) (node (node (lf 927837191354310794) (lf 900809545336029200) (lf 9002893890470824935436) (lf 927837191354310794)) (node (lf 8120639543) (lf 1144052854756982908) (lf 135247849472036) (lf 8120639543)) (node (lf 64327135043605) (lf 9371720700947792756776) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641107641) (lf 82465788272662) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054252200188107210760) (lf 954870333855924252) (lf 107762072190996) (lf 84628054252200188107210760)) (node (lf 516153) (lf 702645110525100056) (lf 135247849914418) (lf 516153)) (node (lf 12765696389844770185298) (lf 9371927868729675431980) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 2105597) (lf 141304022384676) (lf 2105597) (lf 2105597))) (node (node (lf 100067236438178) (lf 900814494413422636) (lf 107762206408726) (lf 100067236438178)) (node (lf 44535120437257) (lf 7822347312344609701912) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827033) (lf 9371900854828492554298) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 1157559260491448428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 111060205011083) (lf 3441009) (lf 639588116256112652) (lf 111060205011083)) (node (lf 16174686377) (lf 927853684363739212) (lf 111063828348996) (lf 16174686377)) (node (lf 122609439694991) (lf 7822176178857304195102) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846332147) (lf 675616912134291468) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316510998665) (lf 1144021517400522768) (lf 675618011847245838) (lf 97316510998665)) (node (lf 8254906427) (lf 7379400270195359711248) (lf 1098993765584617508) (lf 8254906427)) (node (lf 134704738771093) (lf 9371846801737359360040) (lf 134704738771093) (lf 134704738771093)) (node (lf 139105067229403) (lf 1318948) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 10478164998020239958028) (lf 878297595452440606) (lf 1098959680723779604) (lf 10478164998020239958028)) (node (lf 1548449) (lf 6346436649659320827928) (lf 9003074065242245660740) (lf 1548449)) (node (lf 6241869909) (lf 9371900848231422787630) (lf 6241869909) (lf 6241869909)) (node (lf 3514795) (lf 135247849472033) (lf 3514795) (lf 3514795))) (node (node (lf 101716168335497) (lf 819750800632234030) (lf 7305658333195195957270) (lf 101716168335497)) (node (lf 972891882211819656) (lf 6346391615862070296604) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1876131) (lf 9298113886230101524552) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 5534689829625983565832) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 9127215112) (lf 2483101701)) (node (lf 7315234829) (lf 927841589735833654) (lf 9224263832052555104278) (lf 7315234829)) (node (lf 59928551710789) (lf 6715389547731715719196) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642281) (lf 1135020364117229646) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907479523466) (lf 3375485) (lf 9396092940) (lf 774704907479523466)) (node (lf 31339772796967) (lf 981901277938794580) (lf 14093713490) (lf 31339772796967)) (node (lf 16174948559) (lf 9297978755151535980574) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863572) (lf 882783596853862414) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85772108734610) (lf 927848735823216664) (lf 1107963581577854990) (lf 85772108734610)) (node (lf 12685107357) (lf 7527046280379342618640) (lf 9002956955159259398182) (lf 12685107357)) (node (lf 65426780905495) (lf 8043600165833586163756) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067180253) (lf 15838576673) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592719) (lf 878296496611885096) (lf 7748515297854340235284) (lf 122608365592719)) (node (lf 1459212463857246212) (lf 9297942723055982067736) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1826911) (lf 9298077847537477845046) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 1157540566243360838) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 74773770305544) (lf 4765048839)) (node (lf 3154436111) (lf 927843788759089210) (lf 13288128548) (lf 3154436111)) (node (lf 130305886871693) (lf 7379535384781250838556) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 9298276025712291807322) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431691) (lf 734172510832263184) (lf 9076545758776975998988) (lf 113809185431691)) (node (lf 135802505322647) (lf 1080983768276009050) (lf 882796790993436708) (lf 135802505322647)) (node (lf 1089990970819895490) (lf 1134993975838162974) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1144050661371822262) (lf 945837291111456788) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 675621310382129172) (lf 100615985488019)) (node (lf 8523341855) (lf 9372026932528314974224) (lf 1107994367903711282) (lf 8523341855)) (node (lf 14564368585) (lf 8043699245025388494892) (lf 14564368585) (lf 14564368585)) (node (lf 140204578889951) (lf 8657453092) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3020234789) (lf 981891932425502760) (lf 9224317874148572020756) (lf 3020234789)) (node (lf 12027664488512367419398) (lf 7527172385566955733016) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 778333) (lf 900822185827434554) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 1157562556744679498) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109962438312073) (lf 3440993) (lf 1098953083654127624) (lf 109962438312073)) (node (lf 7583703085) (lf 954873085252239432) (lf 135251071254566) (lf 7583703085)) (node (lf 12322848423588720623630) (lf 9298113862040845713436) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974385) (lf 747672313591545864) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 927831143100301328) (lf 9002920912068589207564) (lf 44531361898509)) (node (lf 3825541145) (lf 6198790635077291409424) (lf 107759119400996) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 7527091329569755938856) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315055288) (lf 882787994900373526) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119307280507029) (lf 981891931620196380) (lf 9932963860) (lf 119307280507029)) (node (lf 499745) (lf 6198817661073102192664) (lf 1108019656671526962) (lf 499745)) (node (lf 138003542139083) (lf 9372062976718496792620) (lf 138003542139083) (lf 138003542139083)) (node (lf 3187075) (lf 945847192018108454) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 927836092177694764) (lf 10067181590) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 954846689658306584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 8855419042361449857082) (lf 1810649) (lf 1810649)) (node (lf 3457327) (lf 1157562559563251828) (lf 3457327) (lf 3457327)))) (node (node (node (lf 42333143965709) (lf 3539313) (lf 666609714020384780) (lf 42333143965709)) (node (lf 3825623077) (lf 112163272966220) (lf 134153572876356) (lf 3825623077)) (node (lf 13893165199) (lf 7379472335485979164702) (lf 13893165199) (lf 13893165199)) (node (lf 16846315731) (lf 17248124940) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850316) (lf 878288798956634136) (lf 9529753614) (lf 7674638256168252850316)) (node (lf 137451705696443) (lf 8043483056850111528976) (lf 1099008059235991588) (lf 137451705696443)) (node (lf 134704470204565) (lf 8043699242826365239336) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052860663513306) (lf 1056818) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 121508719730837) (lf 900809546275553310) (lf 7231871355800711905300) (lf 121508719730837)) (node (lf 2105529) (lf 756688306053644312) (lf 945864780378947654) (lf 2105529)) (node (lf 6241820749) (lf 7379535399074901999670) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 891820489163980868) (lf 3178765) (lf 3178765))) (node (node (lf 101166412513416) (lf 918829992434565166) (lf 9076545764274534137878) (lf 101166412513416)) (node (lf 50032947060747) (lf 7526983236581629083676) (lf 50032947060747) (lf 50032947060747)) (node (lf 133056209371298) (lf 9371927884122838220872) (lf 133056209371298) (lf 133056209371298)) (node (lf 3506497) (lf 666607514997129224) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483200005) (lf 3391821) (lf 115457848393736) (lf 2483200005)) (node (lf 130304007577741) (lf 981884785264377910) (lf 9076707893861119770646) (lf 130304007577741)) (node (lf 59928551661581) (lf 7822194192156302082076) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1135023662652112980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828892453732493) (lf 3473789) (lf 137448349712396) (lf 918828892453732493)) (node (lf 30239992635415) (lf 1135023665269669972) (lf 137453047332946) (lf 30239992635415)) (node (lf 14027432081) (lf 7822257243650597011486) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1157560353694859278) (lf 2023543) (lf 2023543))) (node (node (lf 116558702772373) (lf 981874339165716504) (lf 909805195020877838) (lf 116558702772373)) (node (lf 16980091037) (lf 9371720687753653223440) (lf 891820483057057842) (lf 16980091037)) (node (lf 103367511432038939215052822) (lf 7527109346167288709164) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104127525053) (lf 16375881844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581619609742) (lf 837761900606865448) (lf 9076680871163843870740) (lf 999903581619609742)) (node (lf 8412670172896167502018) (lf 7600878297068635340824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 954863182332723254) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 1098987168514752545) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 1125974681820889096) (lf 40133852274697)) (node (lf 105015105872015) (lf 981886984287633466) (lf 15838576676) (lf 105015105872015)) (node (lf 121509793800333) (lf 9371783744745506291740) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994217999302828) (lf 9372081028500401651824) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 96217938911371) (lf 756694357259911184) (lf 945832893065084940) (lf 96217938911371)) (node (lf 1107989974287310998) (lf 1144034163059310682) (lf 1107976775717404708) (lf 1107989974287310998)) (node (lf 1089990970752647314) (lf 9298239963929923944478) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 81372518350868) (lf 2039929) (lf 2039929))) (node (node (lf 100066162573463) (lf 837759151358033948) (lf 7305586274501646270484) (lf 100066162573463)) (node (lf 17114325179) (lf 6346382606463792283672) (lf 1107996566926999602) (lf 17114325179)) (node (lf 14564270233) (lf 8043735273822407524396) (lf 14564270233) (lf 14564270233)) (node (lf 17114783935) (lf 111061479538724) (lf 17114783935) (lf 17114783935))) (node (node (lf 30239724216359) (lf 1144006675268616232) (lf 1125981278891212820) (lf 30239724216359)) (node (lf 1646665) (lf 9298059816646293913624) (lf 1646665) (lf 1646665)) (node (lf 778273) (lf 918836584336949306) (lf 778273) (lf 778273)) (node (lf 3408169) (lf 1157554860700041298) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106507) (lf 3539297) (lf 882780300735184904) (lf 106507)) (node (lf 11879702701) (lf 981894683016511560) (lf 13556596786) (lf 11879702701)) (node (lf 114912858300559) (lf 9371927859933582409756) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 909815644542287880) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849072140) (lf 107212048089104) (lf 1107962482066784268) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 7526956208386795044880) (lf 909835981346619428) (lf 12416639129)) (node (lf 121510330785989) (lf 7379535391378320605224) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979451) (lf 945838390623084566) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119307280490633) (lf 1135014318951071772) (lf 137448886583316) (lf 119307280490633)) (node (lf 96718788214909369626001440) (lf 7526983234382605828120) (lf 9076689904751377694788) (lf 96718788214909369626001440)) (node (lf 138003407855819) (lf 9297996778346138517550) (lf 138003407855819) (lf 138003407855819)) (node (lf 3260675) (lf 1107976775717404705) (lf 3260675) (lf 3260675))) (node (node (lf 57727649128485) (lf 107213927137324) (lf 137449020801046) (lf 57727649128485)) (node (lf 114912455614601) (lf 981868287690981400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 9298239979323086733370) (lf 1777873) (lf 1777873)) (node (lf 3326259) (lf 630578717038575624) (lf 3326259) (lf 3326259)))) (node (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 666609717644263436) (lf 81000834017446539126980612)) (node (lf 3422855189) (lf 1117004868713644108) (lf 115462009143366) (lf 3422855189)) (node (lf 5436465229) (lf 9297933719155262193694) (lf 5436465229) (lf 5436465229)) (node (lf 8121131093) (lf 882782497342234636) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 878296495538143256) (lf 111060204470286) (lf 14161191059)) (node (lf 1548349) (lf 6420178585559972954128) (lf 909818389160411174) (lf 1548349)) (node (lf 9002984002601856041108) (lf 9371900844932887904296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144052310303523002) (lf 17248583748) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 990895282853224596) (lf 927831144039825438) (lf 9076545763175022510100) (lf 990895282853224596)) (node (lf 9445588753034933305504) (lf 7527046284777389129752) (lf 9076897071433748742214) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 8043618185729653817398) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 945863682545041476) (lf 3211535) (lf 3211535))) (node (node (lf 3154485259) (lf 95668451065902) (lf 82470351814678) (lf 3154485259)) (node (lf 1486237360290619402) (lf 8043492070646436053020) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 134156258156740) (lf 8043735291414593568844) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227973) (lf 9002677715489687502856) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p37189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc41164c998e9e1d346d983590ea636bc1bd83711d0a18841168d1a83171d343a98daf09221d446d885350352176c1be837100e2038c3c187850ed61db43c987f510b205440a78105031605fc61a418b82421d3c3a68db30e86174c1be83690b020c4c2e5835f0316067464c53e986b21d343a98daf0e9e36cc2f285db2902188430f8d1b1b324fa4a419479089601c40498095164630d40d5825d0b020c4ca3687810ed252163ce816ea7d31d343a98daf0e9e36cc30f8d990c42346c1ac87511b6228ac51685e106fa0dec1bb837105b651fc5d4816702ca08b407e93e8a90739943a687511b62368c296874f1b6619ec3a186c711021dac3c187531b5e520430f8d990c42346c1ac837b06e251f4116946d80e2024c59181ab28d952061ac8fc4a8ff0b6416d8cdd009e2ea2a3ec25b04ba33740268b22a8f30d643a687531b5e1d3c6d983991b32187c7e2546d8922038a1acc74d0ea236c43a78db328da0d642fc867d1f8d360636d82f886b31d343a88db106b2149c6d443598e9e1d343a88db11b6619f46c0810528da18743a687511b621d4c6d7874f1b661d0c2f2837d06f651e461a81a70b020c4ca3a870f06b20b6416d8899114233745d487690ede21b43d1866302e2123424880711b1a2c8c02780faa8f3360408287530e9e18ec31e946d0c3a1d343a88db11b5e1d0c16a86c710fe220444387690ed61dbc44c886f0f2e51e45d481a902a200e4a388b2328f709742488662a8f31d3c3a68db30e8604546d1857928ef0c343874d819b021d4c3a7863b0c7a1d342ed837d06e251dca3c8c35012a060aa3cd46d0c3a1d343a88db10ea636bc3a78db30e8617841be83770b020c4c387947511320d6416c82db0ed233745d4886d02ce198c027848d1b1951de3a687511b621d3c6d985e10bb619e433d84fd1b4551d618985810d8e1c3c43f947391362262a38c5e506fa0dec04980fa9edb1ee4401c851100536063a7874d0ea236c46d98a2b145a0dc41b494710bee19dc33e8f6d1b0151c633885f6a8df1dc43cc546d8e9a1d446d887530c1a36ba6c0c2f51b013f5e3708f2c9edb3f5c1788f6c9e8b3a141098f44a8d7176c1be8371030151a60c08c34a8cf01941fd546585e24ebaa31c7530e9e18eaa30c4b11067001441988690ebd517e1788dcaa8bb152c257545b8e9a16c42f454598b120602a2bc33d033d51563a485270b32172aa29d4150fe55146a098170a89f1d34327544d86d2174c0cf544b8392091aa06c5cb281a135aa23c5cb288e1cbaa24c5cb279e511e9ff88528fc31da43f08292914b1dcc45293cea88b09840e481f8a88722944538896a8830c5ca1fc1af02fd50f60d7831706720dfaa01c3092805505e1a09416a87735dc0958db6a87350a42b1539186e60d8c9c8543786d60d8c17954358cde17daa18c25f0451507e1c084950b5650c4a0f85e9080214dc1d353f18ea64fc2a19c673057d19ae3a9866aa863160c2c283a6a85f100423d542d8ea214f436c542b8fe20d7aa0fc495283e17a2a14c4b90976509e33b8566a84b0e041d25401a8020d7aa11c1b503e1508633686b6833706b40cd541f87b611ea8bfc29f22fd50769ff879aa8370bc413a54198ee2217aa0bc1c9057550161989404a82b1dac44054138b961e7444d8854a81f15bca07416ba7c605aa3e9c89b0fa5503e2cc940e851b0c941465411835e164c04a8180a81f148c25585cb09a6503642a940b913620e242dc76f10b6172aa03c311280d50262e7847aa80f15f4312821d084a1f54411c85d1045501616486ab28070d7c9e794018fde4ffe45388a4a7fb10042b1478b911a1e2a9fcc1f1039f06d40e7428d86020b24139835f27f20a329fdc89b0fc14fe63f0889b0fe14fde29e86d6a7eb12a408153f38a5a135a9f8c4a10cd52dae5b6867d16d53d3e73e8e7b06fd3d367a68f4f06fd4fbe0d881650bc20dfa9f6c17105261e7c3f1c8830fc54fae33985f6a7d302340084161836205820ccc1ad03314f9e24d93e587320fc29f1c7a306be1dbc3fb53e186720bca9efc8690f994e869d08208a7bb17ec2fb4165836205929edc4af07fa4f6640b8830a79b0c4c9e647338e8a168c39953d781fe00429eac7350d790ee61c183b8a7a71cd432653d18e8a169c39953cf8e8a1cca9e6c7470b020d7c0b887f12797226c3ce53c98e9619849e3c35f10e221cc3fa488f9062222e43d888e9083229c4204825914e20921dec3830779218644588608eaf081c3e3875710c218a23c6c8690f194f1633a939c8eb71d6c00253c380ce0ffc9e0d3a104154efe031823704151d9e3b387d08ec71f3c3b0c0050ec61d829ddc7510e9a4eec9dec6730d694eee30493ba8eff22343bf53bb8c0a3f2a403c807111a20ba40bc87b102d1f2e011875d8f9606ec3ae87b68f771d9c3dd53b9870a10c41d353b78f661f1a9dac7fd105920d64288834a76721a441953b181fa00429d7c4b104ea20d442887dc8f67222c3d9477791161dda9d6c8690fb54eae1fe8005102e21ec3ad53a980d2032a9d3c06707f94e9601181baa7474e7c1c953a18f9e206e428881aa73f20543fec88b0ff94e763a8874d0d694e6e03480e501954e6600287b311161d529cbc06900214e564468806a72721ec3e547bd911a1ef29c8c1b5048d4e3e246825b0c3219829c6c1c903e5) (ReplayFast.packedGroup 6 0x176c1be80fd02fe318418980dd17d23a8433c81210ea238f416d853503521d0c1bd837706d237843b487910fe221fc0a786c70d8600e434f81f9057a34240c581e328ed37863a7874d0ea638fc1b88e9515922b1c6ba80110bb60df407e817f18c20c4c2c080dd17d206a403894849aeb1d4c3a7874d06fa0dec1b480691bc2091ca268d751982029c59b8087010a36c43208deb29563d72750c74f0e9a1d4c71f87511c7a17842ed80fd020213f4713810b0cfa3b1a74ac0dd1daa1d343a98be90ea61d342e9837d06ee0da40ce82bb198204940c54de18e9e1d343a98e3f0bb6174c1b8836900d201ac74a93bb05f2159c7508de10dc238d276ad4a91daa52ac744874d0ea652b623b864ca9571d4c3a6837b06d2028411b82471ae952a676a860b1db9514ea29835e91031d4ca27483d8352054407187838f26220c3c1418783522204443876b0ede1e0c3f9879701be0d7c0c3814c8f4f13543b7883c81bb03743d387530e9a1d4471e81331c3338bc0c586bb0d4a3c923f5c7710fd51e9e06e812100e21d4c3a68ac715920df400880691c3251346308cc11c9238bc2d2874f0e9a1d4c71f83130b02069c3a1837106d205bc3cd87a30ee61dbc3d388a1031e1c2c19494a78db6518e17c8de09f9f229c3f34e498e9a1d4c3a78e3f0ea219f471e40dd86f60ddc1b8836901ba4fba70cc74f0e9a1d4c71f87511c7a176c1be8371011602240bf8db10c8252246a981150c4a389c33d8fce81bb1d4c3a68ac715920374008837d06ee17840b1874f0e9a1d4c71f87511c7a0444713869d0cf63c826d7c5650db61c2a06ec37d06ee17840b181050e9e1d343a98e3f0ea238f42e9836900d2068466080dd18c20454724808b0112389c6d886411aa619ec405c6251f9d03760d280710e9e1d343a98e3f0ea238f43a183710b020c4c7c1879d0ed21fc406e8d531016342416c825306be0cbc194818b27c23782405c74d0ea21d4c71e804f009237e4a538b3681bb1d3c3a687531c7e16040d280711f061e8c3b788a10f3a1da44058781062601ac03480390ea238f43a185e50ba60dec1b88369010a023459b8db10916038c06e824f04b202a46ba8d091c32091c027847b039237e41d482250a620f5430e94630e1e17ac3608daf1e49529e3a9874d0e9e38fc2c0848f0e8614c40d388550b9616947175413a82605baa52c7530e9a17942ed837d06f6111c036840301ee513470c8b37198202a474654a38c3a112aa50c887293f21743cb549d80da0042a4dc7530e9a090c32754998ea61d343265477865e0d7a7c1c31302e13dee07f84ba9c1b19f4a3b4b239c1a2c8c7bd83cb1f0551c63a9874f0bf218f2732c7530e9a399430a94709ccb1d4c3a68e651bf1525e2e587931106215a3b6c76d0f0952563b8884ea927229c3d35491870252427d1cfa30c063f1aa48c5fb074d52360a8946902e15226a3c8db129123f14a4887510e9a5232a48c6011fa1523e3a8874d06ee0da415e948d8cda1ad27dfc1b503e5383659183d11c19383e7ce8fbf0a1e3f426f5c7530e9e1d346f58e0f1c7d51fe2a594649ed73dac7e8837706d251faa44c74f0e9a522430f8623291739646ac54898ea61d3c3a68e3f1cb237aaa38c61b1a11399630b8cee9c931d443a781150d39391e3528e2e9c1f188c6ac4deb8ea61d346f54e0d878e3e6a6f5c61f0c4a354a089c7510e9e044c34e4db19c923964724874d0ea2383c3a78e110ea638342ed837d06f60ddc1b88d3b0c423f1430a86171bd633e40fd8039009a2cc46d88c5103021d4c3a68e0d16621244724874f1c2234ec3108e470622095c3a18071013651c4071806b0f0239943b488990e11521e3a8874f0bc2176c34a869d0ce213eaa41c5e506fa0dec04f809d00d203e29f6c1a727d951fea3f8f5ca9030a649e4547f857a0a840c54e499c9251f63a787531cba19029f2c3931edb3db40dd4e498e9e1d4c30e874d0ea2383c7088e0d0e86176c1be837100e24f9401c9471061a0b54a3c8fc71c92185430b8deb19f201340278b31179a0974248853501c61e043c187690ed622643c9870f02a21604082817f18a151e62fc9462a8e31d443a68e0f0e9e19f470854698f3a226c3c853e58ea21d34707874f1c2219f43a787530ea21d347078e0d06f60ddc0fd8cf90c2e3f1c2fc863a90e31db44384e658db61d343a78e110bb6174c1b8836905f2159c6e286e11c1539761bd8371044539661bd8371044936c60b4820d0c4201d404f8e849b5f1d443a686b69647397472c83c51cc920e636383d7110a203e439880e8d3b1a742f586968f8b1dc43e2418b8e9a1d4c6d787511b62062c6c683598c2a3c520c5c74d0ea636bc3a78db30316366430f83591e39062e0c580390bca17849f2874d0ea636bc3a88db128d2337430b82d9031600e41ac874f1b6628ac51687430bca17842ed837d06ee368c33d852d0af21b1c43f8769107251e43108d1b28e22c8c01e8ba902ce059408280fd09ae0e24222946d089551e63a687511b621d4c6d7946919ba185ca40546d80d60042a34c18b00724fa61bd837703f5062e3a687511b621d4c6d7837b06ee4fa430b8cdd031607ea64cc76f10ea197a0c5c74d0ea636bc3a88db127d2185c66e804d1646013c5d4947f28fa176c1be837103163264a368d1b00ea51a2a36c35906f6)) (q (ReplayFast.packedGroup 6 0x8547784e3f8b023e0c713870e8f3b03643a7874d036a2b3c4f5948f28e218843ce47738ea61d3c3b98db09c7b17942ed9471089535d62fe8d749c6b06a416d8535029a52843634e2f8b020c4c387816d1c4f228470cc85d0f45383633685f69bf30f7402b4deb8bca176ca3885f70bfa112a6a9cd531bcb0dc41b482f29b5f17f42fb422d86f60dc42fc822c9aa736bc5f48d529b5f1d3c3a6866f0df1354e1b8837b044603643a7874d1bce349c31094711e8934263a7874d0bb6174c2b385630cee1be2630c8a303221dc63b887b097d33cb41788ef88c831d3c3a68d591a9e3f5c69340dd8ea61d3c6d886411bd6037259bc74f0e9a31943a185db0ba61c3c38485730db6159c62f4b1f8c2e0b64331d3c70cc52b2606c87510e9a379430b8ce68f3b3a547b540dd8e9a0dec1b88e850452037457c807b163d037603b8079184903663a9874d0bb60df41b880dd01b20604630418d87ba014a06cc0dd0e9a1d4c2f2837d06f60ddc1b88369031a048456480fb27de2cdc5f480d91b6201dc3ce8e4a8ee719046f58e8481b31d343a887531c7a1d3c71f867d01b2179406e874d0ea60dec1b4837106ee06340908ac927de2fa41be80fb166e1e7473340d98bca03743b985db088e11242fd861d0e9a1d443a98e3d06f60da41b88377031a048456493ef17d20b6c29a837d01f62cdc3a78e3f062616040d387430cf235d438788990ed2215443f86c31c5e144c28a8e831cc203642e54ac98e9a1d4c01c8ac917d21d3c71f858106261d4471e853505b63306083880b834e202a564c773031a04843a7874d0ea638fc1898581034e03743a185e50bc2176c1be837b06ee0dc40b18e49020a05b43d1876f11421c3c30e822d1591202e0a8946902d91dce1f9818d02421d4c3a7874d0ba60df41bb8369033a33044058e350ee62fa4092818b1a123cb4a1986f69a131d3c3a687531c7e0dc41b48d088ee71d343a983690ba60634090837d033a33042cf874f1c7e0c4c2c081a70bc20ddc1b88163020a05b43cd877310961544684c6db0dc2518a405c18d02421d3c3a687531c7e0c4c2c081a701ba1d0c2f285e10bb60df41bb8d0917d2058c0828e4902da3c843d194890ede2284387880b294534263a6875306d2174c0c6812106fa067466081271c5d202e18985810e86176c2e986790bfa35d46d7418d8e9e1d343a98e3f0b0206343b487430ea238f444c880b0c3a3832405c0dd0ea61d341bd837706e20da41168d531a12202c10a8f4e901734243a6875301ba0dc41bd822d101534263a6875301ba0dc41bd822d1e8a354a564c4491bd636c2405c2171aa51e7601e93e91a1106363a687530ea238f40c685271c5d06363a687530ea238f43c881e317d20b543a78e3f0cfa21fc3c081a7158e2b243a185e106fa0ddc36186c70f3a0414086816702c6389c01c880b0022063470c8b371bf239b40714df981ba1d4c3a6848b091e36c46fc8399294939b606e87530e9a0dec1b882550446354a70cc049009639920c6c37d06ee1d343a987511c7a1e440f18be90bc21e74082816305aa1d3c71f867d0e8621fc3618e2f10aa1ea43a7874d0ea638fc2c081a701ba1d4471e87430bca0df41bd86a5031604d466085a50b96063405080d701ee2cda405c74d0ea21d4c7368e3c8f3b1d343a887531c7a0b543a78e3f0cfa1d0c43f86c30d8e1e440f18be90bc20df41bb879d1016058c7638e191cdb04cc71786a5031538663a787510d3a0df41bb85e102ce21543a687531c7e16040d38ac7159238f43a180111c3217f42728ebb1cda0e646fc8e6500922cdc24785cb0a1a38ba736c74d0ea62b246d883a300ee012c59b4e1981ba521ca5285f91b6239646f58ec290171e743a7874d0ea638fc3a88e3d0cfa03745638ac910163b9c34e948909ee0444a52801090171d343a887531c7a05a406e85e506fa0dec1bb815301fa03ec59b80771b62202c0fd8e64901717942f083f1073204723cec74d0ea21d4c71e82d50e9e38fc33e83130b0203741bd83771cda39c49f681531c9607ec0f08d0883c70b540d38535020e053206ec74f0e9a1d4c71f87511c7a01c406e8be9035214d416d81e3101638620f1c74f0e9a1d4c71f87511c7a19f40f18cc101ba2fa416d853500e21d0c1bb8369024204940c582bf0d3e1b0c43f87690f3a4eec4058c60a77706a42c081071f05202e3a687510ea638f43a78e3f0cfa2b1c56485db06fa0dc40bf880b0022044c790480b8e9e1d343a98e3f0ea238f433e80890116354c3208db12912202a7aec1a929193b5612c883c9d4300e40fd4e958ea21d34a104d758ea21d3c27286710d251f9e1af814f0fe61e4e441879283c735d43a9874d158e2b241bb83690fce078c15f8e47826e00420f1c7e703c6174c1be8369057206723f3c18b1aea1d343a98ac715921f9c0084e1998c216040838f8328d205326f0c7f306bd1f9e3a687510ea638f472387e69aeb0df4034944c8fcf174c1be83690fce06723f8c5db06fa0dc40bf47e78242078c0de874d0ea21d4c71e80dd17d20b6c29a874f1c7e1d0c2ed837d06e20da407e8ea102fe19e463086c30b020c4c43e887f0ee61da43f3889905561c2c19294a683c71d4c3a68ac715921d4471e8e951aea00440f18cc1026e38620f1c74f0e9a1d4c71f83711d2a2b245638d750022) (ReplayFast.packedGroup 6 0x3da3cbc2510cbd060e0d781828f130c4c3864785a9261e3a3b9c5730e8e167c0d283070dc20ca4630870c8edf17ec1d1476b8716121c21247698dc209cc93543d38a560e2c1e94659834e0c140b6454f831e153ca4a87b086fb14a4093814c86b31d1c2bc86810e1d062e140828b230505fe338838701fe13a425e411380d61022071c11301c605fc034874f0e9a2b3c568837d0ba60dc41b4818b0021038e3a7874d0fe2038c63241138bb617940898359088e05fc036874f0e9a2b3c568837d0ba60dc41b4801128d63194071818b81fa0bcc0ce8de7198a2fa40c584b38ce61be2071c11301c61d3c3a685e10bb6140c714810d0f450d663a7874d06fa176c1bd83711c2251f41148d590ee601ec41c411382fe02843a7874d0ea2390406c837d0bca17842ed837106b212cc714852d0cb2185430b8dfb1a160fbc026804f00721dac59c8beb0356124407082db0f0a21cc3ca8151020a044a32cc74d0e9e12cc71487511c82038c33f8fc689670d6425986590ed21d3c3a68acf15a2004232ccf9b0e9e1d343b78ec101fa03fc32c476f81c61dbc7e344b38ed20d640bf80a101c61d3c3a687511c822b3c56880d90bca17842ed86150c2e37ec68583ef0732013401c876b009e38440088b3917d612240d582db0a6a03843c487850ff621cc42f879502a2041427e84b31c6238ec2b894548ed30d640bf80a10e9e1d343a88e4101b20df42f285e10bb60dc4034818118ca069c6ba86150c2e37ec68583ef009a00e43b5804f16722fac24882db0a6a03843c288730f2a1e740a843a587420e942fd844886b30d641ee87688edf0a0c7b447698e9e1d343a88e4101b20dec1bb81fb1a16185c6ba47439eda0e520bfc35902fe038c3a7874d0ea2390406c85e10bb60dec1bb87430ede185c68581fb07ba013c3d1850317d6042c714474386b21d3c3a687511c8203646ba86171a1603641bd837703f605fc1ee874d0e9e013459c81050ed61da401c87511c82013c5f5853505b620f463187430356054464c87969aeb038c7e38d539e860a047b4476f81c63f1c3b78f4298c701c43a7874d0bca176c30e946b0896319403b8e10966f0b640f54af980d6026244cc7890f0f1fec409417f82fe0d6606c874f0e9a1d4472083591bf505fe2f2817f0bc20fba0bfc74f0e9a1d4472080d906fa176c1b880391e2a185430b8dfb1a161dac027804d17d62ce416d85350922226441e810502fe1d3c3a68786913301c406c874d0e9e1d447208f150c2a37ec30b8d0b009a2ce40278beb0bca17841f3879d0f462264a35811e913301c43a7874d06fa176c1b883991c2201dc41cc18118c91e8e0718ec71d4a0a04755479d8e9e1d341be85db06e204140c18787820e31923c0c1090af63d723b4c03901c61d3c3a687511c8203641be85e50bc2176c1bd85c50b8212442448b391c2203dc026804b012602440388d0b17d6356463282d9061e3d7408487688edf0a2c760476b81b21d3c3a6825b04ba342c0268b388ed304142818e288d2f21d4320c85d0f0d08b612e849101bd038e071837d0bb60dc40bf874f0e9a319411680e30cf21d4472080d90e860df42f0837705aa521c34e83890c822fac0b380390ed237ec1cc94790d2d1da624686150a6220e234bc22d01c6521c1be83770bc2059c3a787510d3a1d3463283990096384459c80771cb2027c3b946418ea21d3c071874d1c820364083860d1d8108b63a7874d0bf2522c2fe80e306fa176c1b8864102fe08b2320c74f0e9a1d4472085e50bc20dec1bb81fb07e2342c7328696845b08b410685f90bfa17942ed8641088a01ac04b874f0e9a319407187511c8203643b48dfb0c2a3d0c76081b7020e342c0248bea8ed31d3c3a687511c8203640268d0b0c2e1a5e0db8f428c8308343a7874d0ea2390406c8e112906027c3118fc50c2a185c6fd804d1a1508b62fe80e30e9e1d341be85db06e208b471e81831ab238443b9807b18c9061e3208f42822704240bf8c6481c71d3c3a687511c822b3c56880d90bca17842ed94890226038c0c385eb0bfa17e46f5844507ce01ac6fd80110c2a03fc07e8f9b0cb33ef477185111c61061e3a7874d0226061c0718d590ea2390406c85e50bc20f9c6fd86151e8651c4320c2151f89061e08980e3020a1d3c3a680d90ea21d0c2ed85d3071235d427b8e2928e21a4c337866d0aca38ec71884ab1c1e39147de8659281d044e72e94890cf21d3c3a68751159e2b441be85d306d201c40468093012a2ce4632801101fa0674662818b0cda1a5c07e818b0d3e0364248825d020a1d3c3a687511c821d0c0888beb05aa0c2c29a81870d85038ea448d5300e2044c035808b010e038c78a874f0e9a1d44720948901b217942ed837b06ee185c30a8d0b1bf607ec1ee94710889038e33c80d90ea21d343a1837b06ee19046318c2515f2095c18886210356124459b88990ed21e0443680e328f600e430b81fb18291906a4481050cf203643a8874d0e8617942ed81a70b020c4c0b88e3f0f3e1874310876b088a355c41d838909ee4fcc6a141138f3a0e0c33c8d53020a01c43a7874d0e86176c2e9837106d2004408980ff28e239246ac8c250626069c2c081710f461dbc450870b0db60bdc2b286409c93392478e418b8e9e1d343a88e4106ee0da415f8e3103161a940958eea9c93))) (q (q (ReplayFast.packedGroup 6 0x160c2b354e3868e067aa70c04f05c6059aa6fc3411faf0b7c15e4ee3845e3f5a770cee31dc20dfaa6ed4732855536e20b839707fa13042a284bca9b31d8c10454d7845e0a5472554d5867a0bca9e6c0272799534e01694b8a9a319ac1b687269e230094a5c4f0f9e223c3c1bf54cf893a19aaa66c41b082e42e27c1c4c922f90e461c887ff102e3e0c1fd54cb8a76058aa64c3c72041531e24b83b8a7df00a49f754c5a8021cc2a61c81707f95306328827101954c4e3049312a97f15142574391a91e0e42a19d433103952f620b8396a977009ca5cc75b28d6205c77f54b784ea52d69d6875ea967180491e43d988c20f62a58c2a304e952be1409330a957180494b54a9a7260822162c3dd07750b0616283630581529e2729424a94b50a41cb54a381fe138c25e54758bfa51d2a4ac4e71ce1523e1df83baa91b1f3c401881b07263bfe77f83faa9170a848045489844a25a2a43c4a10a6e0f9aa42c49507ce14dc25b548383b23f92a3ec5550ab617a2a3dc37906de06bc0d99479844a027a989c6070c024c4aa3bc5fd074551d627283a69d8719dc25f48a79d86229a7bdcf7b096151aea148392a8c70ffc9ec84aea8b313342565457a7b20ffaa2ac4c1095d514618087f88efb0e4c03f877d100951361de83bb089a0efc9d183faa8671d9c10343d987b20ee2a17c82910a950a63fe8004a8430af4a0cc2df0275229e30488a6a82f08dc1034e959d2a1cc2a08c3d120354fde3c6875ea7e700943b053ef802a1d929f6c54102354fa62ca831f030521fe43f94730e154f7e21f83a6a79b00543b053c7842a3f629ddc50f0a2647929c7c49704de19aa71fc417099638fa7ecc1e1002e06ea7ebc295039d3f1e1ff8f83889a0ef27bdd3d9274d3db630092629ed70f741d04f69877220c4226881707fd3d3e12181ca9e8711dc1dc4eeb839e073411781d11dd53bfe1df844d07713bae3ae82069c6b132c71a4ee7804a034c009875b0ef201fa760c7610f721f3c7604ec38c02181c9319281036a0ef4226923d1d8649cc6d78ec785024a8a761c21500ce105c01183fb102a20743d987671d8306ec75dc2071d57074411781ca9d4b006c0dd4daf870219bc6d74e9590b622ba71fc021072d38d60108e2f895a2c7e9da8396914f1804928489b8b0a15923c3c5330f0d153e0d2854e911b096c58f4883834e51420b5c1a702d51a462478690874b0e041d2487b834e38fa439c30b27d9218e3a3947490bf0b74a0b485d870e50a23c0c52f0f0121660d38e2e90a3069c9e647978e961e5a423c7491c690f4e24383d286fb06a41be476b8aee1daa3c4c7470f111fee0d38f828d8f1d2436346c58e921b120b7c1a702dd05b60d3816c82e3069c0b8472f8e8a1cba398c7450e611cae3a2872a8e5b1d1439640db8356036a361c7490d851c263a3870881bf06ac06f465d8e96197232dc74b0cb505460d48150829b06a40a6414b8352052a0a7c1a9029d1c2e3a3870a8e1f1d1c387470d8e8e1c3232fc74b0cbd1f663fd87d88f4b1fec3d2481190ba211a3f6c85d10211ebe42e87ae8ecb1fb43b247df8fda1f7a3bec7ed0ef91dee428877a905321cc414482190e620823ebc8730fad210e44188429077220c41d480d910620323f4c8830fd1213644d884c903f226c40f484b914e212a42bc87b10c51de643d87788eeb22343ba45cb90be172a42ac8590b95214e42b85ca8fef21542e547f590a6172a1afc7f706bd1d563fa835e800b1d5400247658eca00123acc75900093a161c09396831f06940c74191834a0642070c1ab01c1064e0d281928f6316ac3d84e838ea24fda3f8c1b30fe11e760d9879c8edf0e043b74113870a044a1acc30d06b108b60d5822c8cb315d432c4e71870e3dea736c1af28b1399e0d6945681f706cc07d40f5836603d207cc1b301f10e8e1c083a281ef06cc07b417d835e05f20bdc1af02f506060d7818088170e1420541a1835a06820cec1ad03390e861c083a0874f0e041d344bb870e12ea25cc387097112de1c384b69ccb1d2c9c7439f87020e7a1ddc383077512f61c384bc897f0e1c25f4407870a101a207c385081d059e0d8816682c706c40b141cb836a072a204c385081110361c2840c8e4f1d3c39346d98ea21b620e6c1b503991b5e3a886d68dab1d4436a46d38ea21b4a368c7510da1067e0d6819e8e831d343a047258e9e1c92391c74f0e451c863a787209cc30c6ca0847f386be1fcc3e0c8830f811f6e13a87db04111fe61af85cb28321fe23f7c7ef06bd39661af87fb0ff1392e13a820b0fb74f7c3ed4e4988ee0ef2722c6071fb1390608082be9c7b3a7c28b8e888ebf1d7c00244b38e9e1d342594e33905221cc42248918e9e1d342af86f690d321a44484e2d9f363f2c2878fbc9c1f3c442a58f0a9bd71d443a680d91c72185c6834de78bb6174c2b34dd38ea61d3c06c8e330dbe375a6bac74f0e9a35d46858dd50dba374a6bac74f0e9a35d46e84dc38dce223c25847d18fa21b9c3f688949aeb38ac36f8e2c9a171b8c37080e299331d3c6d88dc30dba3702631c4171dfd318668f8c1900ee2c5241cc6dd1a491e6669086df1a991e1e0a883d50f0e1e62348c03f04aa01d441e46898d121a442fb47f184d203da1f6c15d02350fae1f585df07d91ec6249942e8f47126c2c285e88cc31d2c330479d8946) (ReplayFast.packedGroup 6 0xdc41b482050f8e1f344308869080610443d8862905ea349c36e8d20880702bc672875306e20da420184050a8a1b9417a8e7d1a45342620f8e349a0b20d443c4ce599ca3e9c7d180ae99cb180c7e64ca1842e53c264cc9bd137218844ca48398b520cdca23474f866e1cc22edc4c91c5d174e2d483370ff103669ff8730815f20e405785db0ba603643a78d050ac51d3e3a7874d06e20da417986fa991b17cc17986f881b303647964c638152029c6ef4c6181ca014a591c16f045a1db43d048a585d2392a201c4031b61226616d85350d8a1d46330860d90e2221206cc0d91c1e3c5430093c51e49036636d85db0ba6159c06c8f150db60dc41b482f919c9036678a87510e9a03643068e389123222c9c982090c4a1b9241ccf4d1e290e6e10a81ba815f02bc1cd88391f6a18047d7439b8ea61d34327822f0c9a11342f58d0900ce2244208839b1bbe53fc4528f0b103a061c3b3820b05d2342c6e9860f2a112246033874d0ea6193422685eb0c9e08bc68488911bbe53fc785881d0ece082c452889891231d343a9864d089a17ac327822f1a123cb405788910bfa318c2598f1c91231d4c1b8837b096608943a8874f1e3a3bc47908f15042a1c0c448489985d2342c44c48a5815e379a44cc74f1b62382436f8c98912335443068d548bcb22641ea439b815e12cc2f285db0736111241cc74d0bd61d4435a47c980460e4a3ccc4c907291ade03393a1274d038e7d18e5c815f02bc1b8837b09660892057cfa3015d03762f785ed276102be05785eb273a3e947cd40af8ea61d3432785eb273a12cc07180af0bd64e7410a86071e9502be2f5939d045e02bc35b87530e9a1934238844d0f32143c288850b1d3e018c01882070f921dfc05880dd1072036206ec0dd0ea21d3441c8d570c1a38b241cc337279e22bc3d7818e8f331d343a9864d0bd61d3c6a38d4b0f32187c69a84010dee351436e8e448f3312cc071c6071fa102be3a9874d0c9e1d3c3a987991aa21d446aa80e30bd61d34117939d1a921a8432684711d3e113405747998c06061e25981868d6f03747d18f970c063ef2057c0e30062018c3a8874f040e35543e4877f016202bc303860d066e16a412e8491114a19822f0c8570c4d101636d84b30e9e0dec1b88369081a01ac17c82290f32342c41c440381b2187c071437780da033a06ec3772932100c20280dd09660dec1b882250bde17b42ed8371013a4f5ca1f437781ba22441b8836906ee0be45f4837b06e212cc11485e5014203dc2ed81811e3a39dc10b8c60880703742f5840d000e12fa06ec8910bd61d4c3a8874d01ba1adc14a8be906ee513c11780631c963be21bbd49908e23a3206ec89106d20dc47d182f901ba174c0ce94990806100420885eb096617942f085db06f60ddc25f84b701fe0e7415f8be902c650fc2259485044a025c6508e89191a50ec5918f8d01ca35d471e8e989d1311c47444ca18ba60da40ce84b30bca0dec1bb8371014203e402b81d119423b947708edd1db63b441e28215110132861b4837105f23234a1d8f8d1e0a3c9428b8d74991b3284646812916b9037606e94989cfb187c68f454f80d610c420540dd8202048444884a90bde17b425987530e9e17942ed85d306f60dc41b482f5002201b40358403080a2fa4a27819f01ee50c40c080dd1cfa347c6928d2118ea15f42ce86dd066e153a7a8c03f10793d3630194990bca174c23d949b0c0a3d42682c677070634147a2c1b50bed3c2e259837b06ee0dc41b48fd3042a3d3273ecf45042a085c73e4c6398c63c2a7aac1a7061e01eca094de580460e5a684c74f0e9a34226a9c067278253fa684c6f70df2151417493c2896712cc78a4ac98ffa1f1a440c02327c91aee9da84ac89674e8c6a985db0ba637942598d091f6e1aec56493c50ac11aee3a8874d0d76354c44081c90c0a3d52684d3a31a1222041178f731ec20a547b14f618ea61d443a7874d0d6e17ac31e863b041a1044440822f00ce081c3e7881b1ec20fea7b9d3a31bca12cc5f44f6380ce392a684d3a306e20da468482f90e9e1d3433986f70a8a0ba46a98881045e3d8c033820b0f9e206c1ff8f61889a5262684d3a309663dcc68488810ea21d347b08d0503921aea7b0c6031ec134266a98d091591377e0338ddea74718047924deb80464e8a6f1c5f90bed377ea1983fa99cb374c306950a959333945644d0591021d4c3a6837b06d252b41234ac99592342c6f54ce58ea61d443a78d051a161b746ef8de30c2e3392682c74f1ba6542c30b8d050dbe338aa85c7510e9e38de71b86df1bb154263a7874d1b7237dc36f8df49f4b18043018fa49f971ff41ca4e5d86e20da4a848f9b1f9a181c72e8fcaaa130dc41b486010c063e947d38e5d85e612ca6a9ce5d1f46354c3018f3d05023d82a83c7630415224633b8890a8e306d49f54fa38ea61d34234864c9cbb52642348e5d1f451f463e8820a9cbb1d3c3a985f90c7610dc72e9470aa0b04dc0ce47cb8f960822a81d4730fed54062a584b0a9ff019c1fd54fd88021582773c05d1dcd53ee02f87da914b229443554f9889a0fe2a7bc87111593e367d38f8d078a3f32a7ac06b086e102aa79c829115953c602f8206a9df017c17887daa9db0b8436b40f581ee03d41368056a9d7046c0be54e98bae173c29d9438a9cf163c18b8180a9cb)) (q (ReplayFast.packedGroup 6 0x6b4aa540d78ae61b842a840d59cea017c344859f07e63c6405380d7040e1f3c3e3883510c218a43708f291c860dd40d1836f06f20d9c38085730dfa154433786770ce6212c78f8f0f1e461fd42628507095900ee0d786891e32390c0d1836f06f206c4a3d8e750452017c60e8b7f1a6e347c03985750b3e0ca4182803b1e12051c36d8e2f0aa23a2c427884d01aa035c3d28e590fee05240b6414786de17743928f290dc234e201dce430346318c0c887a90f5a524c9e5876d02da00ec24280cd0fea081c0a387c701c2218412e862680770fec6ef8815103a093c43087650c4e00ec24880e085af0b5caa04c7d9c9e0f447894c7585a61e025ffc2371bbd263603494ad089a552c6ef4689931a1a2439a8b699e461804789498daa8e1a260d68f291e322634344862106de0de45b486e1044a31f25b4c1ad1e322634344862106de0de41128c74931b06b479485dd06de1c943448bff1c8632ec65385750dc60c14662898d05de2da2644cf0f0a963c225b4c1ad03662c4412e81b116da068c1af8e19161f041c0b6498d836206b45b682cd05b6325caa28cc2819b08bc0d981ad089a0332344c3790bce06b42ee836f0d121c94794866b194a32e43708cbe8d13551c5878bff035a06bc1b785dd03623224a9b8b691316263465f86890e4d322639a81ad0bc60dd438086fd0cde1b5478f8cbd0c8a19f46574b0f97fe2c3c2f383790cd63222066c0cd2a9932262ee836f035a32fc393898d131606c45b481af0d131a2408f81071d452c3e38086fb089a06b42f1837503661cd479186fd0cde3bd436a8b0f1d16033432382431de6550c1508c94961f3c7c0d68b0f197a191c33e8c88997b06b433e8cbc961f06cc0d680ab0cfa2c3aaa5c22f018d2ffe0d781ad17fe552c602554d81563a2aaa5c5dd06de1c9c0d781ad126206c459d892f0d122fec08f810b1d452ffe0d681af17fe2fcc2f183750e021b8479486fb0e6a1bf4791866f0daa3c7c60186c11e255526a39870caa8f0dbc2ee8f9c8e9f16a43a7487f90fe1b1aaa2c5e306ea1acc36b554386ea0d9c15e5541807a0964a9fd43102a154f63f7953b9f9e0aa2a9cc85310861472a9bc5e706f219aaa9ac76d0ea954ce7848e7508363c62088c11102c554c6010810d072d505e2c4943ea5b73edc8b784cb25b53ede26484cd22c53d6610981ba9da754947db4ea780c6505a5fac1a703560694573804b17e900de01b80351d4e03f47694e638a76059a72acf591cc6076472a4f5983ae07847ac552f9ede0a047a4552d80ae03e2a95c26901f513ae27584f106d154a6217840caa4f0ae47a55525877612541de55238cda378aa90c31d04be088aa8fc6730dfd54762068493081d546e33787110df93cb600c8f2caa3320c425784c10239545e11389d2aa2b0e5440093b32a1d544e2da8740aa230f6ca12550f899612ba447c54b095e223c372550d835a06c409d550b8c06182c7ad54c7a98e39d29d7c513275d3e960018fa4aa13144414f93aea98f017474554ad836606b4064549b836606b423580c8a9330744028548583ae2202a27d43d00b6018c745805f1cea06cc0d7836f06f2513c1128437013151f678183c71c9d513e0d981ad035e027c20080c8a88f19ac3285445835a06c4080813aa87b019c784543b82da063ca49879aa8670534a18c7931bc1507e3a98170a82716a419b819085f30dbc1b382f8a7cb0c4c38553d9864e0d7a9ebc3d1078a396a7d3c4991f4d417682e9065078a4182115c5890305089e113836d04553be601884511df21d6a3bec4190ef94f16005826d04c2032a9e0c25d092219823c1c2db0a6a053c3c180e0a76b029c1998192a747104c20a8852a7430b74a22539d8b6a06829c7c53707754cc625693b507293f4e9f894c70cd53f46238840a85670acc0e74fcd8a2212b27e2c4a301f13ef616f81cc9f6f0fc41dd4fb5869616d40cf4faf8b0e1c927d3c263017a03da7d2c4c91db93e8e2d686f50e813e7637d86ff0cde1c9a7cdc3450e813e5e3268f8d8caa3dce132866a9ec70b7c15d4f618a96518a7a6c59303053d2e12181ce9e7b4cc41e393249e5b0f1c1c94f2585ca07ea790c54b1e153c762d584be9e2b157c76147f38fe60792785c3ff27b212c2782c2e129da1b643588de29df3205ca334ef18b663b962da86549dc3099c18a82fc9dbb3b441cb4edb80c61d92768d3b5095d3a7e0d981ad018d3a6639a86b49d1b193c32a938f03953a262af840c9cfb105ca7f4e77867a39762d7819c8e87008c3a14e45863650fa71ec64d017a193a717c06d081938b617086d89aa318846a84e0f8202379e33a84ba9ba70b9436c41e78f8a396414c81e69b63041c294814c9aeb0c94164942a9aaf04d40b14d5585aa19f43614d5184ae197a691c42f0815342e18e86390e4933962a082e702cd2fa629f813c8f6315040b147a382e6045a3a9d46902991d362a086d88bd3057c1f280528967157c33b840d000e12f2202c4410745100e2c2858b097902be057947c86ff02bc3d1437b815e507a1b8c0af28790da605785e885fb02bc1bf42fb85e245320c3c2fb06c20bf2071c15918c102be05781870db6038a0c3cbe9015e3e8c25981871f3a180c7e24187815e3e8c259837b06e208941b48215030e180c79e43698ea61d34327822f015e52642388fa319ca) (q (ReplayFast.packedGroup 6 0x17bc2f685eb0b9e1cf435e8f050d69523616f8162a8f312eca3c84bea8f705d408e5125836206bc08b50eb84c603e2873d0e721d609fc89254798b06140aa25c2150411448688e82218c06448210fc221043e0bf2873c2810516439aa1ec60322054f56401883527a9501615c8cbca7cb008441b880527ab12b41d7839487bf0f7c1dc539d8b06162c2064fcf8a721b427d1c06b08ba10ac2054f598bde17b40084f558b060da2791c8050a010716a4681c5040d1406a47839489ff14042eb84fe9df313248834e9988223792721c43506d138e62b2803a9c6f10dc2ff4ddb84ca091a6ecd4f50bfd051e2a281469baf11a41de4dc788220efca3541e78596079a2e9c7450ba536c63a2940495db14bc5764229835608a216bc1ab05ad1df6030877c9aeb019477c4839834a20e26aec57f1ea91e1e0d48786911b1d244464b17864a2c5a587c2cb161d355e1808d748d2314cc348487b862621ea2b5c25d0ad534e600d8f589a430b4c6d848598e8e2162685c2e5163507de2c093e4822314ec08841f583ee0dcc0fa4cc3820212fa65fc2df1aad32f633993d4997719cc74c47898b021e223fdc5810ff532e6036949a995f0d2ca894ca586964e7264ac53d1ba51d36173874c880b17ec20247b185ce1ec2644c33f1f45318e2c88d0a987b14fca704c3980320f441ca4c19893203da59cc3831e891ea61b28373057515ae24880df0d2e1ea22b4c56b0b9a15a2598c23b039d2cb615c81ce96570dac1b6938c96531c8c2eb86d8964f161c3914b2584be091a58dc5390db11bc618c86f10e452c660d482d328552c5e18082c90ea92c56130834128952c3e19a852902521aac0df814f05563f3c3c74aed8212054426b8ae9a8161e42426d497029d1f1e31585f68e0f12443d446638b021c3a262c83b09ad08a612e84910cc506361508a0e807700ec0398b6881ab01ac20640cd8c621932039c7352a3d00ee794803b0baa0d9c3e38ae9031a03340398b0f045101ce0c68f290bc617541ba836f0bba0d9c3918f1f00e63c8c3a086d51e261b0471b8e38819b06cc0d6800b1312280c47180c715d901ce34f8f1f06de1774391818d1e521f1c72185e306ea13140668073049e1b6406a81ad034606c46518bb11bb637746ec83370b521c1c9e782db280103360d681b30e523bd41788ca30dce2c9c0538893019a3a2c40d8dc708e23c24a1e83fe898b03546ae418d909a3ca426287c715d200ec2ea8367031a2c3ea91874095d32ba406a89f095db029c7454ae9836606b400481b51de6031c11b8e8a931b19d425f47c78f8e08a4426486188e2103a3e3c22f1e5200ec2ea837906ce1ca43a087c71d16091c03181b51dea0bc43e884c52a46213678f8ef505023bba3e3c2431de61814789422980e606b4794803b0c3a06c433c818d1dea0bc46518bb11bba08a419b85a91bae12443d4864f10d608bca498191031e018c0928e4a8f53097432f4229835e30f401d861d0452348431986351bb637042c0831300ee1a22114c1af187a00ec30e8229061e01d43188ddb0b021a263878e2702dd13161ba836f06f20d9c1c283871911063677a8f29031a00ec26287a90f8e1a2477747c785e217e41c2807106de0de411189cb0bed1ea601d8e751dde1a243abc06b086e1032344c37506de0de41b38f090a963c3c0bf827f1d45131679482f100e600ec1ba836f06f20d9c11484c51cea10dc784854b1e1e05fc283cea304fe3bba262c1af031a00ec2fc8075127e25042fb4229841a06cc0d7809f1cea01e403a8c38831b00ec0d7837503660dbc1bc83670cda19c477a8f0f0a963c240c6820d098a027c11444c5886e08a673a82131ddd06360d682f11e4600ec0d8818d081a10dc73a94ef052a0a8c09f8ecc831b06b40d8800700b61f6c14a82a302723b32039c36f0bba3ca40d9818d04521c8c2628ef5036608a401d861d035a06bc1ba836f06f20d9c0d882f116022c5456e8aed165a167c31c86330aea0cdc083830b00e62ca4751943b02da12240bf81250f423c3ca7d88210a96108a0c6c18d1e51131610681af1e5200ec1ba81b306de17741bc836704521c8c77782131cea027c21b8f090a963c3c0bf8ea304fe3bd2039cb250dc62cc201dcf1900e60dbc1bc8225007508a611486e10dba2cb2114cb2b0dc62ce20c6c1b3164e03561788ef4814b212c3cd403b814a01c401d81af0d1206cc0d88ad9162a2c6c57483290b3e15d4182816f0f36524c0c781271631029601d8f1903660dbc2f385dd06f239d41148217014a1124a998b16814b06bc01d837906de08a478c8e75042e06cc58a8b1b014a1b6c57483050aea1a242cf81b115b20fcc2a8884f0f4a2c3a052c1b306de17743928f290dc22c7201dcf19036606c401d80a51e12051c03580d51cea393c20f8efd031a3c4c3018f02828f104420640d580d601b473a80d31d15029620881b3035e0dbc1bc83f328f254ca01dcf19007601ce10a8eee807706b434481b30bce177401d80731e121124631898d1d1501ce1bc836f044a06bc34481471cea017c26280d5041230643e780730a0e3a2c0528760898b051c73a84c50a0f01b423894ac898b06bc611807300be3a2c05380a502931d8ca784147836606bc035809681ab1a242cf832907e63c6473a805f01aa3a2c0c887a9109a035c3ab806d0366) (ReplayFast.packedGroup 6 0xa2c8dc407f9d4a00d4058807f29e2006c02f92630ec21ee43e78d3903a2076492d85fd0bf64c14a6b935080ff3a9401a807f01fe4e5402f82130ef2180c9a585f926991de6011875b0ef21d843dc8765100a55ac20f90d8a72b3a9401a80b1297e431286cd53101013a961408ea50c064172866c5fd0bf24332752c603006a3a94011805f2ab61e2c011805f04ee4e52752cea501fe02c430193a89d4b0ed4752807f806a0ed401190d900be556c3dc860300fd43661da80b121b14e168aa80fd23a94d8e2d9819ca0bb49cc796c5fd25453a9630193870bfa4d8a3c5d2a30bf24a8203fc023000a1ff43ad877907120ea49c385f9270a107c10d946b1e5a01fc75283bf0f164172ab5c023000a1ff43ad8779083e086ca358f2d00fe3a941df878b1fed559e1da8ebea1b3180c86c54f1a17217f486254d7839608bc65043b5876a3e8aa5fc5f90c06430402f92c92696007400287610f664e541688d38a95b0a2c9a853e589964cc61d8876527c93f362648fcc9a13456c2fc9158876b3424abd43b1876a0ec4998546580c64372a2cc2431d194f56028879d00ad48a626584c92381489e26584c92375437600394a50eca104441b94bf081934260588d092197006c3019096a0ff51bc4514d098c0602c468480fd20fe475c84b805f2ab541fe301860b0f9e1ee49289097042634e475594f09a13180c303860b016251946849251254a425c15c821300be3baa684c0b1106a180c684907f00be1d84aad83b5245251648a1507fa0fe437484684cd1f99342630185fd0bf2432c02f87612ab60ed48a192271a12482a865c60320fe432c26593d4a8cb1f3c3dc93a9042653c469c822f03a209fc0e5917aa75309fc83f539590ca1ee4301860b0eca001440287770436107c0dd86270f923cb403f82591cca07a43e28876a6d713249ea534389964f928dcc60323113e8e30192629d7f180c9a14ebd8c0646ea75dc5eb0d921ad2753c0172ae938de13f8ffc8f1707440688054816355ec058878b01fe376630192968f17180c3c59262905f08543dc87cf100f3aec9d2478b84fe55fa21ac0630ec1038e3e78ea68163180c0718435016217f4951828b247902c605895848eff17e49b444358c0652b2071c603086a0ea4ac4885701c619e471b40e38c1610c405884a926d64c2c23880e304863d3c9d4826d2b2910d621a867927ea376471b844d01aa16ac8eb80d50a8a00c40588511096220bc9ca83b7077e001c9398f1307423e8c9ce84ed06d110d695180b10bfa49ca058c3a9086a02c406a877f00421514a87883700623b6a3bfc78b0efe180c8b580fd23d11dfe3c580070162102c22680d50a8a0ea421a851100621dfc403478b8f160ea421a84cb004600c476d93e48f171e2c71ac6030261226e08281028f17008c05880d5075210d42888545006212c476d88368d770734a6b81ca8aa303f48a444c781fa456a0c4c6bb1bc902c620883a9086a00c444d83bf07860f1c1e083c50c160eb41d78e350efe04c401184111c6a10dc1f992630f1646e475f8ebd22f6085403187650eb61d64a308837272602c42568189098e1fd4425855105e208223c5cf132042018c3c542af855e073a3c5c0070eca518441b8545095a103c260846d1c86057c0298091023d1dfe1e2923c81631dfc3c580b0913710441d48435006255ec011806328d504c6a5691d6816302c477181309003456407e91d8886b562442b84352b1612a42158437000e11c4071840f2ae2001c2078545004612a420886070c06559ca3283c70f9220049d984b10a22226ca56c0fd22ad226e44d922aa8cb41a444dd56d11353b762648edc886b562421588572b16001c238840f0a8a10d297ac3c5206d10d630386032af24b2497995271e9655b48f4829525ea1444a3240e3885610d421b800708e2103ca56939b2ae23dcc721956b0aca193407186eb0a6e14f434e55958396073c16e81faa56b4b240ed92b4ab13562442b559380a601441df81d11101564610a8611ab2222043e486110bc15646309860f274a1ede3db8626ab1f0ae40e6558d8aae0da2ac5c00710ae38dc7e85589800e3f42ac3c603264955ae200956a912b1f7c44a55858c0649ca9c0c6032701560e3019142ab03180c8eb557f8c06455aabec603204155ee301923caaf3182c30192baaaef180c81b5571800e55c2ab5c0072ad517862f087feaad70394ab585af019155d60139573a7324f1aab8c5af0b5a033c0648f731c7955be13182fcaad7001cab5556d8bf23e3639a8f8d27a538de2188e369bb3153c6ec54299872009ca14556b81ca4e6c0649569868e0672ab3c4cb1db955962388edd800e103c205854508223b72ab1c47129e920ce01a88331f99530ea6187feaac309a4112416182c2058c29f8054aabf110c1b454e58b56539277fc80310363bfc3e4555d835e06cc04b555b806a1d8242bd43d21f9174e0d285d28f6f215c3db5559887603c404d5557888605d404e5555878e51aa403c4b1100e0edaaa9c2b52aa309040e7554f86320bca721c42b1c85553623383bcaa830ce4aa0554b86c20db41b582bf03f60732aa2c5eb2a89551e1f083baaa8b4e3c25d5543a7c20bccaa0c33b039d54de1a28654aa671cd437b41ef83de0732a8fc5eb0c9a18ac37b5513868e1952a7dc3ab21e553862d7819aa937))))) (q (q (q (ReplayFast.packedGroup 6 0x118c0338021082e5132a61c3d1004e51aa231c2af2472375c157846288870abc221923aa95f10ecaaf549b9dfe20ba9cfc215040d39f673e939f297946e687c846b24bd0abe22191b92aea0a2c15751b985020aba898ce4922013bfe20b8efea25f3aa41af511988ea0ef276ec605252d22963029262855f0abc88c913101fe46e4a4d8edd295e229489754af855e569c8dc4edd9dba09fc890549bab4e34228dcc44324c609fc3e45131855e110c090929702064a6c08285f92b4e52fa88cc07f2b5a569c9404edd8046105ca6942afab323b746eb82af23713b76221807f24ba49fc07f8ec184fe4542221c443293517fe302923c88873b740338ec1006617fc898844300fe0a0497e8e49223144c6898949b8886519691e92df8c0a48c2898cedd00ca00b4760c44300fe008c3b285ff09923c8ca57860505024bf22ffc4431d8217e430892a288873b7403384430bfe01fcad4510f8b0e158a2ffc02d0bfe443c26492df0032110c7608edd247a404c30092432a8e44c42578831102e3f1a9b8c22f0ca144c677785450a964444922510f88864e5476045ff8886118e03f923688873b7403384a90242040c88785ff26e20a041de8edd2262009c0168ec1202e3bd487c846308ea0e4420c90912a8e110c1b4537180fe4dc492e53738426424a9b8c281221d44c6011807f0eca3c8c140925ca21f3b74033910f26e22294760510fa6e217fc011802d25bd17fe76e80670bfd110e00380e502ea110c04c45ffab62132476085ff114b17e4ad245ff804600b43ac87751d821304452910f2b62132476e85ff0f164374a69820d042606dc208838b0c0217e400392af2136555c04d80d1008e44c481253718bfe01fcad65131aa8e5564a4d8368a12b530c1cb4ec19d82008c2ff923e9d83425476085ff225f39248824ec1a12a3b74032802d22621d9479184c90eb21dd42ff80070f1648fc78c86052972494c208841907163b0484c820d036e026c04e80d102ea011c8979022a263425476e8065005a44c496fc7651e4544c62ff84c909963422897d54701e20da4895c473077942562ff807f25053b7676e9095004644a66eb9238a22317ac39a951f0dee11cc230871706d1425676e90951bae44a47249110a2533b7484a8dd71c9217fc897911f0bf20a0489850959dba4254a3285ff099246e2890d2670bf24992887c1b1035e047a84acdd71dbb17fc03f90951dba008c00e92df25c6429c2fc958a9dbb425476e807f24f93b76ad885ff225217e48958edd224256c42ff91290bf244ac76e807f0502443a894c07f2aca44a284ad09500fe008c91b50958bfe01fc84a937125be4cbc2fc828126e5425684a95b18bfe01fc26495ada50617e494255a9a1ee392491b53f5842a201a890c471224144ae03f95652255038e3b080e28bc317841cb48a582424fd22ffc8a50bfe48ca452c8a52b4e56a42ff95ab9bae497aad4c5ff2b4701fc92e55a18c0a4bf29d6c70b1c4e1fea452c5ff24c5184630292548bff568c30e83892b4217fc30884172b5256ac00c90130c0a48c40338eef07e612a409085eb0c02490caa38e492b5a0ff47bd8819275a0ef4a92847303360da4ad892450e6a32f43898e8d052a1be411788a4ab631b6c1788569030e09d4ad7c12b194556b62f585450a96491439a8e8d0dfe1bdc120954eab57184420b94d31c9243daad4d5a12b4e1842ad1d5a10c22105cad155a7882e5642ad1c07f2b2248daad0c611082e568491e802329a6568aad2ce49220d568e7249102ab4301fc94054d380ca534aacfc605249956761238650ab370d04123558da50218149255465805a3b6c791510f88e2443a84ac02d28c9051e0038803106a37940a384ae90af085486e4611ab32215c91c82af80fe49f400386010c0a4a4c92682150c22437420f90ff212a11dc1218f4f01964e6c157826d03f54376011802d00c600143ad87b32726201a42bc07f10ae375c91b48579bae215a75dc02d1db5215eace854500fe3c0c011861d071217fc25480070c0256449438411081616ac22e847110ae018c01690dd2b3613049448ebb2b195676003840d08225642acdc06305e222443ad5599a51a01fcacbcdd725013aee2eb86c91d761594375869c88d711ac1de55959de20672ac1d583229956262b186feab0703f48e65579867a06723bcc77924c1176e28885daaaeb498407f914c80ff180c03f9262aae348ec08091c89f1b4f4c7c6866927e101fe03f957aaadb208442a556b8c064942ab3d1cb01fa452aa98d29b0202476a82ed14b01fe493a03fc2810c064174301807f247953c6178820a80ff09fc03f53858c064a32998d1bd2a4e45ea89ad13501fe4e1203fc60300fd0eb68a980ff251501fe3e4860300460eb4265933100fe4a32998c06726610eb61d68e34a9af454c07e91d2875b008c03f83ad0c061e2c264883300ce4a321d6c03500fe180c9468067075952fe94c80ff22b14ea691f93958bf2490289ad385020244d29a8c83b09a946e694785f925211f268ab80ff252d0fee1e2946a875b008c3b28805103a105c1fd83ad0f91436685285fb21593a962fe9234876b180c95040b1a46a17ec91f407faaf601fc05883b50ef304048e643b5876a3afc058c07f076a02c408080ff04fe560a058c27f0c06488407e91b080ff01fc752956701fe) (ReplayFast.packedGroup 6 0x3b44a5e533f80420374007800d1c1a4ce61409284a11b50749e741318d5a1a9c0988274a11719b4157c869055e1b9282ec2a3275d225623880ce8f93422c1e2908c804312a4010450189924172010c02100061f24724850121f11f2601192328a031f2475d88050a02003c006926324ce1804a9192688f93051c932420589460fc2010c0030f920ef42348205004247ec97f86bb267e180499c402180420ef4a61846908ee556488f4205a4c60ef422680dd001e0034300820527d649a23e4c0032b050816890926a826322543734003a8ae04c400182050c021f22a1ac2dd0579342634d8695273a342297cc05700a609b40f941318262000ca1480031bae0a0401192f9001a037400785f7004650d43378e4928c64a5487f82f1005a018ca5a94b0a8c7144c151947f28bf180495354358502180495152f981ba4abca1a92b31c92442401680631bae4be49495435801e0034a1a41318262515e001827f285352cc921522d8dee1bf419f82f29137132c010840b081e10442a2889a9c7f1c4434d4b1f8bc63b4a44dcb1f2a1d070e0e192510c124a920e1c6051c7d04c600181310c0240fa001c1c30242226c00150d589f61a6a77cc05f21a9000e0018ef925360a0491d4ef98006051ca5f800f001a548a231c03308c5000e77c80230006375c00680dd001e17dc336922d001a037400785f70ce649141de844d1ec248e2916c4c924813be60e18dd7245a003406e800f0bee19b43399429005a392488590ff1df24172a29d29100ca441aa14d4530eca50a4958505da0ba0ef2a29d2f90eca4a44a14c4c91e454be62a592218eca4882916c06700c6519c1de5221903a3f1a90ec41904261ada280c4c90a01154603382f1296d070e0e18023004215428dcc54b05e24f0a3efc8410a3d070e00680dd001e17dc33687df038544d614092b08fbf09fc14084c683870374007800d038617dc3369135050654c20e1c1c307760efc1de80dd001e00342fb86730cda11a407e838909fe15a407e91b9243a1f7c1419290a43b03f48a984c70a9613240c3945ea373457c14192b0a243152c03394572a1d1f7e265854b2a29070e8dc81c30c0a48820e1d12123720374007800d0bee19b46eb81c28ec700bc17880630ec5070e302922d0262530c0e182832439070e3b387df00ce0bc43b282750386082a71cc3670bba0dbc17b8e389f970efc7e551b981ba003c00685f70cda4374ab3828324a9437635d91c8a0bb152c22694629a1314e427d47b78f6e06ea42bd4530d851aee07e94d2838b0ae408141479bae1aec0a3925f2976071492343f9854620021d6c29f05464c620a3c14704fe1aea0a3c147075a491c0a386bb004608540e280e323710eb60a395830d7652ec42b91b8828f051c1fc8dd707590fe60a386bb038a52ec82e4205a53a03fc8ae4147828e18241fc949b1bae08121fcc00d01ba003c2fb81470cde0fe46eb860125190fe635d83f929764962263c4c723b5051e0a390dd2852051c68490dd9bae4a4a684c00d01ba003c2fb83f9256619bca4d4205a5f24a420a3c6bb001a037400785f70cda051c0e28dd72ae9051e35d8215001a037400785f70cda19cca4d95751a12051c3dc87cf274a0a040e892b124aa072c178822f0409342600680dd001e17dc33684c924aa11ac6848ef921ba476aabac2812521526e35d841700ce526c1c884c924a90fe62a583f8a977019ca4d546788ee43fa071c06301c550a635d81c5842a008c20b8067038a52e297cc2810d750fe620b86bb00460ef422683f9102a1ff4a4783929a1303f468452e5a8de22c281fd1dd01fa457235dcdd70d753dee178903e9c7f180492b4db9803250a235dc6bb1c7e154235dc5ff25ca0374007800d2472105c91894bb1c9243dc032802d072252e4264838f0d76229c97c46bba46612a49228569030e152c17894671ef61aec6dc8129009e2ec2a5dd01300ce0064a5d5565a79e064caafc771116155660178edaa8cf152c1789466a9f3182499f546784ea1f7440d94f907794be69f585f70cde4be22a8c551239138fe97283bd089a11dc91c84171c7e1ffc40b946721ed555e34c86950e2613eaa8fc2f124b1535e1a282baa5cb48ec07f92e522914efe23b82430ca1342668493bf0779534ea698b2d1a120ef42d994e2a5cb375c972544d8c024a4a972c0212472105c033944ca243003406e800f27d520068ee829f24ad0abe380869a81bb01fc06e8801055e03f48a842af80fe0abc06e91d0900301fc06e880104fe4972400c07f01ba48da3bcc28325c9037615780dd2b061de406e88010516448273ec28b24cd1de606e95ab00ce03741578779082e132c1c84d09877a534c0628b2c81c700bc0714801a46603760038e7d100203742a894d705023422a6bce7d1002001c06e91571cfa20042a882af29ad20061578e7d2a3e555c40085f90502476aaabc2af1cfa04c4a8f82af1cfa535eac884171bae535aa8fc2af239139f613f82831cf94e562f586b89cfb547c2658021272a48fc89483bd089a39f2a8fc2af2ae107be15681eea77f547c59647638ec64efaa69c2b929a60eeaa8fc2b90776119ca7194d3839a30f409f54c38042132c79153a98c0a4622231c29f296d110e00c94c2855f118c22180ff055e4522231c2af00fe48dc23182af27520a0c157923288c7)) (q (ReplayFast.packedGroup 6 0x1a43be8317160207f457f80c3160e0c7c588806d0c4a2bec0be8b0b0b1e16245848eb7161a12ac1fa8fa895f706940d58b0103fa2bfc1ad8357020a054c08a885f16122bec3408359036e2c0e44e87e305251df62e385c306b60d5c0d581a502f6060408281150b2616545848b05162218943408359113a1f8c41d829309ae06dc1c58afb009e2c0a0e2c08900d206a40d581a5038a2b5457e831b1cc21df458241c5811201a407481c512cf0c6c11141c5811203ac0368069035206945ac804b038a07fe2c9817d088e04541d241c5834a0224036806918f239cc783841908363bec3b78f168113069414a95d701124f8402581c502a604540ff805b0106259c63b8c7b18ce0e8463c838b1cfe3a5c76b8f390036571a633c49f2b720db407b49679dda084c7348e6f0372571a0ffc0892bae4f8402481c5021e06944ba81ff2ba6259a0ffc1a50112575c9f081c5021e25d402480112ba625920e2d5d727c2012c024808905be0694aee8071010603bc0488371038a07fc1b0943f0bae058c099820103fa25d64b4896b002108064b98975002107fe11782df06e217241ae81a3034a0a5417e831f040207fc0fe897312ea327464d8c6b18de329a100c2df034a25a44b58011026656c20e2d3e12bba024407780832bae012c04482df034a25bc1b0831f038a25a44b58c730022091c09983bb022231ec1d095df1c823ab20e2d3e12bba575c04180ef12de05e418f836105be0dc4048804b0092069463381c5040232024b7c2df03460694a1f82fd0bae0d040b1896f12da3b12633d5d727c20124aee809101de020c038804b0b920d740d2829506c20c7c0bc81c512de32146418c6712da322c637c011036e501c0998e8f1d9e0e34ae341c585be091c0da81c50a76058c0998f5900220e8c1c384fa838b0eec0d283a12bbe39047568cb1130631bca8a8133038a06dc7a093bb1e9139060da82df070e3904a8a84b52b8a17daaefc69d0f6204cc7ac95150be21a6a720c4b9096e19d472055dd82f605f41b685d901ed4f860d581a527c256fc58055d9836e3d029f0c089034a06ac57e81fd15fe2c54ae98afa8113575c16f81ab034a083418d8e612bb222ec45e8b050efa02249f085d702ea576e7628162a7c306ac0d288bd117650fc08780108efb06ac0d2817b1cda06040828115161a16545848b110efa4f84580477d8d02171c2e183570b7e06ac370870b112e2274425883b09ae0e2c739877d01ad575e0d481ab034a2b54aeb95d98636023cae785d90301575e0d281a916b256fc5ae81fd16b62c54aeacb572ba706dc77655d1862e0bcaae7c08f0fe1539e0bd94e7023556e604895b8ab930394ae455cd868616bc723819cab97014416e93f6ab930d0c7238198ab8f00b40964cab87164c22636cc7718da570465555b183960aea7e0c5cf03393e1625295b09d8b04cc0084eb785be05f42eb858902c604cc25c4ead9d5a3df475b84cf1f813ab67628ead099a3e12762c4c909963b12ae2c07f01ba3dd2ae1c54129d957060db924ca7ef0c6c17e826727ed56fe18b93e0a7ef09a4028412da7ee04b25b5c1a9034a2daaad5c4e12b5556f64388796aa371c44a8d86f90b5a160c2b142b384820aca98bc1170236163c0c0530d8b0616b41b45309a4f649c42a5926ea49b491491d854b247145e692792590a964932200c5850802159a7c1cf8326124c3426691769f074c5c7c19178a62f133c2659316ab77031c9b1d3630195218e33e8862ab6f0c04adb47eb8fd622c2adcc593030156de16887eeab6b16cc05d819aab671f6445855b184e203daad5c671097956a61a0826505f9569e29e86d0ab4b32ec7168cbcab330c7ca1f559780c210641fe55918d9e150409e813b2b170d0c15e5583aa3a516c20755678a820b9c36b55598436273aa98c431074554560da8010aa1f1814a8741c7853e00cc0e3550f8c16565a6d8c5a31b612bb62bd8aec84531d2c114477d803a1df241cc74510714dae0da8e0c90f70e149f547bd8e8e21ea3bfc5fd0efd071e03187590f7a08dc0e381b701c504be9b5812ea9a70e0c9cb4fe59fc218147f254b7846e392aa5ad0450c0a418a887d10f0df13f4e1378fd2a93b19bc2fc8b38a9370c5417954678e221bdaa31d2e10c024b9aa2bc44d080d4dae0a1811aa6870e0c008533f836a0e14a4e5121890e220a010c0211c6a4cfa768c603254938d630186072549008606e800f001a4fac010489ba5120ec630192a68043008430183b1254d12c63b0882e8043008494483b18762008c01092370c06008c91e43b180420ec41d9cfa324b90ec61d88e3509620ecc13f923887674d0c033912107661d921d8ce350962132c00393431136180c1d88edb08e2440a71ac4b1004209fc91b423f856a08fc0e7412d834a06a409646b78a963b42258d33f096238d22edc2150d6d12c699f84b1006a0374007800d000e181c2fb92690cda499c7e685db106e104475d876521f2019c7e8925e89630bc499f860301ba003c00686070bee12c430584c926d620cc3ee806304ea0a549288f4b220512c6258866d254912c63058511000e4954a2b88352ab612c403180670a8a441c4309290a8af1f3c3ee8275052a073c7a5822f220e018c105533f80424cfc91b46b78a96105c35b533f8042497499f941da50e4ebe30092809da3) (q (ReplayFast.packedGroup 6 0x69c0d581a5007202240bd8ae717ea01247c28bed180218643be8bf918323e9c1348bf117de1efc3e1c7c110de39923dfc35d06b607a40f58237042639a23bec619034a069c2e485c71cca21d43f683d508130eac5fe410f8b920d741a885bf0cc203c6a7b8730811302140878089068604d42d981a08113021404181a703560694573893117ea24bc02480f101de2fb404486190c3630040d1cc030cd615047824089834e020c0d2808503562b9c0248bed01de2fd404480390346069c0d28bed0b92171c1ae835b03d21f0c3f683af07a9068e0de959b03822fc2087c10f0113069c0d28083010a02245fe410f877a021404181a7034a05ec5fa810f17f105ee0428089868604d40cc4085810606a40d381a516760d0c0448199010602240d381a9034a2cec1a188f103562b4c4798137002205ec59f8269010a217a0bdc1a9034e020c0d28b3b011206ac569817b0946068c7c280f704c62d040fe8b451cce16d420441a3834e06a40d5808315a623c447981a5167604dc04480110686021c035819f169216bc2d98b5116960fd4783417b8352069c04188f111e6069459d813701122d3c00881ab15a62d1c02b826d162a2d040fe8b451cce17442d785b301ee2d445a583b9010e01ac1d58b4907ea3e3a044c1a70352020c47881ab15a6069459d88f30166391c044410f87563c02044c1a70352020c0d28b3b068606740d381a9034a2cec0d58ad3017602e4772408381120d0c041810f02f6001c09b819d033217342d9818106d60aec0d180510392032a0d1c08902f60d0c09b819d0b6616d40cc80b90ca905ee08780830112170c1ae835b06ae06a40d58039034605ec0de81b510960c5c18f88c511c623dc45a8ad915ba1df456b8ae5160202fc0db95cd03ca2b8c3df86e12a9123de462884b062e240a471c8c510960c5c0bd81a3021e02240d481ab039223dc3be48c590960c5c1b681a3021e020c0448343035206ac4718b151189238e087808327a905ee087808302f6238c0d1810f011206a40d58317120622d4459877d017e0042481c1a3021e02240d480b911ef02cc34e48e38346043c0418089068606a40d5884b06da0c5cacd88c58efa217e07b85d1033d212e087808302f74c5c0bd469d8ca61a7442580108efb2b6c56c81fd15b9068e087808301120d0c0d1831b27ee0dcc111442183d20ab63e28888821f022404182ad06860b7c09a8173021e06ac0cc819d0b9a16bc2da817d0302045418d8317063e12e437d82bb08424cfc05f885f0022230447195c1118910860448343026a5652156c13505be0d0c0248199022702e4ad8408381120d0c04182df026a05cc08980e5033105ce0da82ba822702240418135068606740448083021e04d416f8343034606ac2e785af0b66523408a8173033212e417e93972736236c9e288df11c6097c25588c12bb22312087c1350686043c7e08cbe810702241a181a90356020c0728069116a01444598011026e06742d9885f2735020e04483430352068c210808f010603bc04895bf055a0bf418f8199033e04dc7ac85af0b66194c08988f72b92545447e959b0ef923de0d48913124223fc49489170c8618941fa8fb0855b022421095bf0106023c07783430352066409b82ad2b36194c34e95c9109723f43bec1fd12011a7647f81fd1205194e484890b0021108604483430352068c0d595cb00a22b6416e8b1515b607f456e83711f6a067c13784098b66194a1d0c3412add07fe24f8446838b09a4111416387163df2044c1ab034a02240e2816303fe0e8420480e5018e2bf4117825f063625ba204c1c502c607fc1d082df034a05ec0be831b0bae25a44b595da87430694087897508420c6c134808f044507fe0b18089035206ac0d28ad516b2023c074896682c7071404481a9035606940b180e515aa031c21082df0266043c42f816082c70714044840905be058c0be8181021e054c08a842101d6012c1d081ff267e0d8415d4421835606942104163881207142c7859302c6043c0bb83a10ef9058e2c9858f0bae102416f81c5035606940b181330742108645d88bd00210e860d2804b07422c24210854d071625ec4be80108a9b260c4c08010884325dc4bc80108813071404481a90356069456a80e92b7e2d740fe8b5b06823e9c34e84210b1e164c5b1840916bd10860e281a5035256fc5ae81fd16b623dc47a817d2762217caea4409834a06a418f8b6d0d0223dc47a85c70b8618941ac8897113a227c425883b104210240be8011020a135401084d6881310440d281a9063e2db45b085c90b8616fc0bb858908122d9c1fa86e11d6a153426584208d3b06940d48b6103562b540d195b91cda060417e8b5f08122d9c2c7859505c20fd434e8b6b1f65071604481a9035606940038069038a2bec56a80b516b607f45ae831729cd2bee0e2808900da01a40d282df15f603a407580b500960dc40ff8aff161a05f42c783a1160e2c241c58c9b03fa320a586c1a5038a022457d80b505be03a41b8806900da03ac02581ff15fe01241068153022a0e84ad88361068a39b40c085950df6072c1608b0716120e2c636867529452c2673f82131e712c1e64f81fd190d2bfe64281fd19392bee0e2808900d206ac0d2877d062e0c7c5888aff160a164c0be8afb1603085410b8e7895ff06940d58089038a) (ReplayFast.packedGroup 6 0x2ce4aad8f0291e701c41b78379044623cc78c85f90c8523ce20f82171a3d238e47180dd1df9238e0068671118b0e1c2fb48b985e23ca2440c0310ec121ee004955c90df19bc2f385dd0bee36bc2fc844490bf002caae484b87024f723ecc0ff0fb1209e0e0955c902b041c5dc48138b8e3b32001c1b3035e557400180988b8f171c77a47fd967e042c60f45c7a88a171a04fc2f9013d1f660d781b109ce04623dfc42f0edd17263f6887b0b91171ea8680fd0f8606b40d887ed0fb217f43fe85c70f7e04e22e3c5c70ffb1f643fe81b510251f663f687d92a19171e15c950b0b8d1ff61ba81ad06ce06c415e813e8fb3178c07e85c700fe19bc1ba87d90dae555a3ecc07f0f7f00343df45c786ea0de43fe950d001a1fb441385c70fb236bc0f985e3036606c40288ed28b8f171ca8687fd00421fb40068daf1029209ea8685c7004200343fe88131eed20567c486011f01204e6d787ec8ffb1f0c07e950c8f873a8c141827f1e8d1df62a2877c8b8f3e542e387d90f851fb62ea8e388b8f171c7ab47bf90f61efa3ecc1ad03621aec09d47c58f8a361c0938c8e8f8b04a40928ca88f873f0c3008fba8f7f04042e445e5a7de20722e3c6051f750be60d981af06de0de411282230b8e1efc17c83810bf6026400485e48f7f06cc0d7800701310be62e3837906de088c0d981af05f20264004800b0bcb17942fb42f99e260de41b78efd0bd608942fc81af03620be426081191e3e133c26484bb1d7118de01293991fb10be60d981b1041a3bf4777863700a62c7c17c46378bc606cc2f381b1077e0fc4a4c874285f3178c0d985e703620f9c029947d0e86078417c45c98baa17742b184b4811b17542ee85670119171e0e0837906de089411184411df90fa6339953285f3180c72d41c180060de41b78222811b0be401d4003811a000c208836f06f2089421b86370b8d000e1c4820d082217542f385dd07e61114223861d0c6e18d404681c100060fa479d85c91d2211ec22893711bbd17260d981ad0f850fa60018071036606b43df85c907d21f0e12180c687d3179c1c485e307d20fcc2ea81b3035a11ec328822f0f8625e44688a6314a602a42b547c3a7ae377c74d84511f311efe7a283f30bc900ae01595548bcb17542ee84b5284e17542ee8562896b0dbc1b3877c800706d41c18b390022008425a80031ecd12d61b78367096907062ee85e707120fcc2228635041a10441b385e5164a194422681c11e622ffc74841c1841a008c6ef94ff102a1ecc3fe81bb0726184c0e08f5a8bcb17742f3838907e6111c04681b3035a032420885e70bba0e241f98447011a08342268e9f045e377a2e3c20d1e7e172479f836f06ce171c0da85e507062ce400880211f5612d625a877d85e600ea2f2ce5f1f220f1c44081e11f5917260d981b12b25171e72f8f3f1ea652141e88fac8b87206c7e3445988124f7ca888368881313b4279836887af16540c143d58a724fb21c7c6d7058714e425d41eb8e423ebcad5872483d314ec25d41c5a9220f9a0a5c1a5024a0b34a18814a83470bc4919417b868604f40cd4161827a0672099c6b90e81044e376874082231bb465740bf859209cc14840b78b461b7c39794430e1502ce27d947709f9022629880410c3617940704085a4fa49fc041c54b251100de04282df006e0d0c09a82bb010a00dc09a834301120b7c04180490225020e0428037026a0b7c0d581a701060d0c0b98089016e02cc008811115e602fc0b080ff033a2bd42d78af709563c3205fc085006e04d41a18089016607249b140b3837a021401b81350686022405082df010617241ae83510b7e069c0d580bf018202cc57595b115e22bd40278aef0756116411c87d9105502de45c80490172072a01bc089010a020c0d381ab034a2b9c498892f009200dc05a80111e9e02da074c3ab07a902de09983411ec500de0d38083034a02140d58ae700922fb404480eb01d203944978bf5126217242e3835d06b616fc01c8bf102f630040f58827034600dc34f81c5039610245fc80b7002204cc16041c5925e24c405082df07aa204c3e281e9037a11645fc80b7002204cc1618361067207145f981fd17dd04b61d58458806f07ac44e88ab034a069c0418039010a02245fa81ab15ce0394075804917da05ec600892f12620b7c2e485c70b860d741ad835706a216fc14a877d17f202dc008813302222fec3df83d707aa0e24010838b071e2fdc09681cb006d04b63d8948d1806175c225861d0c62301433d870e806f041407f80371d023b7c02f812c8f7f04cc16f88130f8a07a40de93cf29ae301a3bec1eb104e020c0d381a5010a02245fa80a10b9216fc3df41eb834a069c0418039010a02245fa81ab15ce03ac0248bed02f6300407485c90b8e0d6ca0a880d03d62fe43e1877d180e1a7c3598c030c361b120f5c7c1034e0694497893103562b9c16f835d06b602dc008813302222fec0d181e903d606f434f82c0834724bc498861b034507ae41d880d0f8250540d381a50b92171c2e1835d06b607ac1eb86c50042300c3d8810501fe13541408f648f87203404181a7034a02140d58ae700922fb40448bf5014217242e383510b7e00e43be869f279e22b441487bf881211623bec40907aa186cae18c0282f7069c0d28bf106ba0d6c30c87c3038207a2044c0850106)))) (q (q (ReplayFast.packedGroup 6 0x5ac00485f30dfa4e745848a47157609fc145925f24d62b542a584e124c12c262c1858b0ada2c140d383130e8e07640ea81d3036a09fc145870f112e227c451882510e2396411a82ef147e28cc4f88b25014219745218649146e166c583c47f07ea115a177c2ef24d52c162c1893f12aa214613f86e124d505ae2f986fd0ada0c8c1b0896f00e205ac582874710a224fc4aa830d04fe0a2c3708f7129ba1c3a428c7470ada069c1898850960b15b44ae830b04fe069c77b8851a7c605ba0b5c5f30dfa21444ae8a47061605ac79582f11ded21462b6874710a224fc4aa830d0dc21c344518f271cb110f657f800d023a2c14583843d135a07642aac281231110f65838b05001a04742f98b09231610f48c084c9230e12f42aa818723220bec3408a46887b17bc21e83a696130a045824b0785162c1657f8b05160e24cc08689ac960f07642f985ef0d3609fc9a64b05801a047457f8afb0be617bc34d81d923752bfe57f81b504fe491a57fc1b515fe2c06140924695ff06d48a5800d036a047427a925495fb0c544b74afb937a21644994af980e2085c56c4af79c4e07da57ad26515e30bc49564aefa64e106499d4aeba13e0bc48484ae7842a2b96852841721512b8e138866a95bf0bcc0c3833f0ded2b6e56d88a095bb0d7c56dce1902d92b66527923e95af182c0424ad5a5620bc49334ad3a5224a6c2a592b0957308549544a6393a60e2c4ec4a53929a0e2c4a34a4f8426085484c4a4d809e508a50cc41720f1260e4ec807b14e125e603a807713a525be2f7896f044d25d62cc84ab0a464d44429496f8c7609ac111496b8072053a344c92706261a22498c2f30ca51fee55c8acb0ff6386445087890db61b8417a8a4492530bcc37e49218db61b8417a893e922f0e4430590a692134b6420c92ea91ef14a43fb48f3836a45148be829f231922e60da81f5132a23f44f389d90be600342f78699023619fc085875d22de07848dd487ba09241a4150905490df06d401b8e551e5e076c72846c585b2185c362486184a24f6242fc2d31015209e12e80e090270ef4a9285ab05ed027e09d81410a76027a404c00d00fe17da3f6c3832a2903f607e815302751f669c1828125d51df62ca95988ebb1d74816903b05063fca3aec75d20ae0a2c7fb475d850209fc7ff468fa0ce40dc14090548bcf12eca7284be8bc71c6c34d45dd8eba08222ead29f05e249822e4c605254d171eacf928c8a0f285c50c801089d701942288f20896b125425093d288c7293452785f6874317ac0d98cc28007000c1d044098006102222cc0032b51110e001845887f7000cac143b780064c321bfc003295d0dee001911086f3000c721421f8006087a1bac00309d50dbe0018ee0815f000c057436980060dfa1b3c00306f50bf6001945a85ef000c1b441eb80060bf20e0cfa509924f6a0d9c003077a16aca9284bb2a8a3d520d8c2b9039a1ae4172868f163506be0368860835b024ca9541239c46389436f8dca823304ec04fc2df02cd02361c085fd26d501763b28809076d00ee3ee94b080072da400185e30baa177402e85fd0076027c04687d900fe56942b38dd71e763e841458eb0813f000c02e85fd0bc656943f6403b86de1774001805d0bf617f4393836700760fa417b408da24a141c77a405d80ba0234a858916811b0d9c04685c706ea017415d8cbc80bb000c1c081b50b92007633a85f6800706cc0d881231c9e014c77e800300ba06b421b8e75003a204c08c8cb91d1600b404f8dc682473bf4409805d0822027c09141ad8006017477e85e70bba118c225412388863c4a08cc09f1dfa017420888131e0600d408c8e75003a0fec78941199172000a04fc00300b6513c04f8861298d027e02d805d104e3bf2001c0031d46027c1458eee813f023478f85e70bba017477e81c1088e217c43d886e80073bf404f8003004600647294003813e17742f3805d088e3bf40018069024606c40d780070232130402d84112949048e4848812813f017477e85dd0bce111c0018007224a17742f3805d088e3bf400185e3036606c40298445011a0f9c1df805100d2016c77e805d0822204c1ba837903e65274777802328d600b4743828b1d39017677e805d004600740918e7b036606bc04f412380ba007401188f71cf501763be81ad03d6048c25a84b309820174409802d0eca20140d981b1072a0efc0298c7c896b048c409877d005a06b402e837506de0de41b38f0f124223cc2a284b49243204c28889179bae3c0a479c36706de0dd41bc94611e1d1df60d681eb0246204c1ba836f06f20d9c745806d197238bc02f8e891e06151478782f98a2200d4a3041ad9cea118c091c1b3035e048c04f8e74824723cc409836f06ce0be40d68921122e048c3b2881d1e121df49d3492188323c22479c0611e1106b60d688f2922f06bc0d88b49036606c45bf807515bd06b60d981ad035e245c5fb80751609245e0d981ad035e01ec03c8ae69213009c0168e4c920701b47e848f3836606b40d78c7917de01dc57e47c3845e4f0a0f5c1eb1dea23cc3e148f7836606bc57c48f3a24a07ac3f680ff0f863bd20f5c1eb0fd9238e771941a83d702340f58e7511733bf4231c06b000507ae471836f06ce0bd477a88130ce200eca27854506de22e477e8f29003a118c77988f30e0207ac37285f91126) (ReplayFast.packedGroup 6 0x1a6c014861d231a085414287030d0219744ec822727be4604144918505de105c2c28a708513175c2e6800906f2155c20642858be617bc34d918d0c3a003454f89e9044e4f7c8c084c9230e100c25e8a810aa6105c8c2426780520024260939d0b16160c1338289230a0bec8c084df050a461c381854b15750bee0338215082e0bec5408a790ffe1b84a5442898b06162c004939d005217642e684f50812138c144870315022aec92f84170a964c8a144d329267a4d1c20b854b14f1099e004939d04ce0a2499e84f523090a261428583098200a42f982ef09ea4ca4144935885df17cc8c891810513085417742858bb217341ba84092319099e0da8289050a099c9d4917485f7008ca5e42678052160c2c7858b00124e7426085d90b9a15b4204826685df1bf4033802305d2082456494bc84cf06d413392ff26820fa4a7c426784ce4cb445383e92655099e03382150046105ca5e85e1128e1ffc3a581a702da4e4c70c820910c2081a068c5f30bde178a014c5f30bde00a42c785930b2a1a6c068863b0c8609ac4b3817503c705ac1458281229905ae8ad827f24cd034601485930012162420685f30b1e17bc1d385950d3620ac0ba868880530bbc0b585f30bde078c014863b0b161a6c21e82fa80530034014811705de05ac2ec85cd0be617bc0da800901a220ac9ce858b0d2a0dd41728555013a02641068267284603948ac801f04fe4c0c07191228aab1ed413f863c8053078c177816b0bb217342f985ef001200a43ec869b09ea0dd49ce858b0c76155431ed19b235e18f484047d98052078c177816b0bb2173400482fb01a220ac9ce858b08121554344c7b505021f649b790e10c7b084c20c95168aab0b8c004809d0132099c024942285f7175c2e685f3001a17bc31d863d0b16100c2c2837f0866099c111811d062a1bf432e82fb148e28e451f868115a500a60b582e303c600a417785d7020a09fc0868c3d02ce012434485548f6b430c1098aef2a2d1a260b582e305de07442ec85cd0be617bc0da800903e61d34133869b06ea0eec31e80972666430c993934b04260f143a145558be617bc0da869503e620ac133863c83c705ac0da826f03c60b8c0f941e382d609bc0da81f3005215541778927020e0b4c006811702d617cc2f781b506d60b741728a2715961a5429a882b0d1246348be829f0542078ca5086c28d1314d408382d3061615b42f781b50cfe2a7c2c5864312de01c47ae803903e915560b5826f00520bbc2ec85ef036a07cc335836306d60b94171868910b219f43408a9d0b16160c32185550ff51a262b685ef0516041c08689190b16190c344855580e225ba023c04704fe0a2c9a640478aaa46ea014c16b00521ed456a858312aa162c4ae830d008e09bc2ec856d0be600342f781b5001207cc0fa866b06c60b1c16e82e505c600e43218921127a256c34a811711e225bc386867d0a6a0264072889d048e439ca0a8793127635540a7823705464c1256ac95d04de175c2f985ef036a1a6c4a68dd306b2256c44e82d50a5a1e4c0f981f505c600e44788a53821605423dac029001a00242c6859115fa047404e893715aa084c0c38aeb127d011e13781b50f6900a60b585d70b9a17cc00685ef00522574023863b0c7a162c201858508660dfc133869b129a25541118681062a1bf45694047805205ac0da80d10b16011c1b687b586d607ca068c5f3001a17bc34d811d1055011e014895d061a25640b5856d001a011c08b811d09ea0b8c2c1895501a2061c49f86e126aa0a049c540d1928e12244ae85f30db61bf437b870d067e034444f404792b2251c244802912ba0c340b5856d0be617bc41586790d361a54387858305ca227c02386fd0dee0cfc068c1eb04c256f449d4047830e2c148ac402982d617cc00685ef0012161c2c68591097a10344aa811d129a0e9c56a80292612456413f84cb268900a62f7858d0b220e9c4a6800d023a161c4aa8009081a17cc25e81d1036a1c7c38d863f1f0608341338223261202640118a53274a03444a187b5009a1dd43ae8029008d05ae177816a95fb0c743198afb84d6089256fd19b245246ca177c00d0b1a047456a8187001a163408e82ef15ab1c4c38b882b905609fca56482ba3160a048e042ef8bde16342c883a70012161c20685f3001a12f4177871b087a197417d8a39147e2b4c8a784c922a919768c88281238910f613f8e7c85df456413f926482d705ac21e85830b1600249ce8aff0bde0bbc0e981d503b206dc428864313d224dc4e989e1034e19742f986f7030d197618687470ada19744f286470c8a270c4eb8237046a166c23f83f51cb220ac22b465d861a122432e93c910da08d4a3989c30e1e192c14089d707ea4cea428c5f315bd0bbe2f982ef10a22b5456fc31515bd2b562f780090c860274861485180e2084c57e899482d710f42c18aff0be61bf40b589bd133e26d4370926b05df09fc1408afa82d7160c2f986fd03a607540b581b713d2272c4f0885105dd05ae0b5858303a6075400485f30dfa4e741778a47127e28fc42c8281229a497c93584e30a964982177c5830be61bf42b6830105de0a0417892b109ea457a177c5f30dfa0bbc56a8747161a2554370870d1ee25372586c747034e2b72584d3cb02d92b564ae8abb034e196477b93e282d7162c2c181d303aa)) (q (ReplayFast.packedGroup 6 0x24644a68a3904a2041c0db8ad58e9606a41464acb801a046c01c81b507122b2409e8acb13fa286c48c8a95129a06fc0838ad49597003409e81b5159624ec49e895111e206fc2718ad5825244e2565c57b15da21ce47e84e3036e21ca564c9ad11f22bb44994abb99f615dc67a4a1985d616a450c47ff836a0b743ff4a8f836a50d250cc2f112df063caaf872e92cf16942d48ab2924319fc16a86c2922f245c23c860b122e16ac2e880290b9e0bf42d9892124d200344b3896f028217824b7c5f3001a06d4160813b0d120b7c15e833913e21bfc17892b292b70ce47eb4921922e174401485cf05fa16ac4ad860b12ce2484239933692cf08dc239912c92b711e448b4921836a048416080670be60a7c50f8a2b1c960ba437186ff2565197632e9214922f182c1de92869213376c32647b58be600343da44dd8be6003426e84ba90c300340da813b0d12050432a885185be1ffe1a282bc8ff728741d58a108fb31bac31d47b58a6e12ea2adc55b0bde02bc1b486650c761bac32646e188c20bda344c00d036a04eca6f81408cbb06d430591f68c7b17cc00684ba8bc717cc0068f1d077917860da91f70bb3181491541498426006c0a4455789563dfca074555904a1152271c10d021623c20bdc02909360f9c0bd844489c306d40fa443d836a45848b18ff322d60f440ed89a288070fac1338403205e40c41e28268880706d413381db256e0f44134ca650c2e2982133c9b9137618544d1417b8052126caa682f682ef2a3c1d58a6481a305ec0cf402989c209a4068858d0bde162c0bb82670c8600249ce84c1005217642e681b500be100c95e92cb25d64bdc141916d0812242496c860b07224b8a201c17704ce0024068939d0b1600a410b843d13a613cc20d840289c3034413484f1087a03442c685ef0b1605dc1338643005248fa21ec17704ce0024068939d0b1600a410b89d3083e106c969426981a216342f7858b02ee099c32180090b1e02749ce84c1005206d485090a9215a019c13490a515ca245a134c00901a2162c2c7817704ce027401484f109e609a2201d2c522ce0a0c9764177801a03442c181772b56138c0149233063b0bec920426781a216342c1885082ef0024068939d0b1a160c01485f30dfa099c1438a3e81a300a42f9800d0bde00240bb85910b0e16541d3840d097a04740688285152e100c4ec924d0e2e0c74113440382ee164401485ef074e00342ca811d0be6161c25e80d1050a29c44a68009041a01ec04e826881a317cc00681770b0e12f40048591081a17bc1d3859500521c4c068831d044e49344aa8a7913c201ec5738ad882ef17cc2f7869b005249040068177023a00a491982fb850645220bcc283259505de2f780290b260e9c91a85f3001a162425e85ef0b260e9c34d8029080610f40bb828514e22a5c20c817904d309a48574179801216242c9840d005217cc0bc82fa84d300a483a8283214505de20185930bde00a4134817712de190c91f443d801216242c9840d0be617bc34d8029258a4bb497582830c76190c8b3826b04d2259a201c5f3001a162425e80090b2610342f783a70d3600a420192c525da4ba414184c922ce29c4134841f15c9100e2f985ef0b261a6c0148417150229c4340924085f748b492642ef95f2423a144d16d042e41d2143c1a324890a1696d92d525de133c8b442678be61bf4926421b86ca0bca014c2670be6003401485910bde162c34d8593023a05ae140816a8053086c143802904ce0a042f9861d063a0a12143c2870052187410d831d00e2099c13f8279050215b426085830b1e0a2420b82fb15024eb44a3428984ce09fc14484f109ea453a144c267050249dc279816a850f099c13f828100120a1c9ce929100124e7427a9152850f00a430e821b063a099c14085f3050b17bc34d816b04d30034a3d421b80520854133827f050218742f9800d0bde00241139517050a27a430f89e5043609a41d3869b0512107c9b0828723390a26006800921ae420c143c40d0b120472134c61d2a2e00249ce82870712107c13484f521ad0a1e30e82270b1e24dc004939d0bb20a1c4bc8ae311850a1e86b90c909ee41ea10dc0290c3a089c10a951704ce09fc14289e90c3e279413c82810ada086c20b82870b06163c4f0893707ea05c44eb8e19114207dc36e864513d50a1e2f985ef074e1a6c8674285805200342f780090b0e16342ca840d074e0474134821b143109a683d841f2329099e014861d001a002413382850b22161c2c68595063a103408e8227230a08541444267805218742f7828704ce086c10a9517299a0e9c27884f3218a0a2c83b421b8c3a086c20d951684cf0a1c014861d00120c7413382ef020a0a2c26085830b1e027404c8269044a0c540b584f10be61bf492d82fb24d50c760048595013a026418e956085df0a1c2f783a7005217cc00682670d360a2c994841714e2132c0869347128e162425e4287805218742b685f3001a17bc0da8411080616442c9858b04ce1a6c143801f05164d1c982821501c60a241138071012610fc99484cb0bc22364591894c851327640868936850b099c08285d90b9a17cc2f78009087a1a6c1ba84e11a12497a133c029001a17bc0048267050a04740ba81770b2616244b783a7081a0a24a669321083e42f2144c21513a50a162f985ef04ce) (q (ReplayFast.packedGroup 6 0x2bfe57f899b1346267c1398b11961e414482983c520a92c3e79e83cb07a24c7a586d02d25860f2c9644aff836a2bfc4e58a0f145e06dc021902d160b40f4150902a95ff06d457f8ad5008609cc4e781b725692bfe0da893f036e271c1398af9a082076482a493f9ef640b21fdc6cf017a05ec565802905ca0b841b5943f07f6250c499893d127e24dc0218273036e40b21fdc6cf017a05ec56582e505c20b9c08383fa959700a425183ef0bc60bda1fdc9e107f610f24f0c5ef294d0fee00683fb035a4e4405c8139159606dc4cd899f13c22592565c9c7139625a44f0c273024a47321fdc1b507f606dc4e389cb139e06fc139804320810fee4ca81fd133d06b64cc81b7138505ee05e86cb0d9e00a42f9800d00120b9417082e706d60dcc1b1817b093e06b417b80fb01f2024456583bd027a0fbc1fd85af0b6a02e420782f30dfe0f7408389e113fe27ec4f98a0115df0eac04249e193c23fc456a81bf15ca2b6489d4ae5853e0a848a34ad59336010c50843fb817a1b3c0bd849f06e60b9c17086cb01f603e4006813d05ca06b40488acb00520bdc0048a8715aa16b439c83fb07ba2b8e0da8107227218148a14ad5893e00a42f985ef1f2e38f4220863121a92b2e47c88fd036e252e48a8905001a0ef409e891d07de24341d592e723ca0a8c961417b817a1b2c3678679005200342f782e505c20b9c163836b02f60e8c1dc80b3027a252c482890d1222246448e891507160eac5659207053e4c7a4a5c3b90bde0e8c006813d129629bc538c1b514e22b6402194b492970ee42f783a3005229bc4a587f30306023c5538ac915aa2b664cd812913612b5602181b72aed2b264eb83ab13b929be0da8a111346296452a81290f02042c537843c954f2b241d589ab154e275a564c9b113ba2a9e02181b720091f165438a710f892a1e5438a1d024a2612543c127025225c2538d20724220f4480547c5836a1f144d18a590f0247940eb900a94df075c7f7495984e644ea4a5c959075626ac537894b150d25664d88a9514ea252e021838b15d91fce4a189510756252a115c10b020e25320bdc0bd0d9e128c0a5c3bd07dd02f636586cf0cf200a400681b505ca0b8417382c706d60dcc01c805100ae128c17b859702f61a340a583e707120e6427284f7027a02f43f9822b155e249c4de81290a521e040a781bf0f1e2824a499391017202844c8832f032508ae02b805106d60dcc18689590456244448a857d08fe23c4538870f084a208444f4a718c3a187c31293f1044a2e1a478c02900e2088c0c188fd00f623c24acc02906d60dcc5458a750afa11fc4ac870f113e208421280710446060c4ee807b12a125661b583730c3a187c31293f1044a351a115c1a9007206d4163836b06e604a42948781029e1e443c9947312b215f42b98581134e29e44a381bf045627dc072939092b31d1c429870f0c3a4fc44ac8a6f090629f24acc47f09122a323f9c905142a289c50e8a17035215f423f8747061a14a43fb94730e1e187430f862527e2089468c40bd8b2e00a42f9800906d60d8c2d585b30b621bdc20682f5287e02f43f9890513de285449e8a27143a25c42be8313020e0ccc439c12728751fce43987f2817b02f49c847f3920224ec50489ff12da0c4c2c0810702520cbca1d414b8052015c02884a305ee00e4006836b06e60d8c2f18df90fe613ec082811702d229c44cc89ef120228243a3830d077a16cc23a8c1912da25641978253029527860da917913c207f451f4a7182d2178c2f983bd0b5616c423a8c1908ce1bdc17a8873133629c4ae08a1e90e717cc37b887312ab26f44da8769133d21ce0da81bf22f22afc48f8b0f154d1fce72493908f0347bc8fb850f23e505ee36782e705ca014401c86cb0cf217cc00685ef05c20b1c1b5837306c61a6c31e811b02f60e9c43980e527221fcc3c08ac900a200e456a890512aa266a56acacb15aa042c8cf82a123012b5647c81bf12012b2e0da92b722ee09fc97d478180e219e4006800902d215ec04e82250e220bd4086830b02e21e043cf89050ca61f8c05f4ac98cf2014401c81b51592266c47c8999126606a4297810b065a023c0a889950f22527c184824b27f60d7c1488ea905423b2a564c1b512aa24144788901037e023c47e81b722c2132c95c4955836a06a4297810b02a21e44a4f93fb12aa0c244ac8a71037e45d413c916092ab06d414981b712b209344aa8a71938e023c49e49599386023c49d4955837e0cb489747f380e2003408d8051007206d450d89ad123229c44fe81a9049a06fc1968955129a023c4ec81b706123ccc3f949558616041c2bf81711d524f2c58c487385ce0b9402b805109461b3c2f782e10d9605ec1d383e700520bdc1b991190f390f7649b89332b8225520bdc00d0236015c02884a30c7a00e433c82c706d60dcc0bd879d04463d34439838907ba2b2409e8959152a286c4ec8919129a04a408381b7226d2566006813d12b22bb449e893712a206dc2718129226d256647e891d09c606dc8b893bb22d121ce01483e708d6111a0bdc5f30bde1a6c02b8051007219e4163836b06c601c4049809101ca4e44565817b0c621c4417a8873135a23e44ca893306121e02439cad910e624ec49e893712b223c449f8251036e138c56a48738af60c2c3c0887295b327f450d89d91536) (ReplayFast.packedGroup 6 0x395c19682d682f700a42f7899b11f226fc0d482fd0c96126424a8461092e124c4cc88bf134626e41d1832d049e14cc01f8ae30e9621ec592827f04f254fa049c2e5012605ec4d585a1136105ee1b182c705ce0b8417286790d9602f404981dd0d9e00a42cb82f706d6249c1db85a702f50ede4f08a1704e60bcc51b417b817a0b8417286cb01261b3c014859705ee0d8c16382e70cf2077449389e10b7616e4004836b06e6166c0bd84a30936236459d840b04b2041441e815100e21e54111876d01c2028422980ab272206b4819417b8126168417082e50d961b3c014859705ee0d8c16382e70cf202f40ee8927001a05ec50e894b023613dc1db417b877202f417082e50d96024c36780290b2e0bdc1b182c705ce19e40ee892713c217bc252849f074605ec4a58a1114462b8c30c8e3682f71b3c01480930b2e0bdc24f84a507720d8c16382e705c20b9433c86cb017a07742dd800d0bde0dac1b9810502361a3431d822502f62962493c1b5008600f42de870b0b4e166c46c84a315aa29ac52e8273191228ba46cc8c911da23841398c8911951c2e52884a311ad16fe0ed82a125e516f695a81d703c24c020eec5bf0b7a16dc2cb800d036a002448288f9122a169c2cd892b123e1d0464486eb0db6194c4938273064a0c044f0870b256a228c0ee8e58812702f436586cf001a0b9417082e706d60dcc04988d9120a23e44598915090a08a4488892911fa08941118095088210ec08b83f112962c16020890c92530b9c46c8093122a22cc242822912220b9447c82e1120a02f436586cf0be617bc0da81b712521a6c9f383b9121a01045828b0c92530b9417388d911f2024c48a88b3090a08a448882e1120a02f436586cf001a1a3408d892912972c8c4f04929836e0104486849b129523c68b081db22d508a617388b305ca23e41708905017a19e4014800d00120b1c1b5837306c61044494868d02362464478822911fa026c0db818309c641d2114c00d036a00241128afd0c3a1c4449182f50ca609cc192830113c208a40f092b4925322cc12c81ab058e0dac1b989270e8e0c342be892911fa0894111861d00e21c3c44f88a30eda396406f832d01424e444804929882217bc004820d036e01e4312809b0c8642b246cc093017a1b2c3678679036a0b9417082e706d60dcc49488d9133626ac45f848516b2088c4ca830916ba269c03c8b5f0d1a26f45a58625216a430c15090e296bf00a4006811b135a060c297810b0aee24cc735888296b30b9446c89ab012622fc2428929017a1b3c5ac8b5d134d2d6603882e5117e0b844cd81a9017a1b3c33c8009058e0dac1b983630822026c1128b4b0d1a1c4457e89ad05ea26e42978577133e1d2c12e8b5e9697187420885ef0c762d844de48d9969624a404980bd0d9e19e42f7800905c20b1c1b5837306c600f446488d716b201c45ae88d3013611fc112861d11b21a34474863b16c30c342be84a10e1e0fc444f83891042109246cc1a90be617bc34d88d90e222bf4297857705ea2394465874b04b62d7e192945096bb126c0a54b59836a088c46181b7256a09cc17988ca969724a404980bd0d9e00342f7800905ce0dac1b98b3b023613dc34683f10936128431d822501364c5a59dc0bd0d960b9417081b51696266c43d8b230c0a4102591cb3b05422c8c81e4b3b836a2cea5a5c1b513c20ef45a58b3ba05609fc7fa4929812602f436585ef05ca0b841dc8929284a13dc5ac8a111346081459d887b16962d6e0ec902c96b32d64021803f117d2d661dc8b3b16964164303905296972d04591827f133607647fe4b418c1640c259dc3b9036a4134303904492530ee404980bd0d9606d417282e112522b241fd899b117e00fc571887b164a09fc5918ff4964b41441e29052964709fc150900090f706d443d4b1983b2410c1e2904487f706d410283fb15c609fc7fe8af983b23fd2571d03125ea40ba564c0bd05ca0b8450889a3040a50dc517827313c32be481649298352024c05e86cb0d9e19e400682e505c20b9c163836b06c6041408d868d076e24a410289e11422299c467874704b22b24565c2f3145d2b26146827315f127861028029001a045c08283b90be614cc1fd82f3030201c44f086fd1592232c51b84851da92b2658c893f03b240824f0c02905ee00342d7813d150e400a494c99b134626f445f8533061a00fc0a8879127f602fc3c3c2f3133d0ede006811b09d20ee42e8813d02c22a1c3e29003040a26ac4d183ab1361081601e8043119d05ee299804302a21e449fd817b159206dc184829282f7010c0da9031208a07643c34093817a1b2c367800d05ca0b84173836b06e60d8c049811b022e13a427b868d040a0ee40bd83b70ba2129424f83b90bde18ec1128aff0be624a4004840b0052158a1dbc2050be603ec04782f315fe1bf41db86f882f7241447c800d00120ee4571890c812702f4367800d00120b9417082e706d60d8c0bd8acb07722784049890d120a23e4571c3fb126309cc49843fb961a2c3c57c40938d9e02f40bd82e505c20b9c1b5837307f60894111808f01262b8c346863c963f14bc2998a5495c72b2c4f08029001a17bc31d84a505ee2c6c2d7813d150e2b8c1dc89430fe629c258dc5f3001a12fa1fdc36b06c60bcc1fd4aff85ea2bfa58cc1b505e2413a57cc1b515f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d40ce4aef8a820b9c36a4acb8d561cba564cac915962ddc0958b70959704940938cda959331c45ab812918d129c6244865e825b16840964a6f835214d442d433f875604a428f4113867e044a262c359021615e434084c51139209e248882694a725549718217214d255610a821321a1252e1698a529263042c4344929824e053a434c48f05a63d42373c5730e1d0ede9d98869095e1a0437241459a4617eca9483670f7d03e6373820b0e5208bc32a40bd8ae606a4085868112e9024e17085f3012603e405e85cf0b621af436840bd81f200a417282e105ce051448282f515aa02f217ac53d092a0bda05ec2e1028a0b9c48280f9017a024c014800d05ca0b1c1b5837300ae1d741ea82f708fa126424b83b6828b03e405e809300520b9417082e7028a0bdc24c8495096a0a4c4f0800d036a05ec14f82f48527081458288b2828b02f404985f3001a17bc0da82e505c20b9c366853d0a720f5409e8057284a12ec22985b90b7a0a4c0a288d9854645fa2dcc1b50b72278217ac13d0b3503e607c80bd05ea27844948093036a0b8417388d90b360a7c0bd42f585ea024c01485f305ca0b8417380570a7a569c17b873d0d7924a607c82f5017a024c01481b505ca0b841738905035224a4498817a92530b9c170890503520bd405e809300520b94494893180a2015c29e95a705ee1a7c50b82c706d60dcc39e865514564e4405c874501ca25c41118337138e4f441848253280124a607c80930c0a1a3a0a5c14b29164042493c25b04a6279234ec00d00121a7246cc00d0279052e0da85b9054a416207cc2f5017a00a4173803911b20bdc07c8927116601040a5890c924f0bd401488d905ee03e401c80bd0296081246cc039017a024c2f9800d0bde0b9417082e70d9a14f429c83d5077a04f4a1284bb05261e1e0218a6e852706d42de890512320a4c7c146cb86020c3452340f986e60bd401c80f9017a06d417282e105ce0dac1b185bd0d961e1c0218ad504e62b2a3c3c00d00120dac1b1893112091b2e29e911907dd0bd617a82e705ca1b2c25ac0510946015a17ac8d909460b9c17082e5017a1e1c2ef8093001a06d4004836b06c61b442de84b504e60bd4465803d0ca5236617382e105ca02f43c385df012606d41b583630da216f413988d90086081451784a527a60bd246cc00d00122434329804105ea22cc25293d290f724540218a508f0f241456a803d09462322365c00d05ce0b8409e81b5012605ec2ef80bd0be60dac1b186d10d1e27842cd86bd0e6a076414f82f5127e283a0bdd04120960a0481540bd81261b2c36880bd05ca024c17082e70a7a015c0bd46cb8d9a0b94170899b012600a4173836b06c61b2c3c3805709460bdc43d87370b5a1c8c17a895490f70b8441ec5f30d791e1e05e82e501260b84173817a8d970b9405e809305c20b9c028817b91f2003409e8ad9200a4024140900e817b0b9417388f903520b844cd82c706d60d8c05e817b0d3e1b2c25184a1117e26e412e874b15b20bcc4cf8273064a0c04a9e46cb91f214cc4cd85ef0772268c01f88bf093e0e8c58782730f0d05ee0bd80930da116fe15081dda3f2143c8fe40bd82f6024c36882e705c20b94049817b017a00e44d5802905ee17cc0068009077a1af44d883ef0e6e16b44d1840f136a12fc57740bd805217cc17e86bd017905ee01c82e505ce23e400685ef05c214f429c813d15b2268c1dd942514e20f1c1e5920a817b23e44cd8029001a0bdc17e85b3137e04e454389b10d5648148f68281245d024e01485f3001a0b9417082e706d60d8c36786cb012605ec39481dd133623e405e853305ee16ac2d989b5097e04e44b28a8713621aac9029225143212ac4cf89ad05ea1a3437b45338932125445f8475807e268a05ec2e505ce077447c817b012602f436586cf00520b842df82f708fa126423a84950a66268a2dfc8f9133600342d98139150e26c4355901088eb077417288bf05ce23e404980bd0bde0b1c1b58373092e124c4dc825d04520894111863b00e21a3441e810b135908a64d389b9117e17bc004809b132a18fc03c86231fcd077604980bd0d961b3c33c82e505c20b9c163837306c611d40ee8228876f08144f088c91422288c12c85330c3240dc0db827f138e20f4038822283bb126424a820513c217bc24983a3092e174400681b52a4a04f41db859b04fe09e454381a1018a16e450e852903b916e6151829f209911d6014800d05ee16cc09c8475120a23d448e812b08a511d601482f70b662a1c229859b007a2b5446483ef08ea03e22cdc1b50b364032229c1b508a621ec2cdd00503b2401a229c1b50b7a0a4c8f083fb83c247d2149c1d70b7d05ee04980bd0d961b3c17282e105ce0b1c0bd8293005217cc00681b505ee0bf42d585b3125628ac09c84bf150e2acc23983ef0f0229ac02189e105424042149c093092a0eec05e82c705ce0b8417286cf0d96024c0bd8499092a08a410289e10bde124c1d181b5076e09e41498a6b14562c6443d43b7836a40f48158ae305422842114c0930926126423e82e704522442149c6cb0126192c2f7849509260e8c24b8499017a19e417082c7040a0a4c0ee810512960fec50842938126125424c85331591077610281510f221e549fd8871052607745088e651445077610281b510f62c640ec88cf13e6) (ReplayFast.packedGroup 6 0xc240db86ef034e01ec10e87d50fa63864a158171066204340838ba08ddf06dc1848253074e0a146188b4d1836314a1aacc9f0a390c3e08f8253036e0c3c62f8c5918ba2d54255810b22d10c3e184807b043a1f5470c8171021a041c5ee41df823e077c7038cf918a234ec7058e03036e1bc20efc2c7061e047c60e8d331a6e33245ae8d351a22069c18584ab1b6245a40ef91b0861f047c1aa86ef061e312c5a48c2f0612306a187c30f034e1d140db87211b2637f4198810d15b91c860d38db11b2a3644378c10d095645a2377ccf519ae303418481a71b610d561aa825319ea335c6798c0d16e61ba609485230ea51a161b6837316510a3614687c707af19ac1b68720851b1a2c2fb40d99c9a036436986850bed036672687010d7e0dcc1b582c705ce0b94170866b0c3a18c431985f70d0a569c36885d70a4214e439186f1073e1b6c37486770dde0f5c06c8abb17320a346c68d991b5a368c5d485571b512e6667c8d0719fe33bc6818b790aaf121c1c5810b0aad0a3612981b717320a346e78dbb1bba37546e284ab07164b52146c2731e6e4b04966828d099e0414083877d18b12e665e08bcd176a2f74139838b25812aee0d48ba916f22ed40db82731e69036660b8abb01b22e64355952f1fa92e660d48b7117422e940db84ab1e81036618485a30e8a33441298db101b235fc6bc8d7b1732121c1c5810b281d03663a2832b01b256da668c745184a1cc445788b11cb2092c6688cd399a615c42bb8cfc99a733dc2b78cf299a31d1442d8bf9090e33c43248cd0984b0cac1988cd297db121c42d4abb984a1d1466d8cf515762ddc6808331090e06a45f64c258612094c0db8c251afa36945d1832b0b3a06a46354c258e8a0cc46128dd11b7e2ebc2ce8571090e06a43fc4c2584e64b0496692c7099212b46828682982f1d1460b8d871bda2eec6db8ceb0352042c12981b70519305e60b8cdf19aa33a47288cec982f0c2412981b7184a305c6c28c1b177130966c48bbd183706a46d84c178b4612ac9788f410d5635dc1958c6a87af346c1eb8b57182e30945ae830b034e306c5c18ccd0086202a60dc7450b46347c2438c1b10a62e0466587930086054268dcd1b1a9e352c69d8d271a62350c13984ab07164c8a1ebc3d7184b343c6948d2b1a3a394469643d78e8a0f5c5c18d3d199a34d46a281a9008615dc243859d292e252a1ebc7450b46347c24383d7020a309460dc4870e8a0e2c2bb8c1b16f6345c0d4940e9837168c3a283310d563e1ca2443d787ae01c460d4d1f9a6634dc6888d1f1ca312ac35582732691306e2d18745090e306c612cd13170234fc19886ab035215c4a244c1b890e3ab43b585772ad9305e60b8c1d1836047c6128b571842307c19884871d5a393e3a285a30d565122726c68b0c560dcc3694c4d866e1cba57bcaf71899109e21382f69c970f144d14e3f8cde17e471f42c3870e32ec2fb82c31979391e3379466858717bc2f685eb05863c126f5c4171bd60ff2251c49509460322370c4730dc1390e01483bb2a4a2fa417b4b37a7a61954132959a855b186c2988bef055a2cda720c73f056a1af23d1c7a303d538f60118019202538e61208e8d068a073a71bc38528d9231633b88c49c5f177ca04408d811a1d3212fc25f044a53d41114e278b5e538a6fcc4bf1bbf12ec1de95250b56160c9c782f69bb709fc9a384cb2651372e7c181d70509371e129830906bd0e9629f853b0bbe175c1d284469abb0b34094814c9aab0cec1b745c58096171247bc1a911ed351e083830b1a4251a40b64b038b56124c17b478d8d020d640868b028dab14f436a412f8f1a04ba691c5390d7134661b0836d048d34260a394d29987180c92544ef8cde1b3c277869880774f3401d4cb9870200442f7938f2849329e130824706c607e264fc8431155327604982b10d710fc61dd80fd0276055c1f84c9b85722cb4a718140991f404c1409024991332241e294c89913504494047c980ae014425183e6872f0e541cb84190f9131f64018c7c990b0ae409e874d0d71320e1e283d120c1320630586070c064cc487441b18bd606c47074c7d9036536a0d9c5eb036612fa63dc3bd2a4a0bf263cc55f097931de33884e9097517161318fc48b8317142e0941e960b51a40b846fb86962c122c4c77d287e162437d4b618b462d82565c5a3159531cea49818e98e304d40d0487384de0b740f54305860a21ca3a9c1090af61d4c0b64c6f8e6a193a636c3431cb904b6240812c98d71d1418086e32989108630b84210d8931a69e795b30471319e17181f0854f1cbc3f582a6989b1604189816e91b32b9446c9138987b0d243a04c078c164962602c63b2a4218fa601c4df096e17ac1d34c01870e0e14926828714812ffe03b81071fb51a5e9e08697104d2fee33884e91ce1198e189866297f3169c240885a97eb069c2c095030f112fce295838b281915d60d3857510b52fc618f95b897df0b5436347a58f4a05b25f6c59d1d2918ae315866a970f1a3436c4b6b915e1cc25b4c32903212d9e238844896c31a843974b5f8d1a1b525aec10d020e2e02177ca4f05dd2d66053824f01c12d5e5ab8b59189215bc6264b598ae215dc62a4b578af615fc2ba8dfe829f0494166814e924314b44904b4b89561664a9c4b3b8b4a3572591c2e70a820592586c135160b)) (q (ReplayFast.packedGroup 6 0x6dc16881ab197e031c4c98333276a029ca498e930fdd036e3a287c704de09c4124812100520bdc2cb8afd01b606b44e189ff133227f446389010612148c16881ab197e059c4b68039066e0d7c6f088110f82147c30581e481b71d143e3827106da0924090802905ee165c57e83350f3e32fc0b38039006e036c16887a1280625a49da88c28f430b443a294930f5e56dc4578dc70e5e36044e540db84de09c41b68249132a1e8445f89650f5a029c3b680e101b6122c0388075134e3d3449947c78cd61c740f547a184e209bc45f93b512c91e7e006802905ee1dae778813a8e67024c0da87b102e61ea449588fd06460d041a181f30e8a0c2448088f511f2092c0d293cf05a2500202ccafd012617cc00681b52ace0a3436b86d31d060e3c2e785212b2219e416080590c921ccc3b5891d120a24ac47e89010d560c241258db11e923dbc13f8ec88ed706d41608afd03521dac50d89d9152a2a8c4fe8309049636c23b5c1a9036a0b041dd8afd0ed62acc4ee8a1d13fe0c24166810b049618ac46c87e305211dae0d481b505822bf43b58129138e27bc515830904960cd4169810b0e8a168c1af8683293e28542978631299e09bc56a476b835206d416087810ed6271c4f78a2b0612092c19a82d302161d14a19476b82162b9489d4733836a0b045358a551422243452c810b02521aac8a34059836a0b0401485f30bde00247cb86310e22102c2b0805914ba118c52a8a1114a2243452c83f5095604a490c405980123e5c318840b077617bca1280591232247448f8911122a0fd41c583ab26b501660da82c107762bf438e87110e660d94138826f00b22bfa399c1b505820eec0f981eb0caa015c1a387c5150e2a9a390c69115c60f441e392e08e3f1d142d385ca8a5f14bc4a54691a05e4b5c0ed92b68d1706dc7f9868b1882042c5a3468b821a2052342cffd15f23fca341c4870aee2fca315c745066a37822a3c0790aee121c498876b16f2207c3a285a30fed04266668b7702122c4a1ebc74529890a363468fce84330b940f941df8e8a0cd42d187f8821301e449840d981b2042433981df06da0dcc10c86d90bae1f1c39342198212036434593ea83bf042406c862b27d5042606c869f0d7e0a342f5866d0cea1abc358874d07ae18c4319868503be0d8417f836b06320c7c38f86d90b9e148429c853d023e0e7c10c854702121a0c086810b169d1a0e10e868304e636dc32c8dbe8d07364c32c8d86843b461c8c684c92301042675682a9021a08740848659871646048ce919705023eda084c57b021234c45e08d8d00f62c146ae41098af6168c0848d0f1aee01ec195908d02e104262bd86ef115222ac9e5879302e2042403d8b7c843b04343418659176e08746c14683979a36646e282d31aba04a419282732a761e3a32cc57b021a1d142d186591a222e746bc82d306561a449e79449060a2c84454848119224f2c6c780bb02e201c47c246598e8a15ec08686ef1b6222a445588af27961e4c5fc810917862dfc5d586490aca092c32c8d6485530aa43418c51169230bc085821c8553311c6168c3705522d1a341c577090e0e2c3418b55186a30fc085827323011a0e3a285a328920cac1988c2a8a8f047c2a38c3118a631645a68c3b05530b243778331025209cc45587e90551151e2a386e9020e1a0c39046e9834e2ee45ee8bc5175a121c3a285a30afe0caca244683820e1a0c701821d1b211a0e08382d30afe01ec0b88f5d0f3e00e43c981f91a4235741be8f4b0242068464945479a7a37f45eb8ded1b3e37242bf807b05a6041c1398f5d23120f448c04219873e0c7c08f82ff0e0208643418d3d19f6314c5eb82d1036e151a341c31f06321e6c67a8cdb18223384675810d0e65086618f831905fe1c0410c410982123572187c7450b461ba210cc11f04320c3c6188c59181e2d3461d86ef06621d140d493ff183e094cadb430f9d5a1e6c6068c15181615dc3a285a3184a1ba210cc11f061e1a0c08682850af61e6c3d0821905920b4c5b847a199f2339c66e8cef0e6709cc1c591808433069c3a285a3184a4f3c45488b12796396410c81708d071a0c6798cff16ea33a42bf807b0e8a168c08391208d07069c12982d1036e151c5ee8db11741151e08385c122e645ac8b791630d0621e44018835187212bc2a3880a861f069c08f830f16ba1ccc390879b850a011c0ec81cd1f051cce5bd8b8b16fe2e045be87450b460cc42bb86e9890e51220efc3d70c661d3434f8723164e15b42eb858d0b2a374c36c811f058e077c3748b3f17062e045c28b5d0e651ba63748d4b1842351468a833106162d742ce93cf161222a2374c11f0dd2307c61187fd0e6712ac2e046e98a520c2c5ae85c10dd21c86689821d1a851bc697286ee8dd31ba42558d16861f333c6638ccd18122dbc6658b5d0a46087637792e51ab9077e1eb86310c662c9c391856d0bae16342ca81df058e0d8c08f85cd0d3e08741878c131822303c59e84ab021617068b491b50502461a187c3090c3a01ec187810d02e21e6c3cf87a127fe1e4c410876b0b822dc45bb8b790ddf0cc439945c18a5e05340908ac9034239240e28ceb1aba3352187c1a719fa336467d8cff16ea167419881290a521d1408385c1289108761eb86310c662c9c391856d0b1a16540ef82c7023e1874129830f0e8a) (q (ReplayFast.packedGroup 6 0x5ec02c838307020f9c13587530f42044c36c863d04ca09c40e580550e41044e17382e1022518f606d866b0e360bdc388871d00b205ec319826b0f420e1c1c286d70e7a18f422c86550b5649343e0ca7b07162a6231ec73300b118ce172826f1ba6086436b87c7048218f40e7426b84d618cc33547a18ea606dc3cfc9db071627523a9c9af071626a2146c2d700b205ec06d875305ee0a3408995670e7a1cca3c3c38107060f2c1e892d082270e041c187c902250a3606d82d70ea60bdc0bd8059051a1e1c1c383850d9e15a433347878be21ce437f85ab0ca91d4e0bd80db00b2161c33386cf0e2601cc36846cf870e0e041c183850d9d0a360bd805901b63dcc3198647039a003c1c083830e66559c14687c902361dac3cf81e116311cce2f886bc8d9f4c241e280848ccf29041398a2085af01640e692630c060e0cad042b787020e0c588417b80b20e0c1c080db07ce28c415b8a1304e60b5c3a68dd30f9226940e685bd0d1e2d6c0bd42d780b20e0c1c080db07ce28c415b8a1304e60c043468a5705ae0b9413787c72aa2086216bc67907060e041f38a1305920e1c2f885ed070a26940e685bd05ae19ac31886330e36118c4e882f7036e165c9608f35051e4b1c9628f3709861f8c9d142d7934a099413889f500aa06fc82042b780b20e0c1c080db07ce28c418082e129da1b645c386b314ae29b452d832b0a4618f416b82b704d609944e881fd13e90ade02c863d134a0b4452d86b314da168c33c869f05c219ac3e38633056e27449e787b1036e22a408287e085af0e0c1c083e7134a29b43a2890f02160b5c46882712a5a19ac3e382450e36195423c82f68c7b0b8413787c7056a086206dc059001e0e1c1c285d70b9e14e42a0853d07aa036c31e86cf0ea6296c52b890f146206a4169810b0f0e199c399826f039219ac3e389f50c661c44191834513a21584536824b14be168c6354787921e296c007813d0f0e284a3a9c63d01b6016400783d50a7a150429c85cf0bae0e1c1c083850ea6015c39981cd02261e8433586310c661c443b585610f3e39540db88ff13be27542ab89e28f43044c0e6800f027a09ac132876b0f3e06dc4e488ff138a277c094810b037e44e23cfc00f027a26cc4d088fb133a042c3c3c12912b1044e0e6838107061c84571811311f51dae1c0838313b606b44d747338d9e1ccc02c47538c7a1b3c02c800f07aa14f42a085390a42173c2eb838707060e14137866b0f8e18c43198711043215840fd8241039e0d141a186551c5e1df4630875313b6253c5398a3b00f62baa3a9c76b14ee244c4be89d5129228d4169812706061d4a3b5c38707020e14243838b2612262455489e31582255c3a28b3a8e67199c0e5826506821f1a333c00f2b220b0231ec0db00b2003c1ea853d0a8214e436982e507df0b8402b838107061d7410d8b0f0226241c139890a84370e1c1c08a570f362692089c38107062c3c02189a104e6267206dc059001e0f5436480db0bae53442e781130e6a1c8a089c387070a1c6408940db8bae173c1c3838501b6044e2b0811283c7015c4a78a57123629cc4d788db00862ffa089c1e31801036e1c385d7070a173c2f8958881b31d14a24405981b20164049800d07aa1b5c5c3811d063e046c082811301b507962368f96822700a417b912b0bde0e9ca128631299e0fbc392836502a605cc65e40db80520bdc04986d722561cf418f8b870c7a165c36c83e7022616ac23680db028718c422240db8be61af418f802901b619ac392821b1f39036e33c81b50126059c57e87110cce1f1c15b8b23006e079406d89bf135a268c0a189a683cb2afc53c8a9714ba050e3a28682822717cc32a84590d79036e984924d036e298c4e7405981b206d4049816715fa17bc02c80db022614e42a0853d11fa23e41dd9425121a015c0d64113812600a408940db812600a406d81138dae1cf417b40db836a024c0b38afd001a173c29c853d01b626b40f2810b0d92564408982c1133e2b644ac899a81b7050c29e80570bde14e4a1283bb036a036c52a89d9035b06dc39040db828614f402b85ef0a7250941dd800d0be612ec04981b501b61b4cac882c10f0e06d4085868481b714f42f78539284a00342f984bb0d661b243cd405981b206d404981670be6003402c80db028606b429c853d0d9212ec02b81e50eba0f762f79425036a010c6e58a5483cb17bca12800d0be612ec57e8995135a268c142810b042a196456f8631134d06b62f980590d7a050c0da80930052003436c8b8705ee06b4132876b0f5106b600685f3097600a417b86bd0352050c0da816715fa17bc33587c70c3a18c4388912b06820e9c0e286550f922c7c2d5847908da54b43be83dd020e06b44ca89ad117e26c44d389a304aa151a0d6c1b5040a1a1206dc0d9035a036c3a641ad81b206d4049816711f206b4138805101b61b643ae853d052506b606c805915fa17cc0d686bd12561a7c39985a3123906b633580d915fa23f40da809302ce23e40db8059001a002441e82b7035a036c09d81eb048e1b6438c8319017214f43298051052624fa0d6c05915fa024c15b81eb06321a720b3c26f03e5036e2f980590d7a1a7c57e809300521b2434682f70b2e1ccc15b87c704ca09bc1388249024200a417b859715fa002406d89eb137e2834476892b0612) (ReplayFast.packedGroup 6 0x77e17285390dae05ec399419795ae45e20bdc2e50d66191c0e78166821319e417286d707060e140f981fb00920424630821f08f61cfc120865482130b940f986d707d21a7c106838707020e0c1c281d101ee08fc7a5822306de1acc17f9151180202dc9848743078a455a05bcabd14822b0455481df016d02fe18680b681670b9413781130cd618d429c83830702521c36b81431a1619e41c3800f00b20bdc0598105022e02fc02481fa817f1cf42cb86350be2187413782e50212065c17f831503e607ec37c80bf150621644a440bf870e0e142b481bd0d3e121c05f81c9006e05ec1a981df0ae2078c42d88a10e1e282c19a8ad083bf29041958ac0817f121c1c383850ad2077c3a3857d017e1c3c1a8834f113a228442d87e303c6199c14841e3870e0e041c1838526120f0c04241df95a228a45248abd06620b2413986e3054d065e13781eb032e09040b340bf8afa02fc466894100ee1ef205fc3070e1e225c44e93ff0fc64f3c05f8a2c832f0c8c39e85970d3e17c430e8ef10caa16ac35e8339056a07e401b817b150623544fc897d14f628d4053877282f705ec4ab895f12a6258c4a0830d0ae202da0bdc4870afe05ec03b87bd15622b4429280d882f723ac46688df11de0c4c05b41098be217b42318945021201dc4684143870e0c6c2c781eb05ee02cc08a81432b9e014caa981f88287002c23c8197048a033a089c387070217c41c185ed070a09bc335861d05ca016432181fb028605ec34d858b0a72521c27d8113088e0454048805282f70b940fd8219070217c41c2874d0da61b6464a80531c82175c0ff81eb01220c820a1c2e50bda07ec01c841104320e042f88383070a55040f582ff062e044c34d874d0db2325402985d70a4207fc0388c611c5e050c487894518ea295a0a1c00f023a17b42f8869b070e0e041c183850286077c142801f02f6078c9ae93611aea449a0f1c3870706132c9bc83c5270d05ee267817a83bf253c083891a82f70e040bd860305164b5a0bdc38107060a2c968414387020e0c0a191990c06464a0a1c143070e0e0c1c2817b234e46c48d690e9244e1144544417b870e0e0c1c283c5079a459475991a3234a008c03384c9212a253c55085490a962fd20a1c381070646748d483c52375044e1c3800f0702002c1c2858b0a7213ec22381170092025a084c9450f7a29a206dc5f10d7a1b4a02cc0db06320164172826f043255040f5405980b2003c08983d50a7a15041c28381028609ac0058057021209c407d877d0139042608985410a7a016402b800f07aa14e42eb80db06320e141c0814304d6002c04d81df27d2078c0bd828d05ae1b24084861d29a10a3602b83870702073417382b7051a19e44d4828504fe196216bc2e108b21b4c0e58679051a230447d893505a60b5a084c53d0a72150400783d50016026c9f4817b03c6077c02b85210bae0c641c383810be21b2436687231d5a1bb435e84590672072c0f5828d049226a408489968227036c089818685cf073414688c1133a23ec49a82c905af00fc57641099182151c084428d87020e0c390828d1632417a146c041008622d20efc00b0136015400783810706046c9f481e302f61d4c3d0838b15c6010446a417b801e046c02a89d1134a2344345803d121d044e089859700b20e041c3858d0c660e0c1f380db070a050c13586db0e721bcc0bd87111ee619ac0e58ef104920dcc13886d700aa1a7c0ef876b14ad077e02a81cb0be217b4173828d13a2118c4d289f511a229b452d830905a206ac245852303bd0a3629582d7051a121c24788d485cf15dc2b78a7a85af0e041c189c1035a27b2146c7450e5620e445788bd043706ac42d417b81b61bcc08987390b2e01641c083870b1a18cc1c183e7070a050c135800f0da21d3436c869f0f92046c17081cd070e0e0410d876b0f363ab429589a919a627044ce848706620362089c2f702261c4c38b86d906e619aa089c059001609ac1c2838102860bdc2ca809d070e1634007811d0c660e0c1f38113134a26bc4d489970ea624d4086807b20f1044e02c8381070e163400782f70b2a04742c3838307ce0e140a1826b0226276c4e8879f13c624e40869195232e152c8d0411381b60bdc2ca858700b2003c1c38385036e0e040a1838307ce163438082e9023a044c92687c114bd044e1c38381070a4b5496992dd22c6223c2a5810d12ad036e02c83850702050c13583870706036c1f386330b1a18f41f7811305ee161c38d87131ee619ac98481cb04e226dc4f18055036e1a42089c3ef00b20e141c08143070e036c2c6863d0c6609ac1c183e705ae0154138866b0e22044c99292d726da0bc44e681b71341044e1f780db0c6601641c1838107ce0b5c02a82710cd61c4408986d70e7a1f1c1c3858d02f60e140a1826b051a0d041a186550b561b3c50189b714f6278c54c89891582093418482d1090e15dc29585d285af036c1f7867900b20e141c08143070e163431e863302f60e0c15b927305ae1e1c57142d78b2e0e041c182d70c06416a16bc381070607841e589af13523dd47bc827f0d05044e02c83850702050c1c380db0b1a18f4319817b001e0b9c170811302360b5c146827f23310fbe02c8381070e036c2c6863307060f9c007874d0db2046c1f7458d8d1a163427c41438b22050a31ec0db0c66)))) (q (q (ReplayFast.packedGroup 6 0x58e260811f0212036c0b1810d06160b4c07a81e31bd2202c1e883c70776469a0b1cbc701ea381206dc10d0616036c07a81631be60e2c0ff84d682c7043418581a702c607e426a81ff8f4a20fa0fcc4ab0aca37d20f1c10d09ae465c41f851328de34820b1c48702c5036e08681a701b602fc5df8be102c70e2c757940d0a1a465a06dc10d034e1d1c33187bd113a159441d84d7071610745dd89751779035613781ff01aa3e6c0fc85a30e8a036c0d4810b01ea313c3418c4481eb3a8410f40db8e8a13040848b49168e2d4c5a2848707160d6436f8f8b2a0503560ff84c1023e035435581f90c8a32bc1dc81df027e158406d8b5116a61da45a240db8252042c89f850f228103566178c2d1686078c61940b785ca02f402c826f0cd618bc260869b0cda1b5c2e785d72ace19c471f8635073e02dc19181eb03e60c6c06a81cf0c92077c2b082d681ab1304137832303d60c6c08f866b0776173c3a0836f0c6a18741738163021a07e41958335184d02de17280bd00b209bc335862f09821a6c33686d70b9e175cab386711c7e18d406d856507763e6c05b831b0302035418a80f4816f0164137866b0c5e02f4260869b0cda0b9406d83bb1c7e1b5c2e785d70ce2559c2b286350c3a02dc07a80a105520c5216bc2d705c10c560fd8c6104450aa6260811f0c3a0d8415f81fb055232048d542e79656116207ace2f162a195205bc4c1023e240c203840d01aa03d4234800700a6058c068810d03f202dc9e788a928e6042c1ac8b52855300e401b810d098204240fc81ff0b46044c9e788ab0f260aa4243810b169109ae047805303f5036e17280bd00b209bc335862f09821a6c33686d70b9e175cab386711c7e18d41cf80db0e8219141b081df05ae0b9436b85d70b9e1584ab382e104d60602170c4c1023e45740858b51169232ac5a342d7898205a408f810d22b9077e2b2840681b7173c2eb826f0cd618d431784c1073e159406d4163a356180c8de40db8c3a07ec01c832105ae036c0ef816305ce0b820efc1df043e0b865f18bc109560e2c9b340db85ae036c1708be703c637da170c359112e22749ff8793279e14bc18a40db8642058c71d40bd84de19ac31a862f0016187417280590e9a1b4c36c8d0b0d3e175c2e7839f016619cc33a86af0d6215940fd8039017a0c6c0f5832301b60b84190c56f0af215dc70442e185ae0b840b18359112e22749ff87930e5a4f3c29786dd062b168c5ef4163860e4f3c45587930a5e2f8405f8be5177e12ac0b18112860f16742d18e2a85c30b8471d8beb05cf37ec71881a90aad0b861ac8681113a1e4c2978be317ce2f04255838b26c90b5e16b8bcd043e384216bc2d71c0a2f2c6cb86f10a5d0b5e0ef8bc9043f14bc83f835883bf16749e788a928e60d6206dc31b03d60c8c30e80db1bfe380c70085730b3a1b749e7830d28861c3206dc31b03d60c8c01c861d03be087c06d808f0301087e10f8e1f1c3a38845eb87470b3a06a4a24421f843e38947148bdd1b4616643a381a9059204a4426421f8b46044c9e781a906ae22a45ec8bdb28e61b7438641df8ae215f4711414f834a06a45b140bd84de19ac31a85d70b9e15940fd80390c5e0e7c30e8b57023e077c10f836f067a0c8c05e814f056f31246298c59061e31020a7c1f903fe168c08993cf11561e4c1548487185e2d240a78bf6855314bc5a3421f823e087c75682a903fd087e1538b4d1892314c62c8c4103520c3a0efc26f0cd607ec0ef8323043e07cc7a580f700a50a9e15383250656368a153cdcf066235ea0efc26f0cd6175c2e7856503be09ac3f88f4b02cd0a36185885e84d7087caa881f283bf18d45ab826f03f600e40ef826f03f600e430e826b06160434146816d0b464232146c1430616043442f8bea84d7050c185810d10be2f820ffcc4b18b62d3c0f18c4283f331445aa8c4718ca078e1c584c483bf04240ef81e31892314c62c80db0225078e08481e31c3e2f5c18981f883c7077c18581e303f30b4c66041e397ba2b845dc848f0225077e0d581a715e5050e340810d10b1044e2d180d88213042408985790af6313a089c1091892160470041098aee15f42bf8c5681b7121c2458b2e817f2f2c2438bbe817b06940d48ead16c502de2d185a916ca32b45858bfd195200fc5ff40b39f7e17da005c26f0cd60b9402c83850bda17c41c381130c6a02cc34d874d0da61b6464a817b0bae173c29080db0ac6003c08d8e450d3e003c08d85ed0be21a6c1c383810c3a2d5c0f180b71d5a002c55a8a6d15a22a14560892d0e8e121c05e400b801e002c13580bf279e0364454947306b229a42438a82817f0c8c195833706de080205bc00f0016295c5398aa1154a2a642a684870dba20e2059c26f0cd6044c31a838107060b9402c84c10a72521c68586d7028602cc2b685cd09ea160c0bd81df016e0ae40b340b785ca1b5c0f1869f0cf218743d880b70646554c19c81f900a604240ff874504d64f3c45488af28e60a344af8953017e2502146c663156229a45418abd090e14942ba426b8b3a16a44c441ff92c6041c49640b78f620b9436b83e90d3e19e4106838707020e0c1c281d1043e07ac1b781fb05fe014c05b8c0102124c24042801f274a1d0c3dc86cf100637940ff80350ec20fdc77c41ff87060e141cb921a83c70d0c0f982b90339) (ReplayFast.packedGroup 6 0x34f40f1824b05a61fbc9ff93cf0e5a16a436d86df196203046e4429184de187417280f481b3187413782e501ea06a43a2826f026e34f46f68d6905a6192470985a709024f4406c88b10afa160472c8dfd18a6095459982190122090c7c241df8c3a0b941918331066a07ac07a8d9f165635a206ac74517ae2eec5f083590af2225c45093ff01aa0d4419a8bf9172619245e840d58d3e4f3c39685a90b3a1b6c36f8b6517be2ebc060ce771c1e1592043c26f0cd6002c05e853d0a8214e429085cf016e187417280590bf21b2434d8e3f0432190c33880d5010e03040ff829117762f841ac8579112e22849ff82cd0c92077c5c982b717bd0b363a2865517a2090c5fc81a529c62d92148c26f0c3a19e40ff85f90c8614842e785d7059a35246f9830902160b5c32a8e170392369c148856f0aca38aa148c3310902169c16981a90e8a2fe438f94490fca51bc14882a302990b5e169810b061206a43a285210c92077c6b88e2b060e0cd4125856f1cb20d7c3fc883f293e135c1e7852e859b09bc07a42b7866a167436e873083ff38c407a8be281830164172800b016e09bc33580bd0a72150429e86c90bf2086404385cf1c7e1a6c06a83bb037a19c433c85210bae187406086490392090412181eb05fe07fc14682b705ae03d46fd8e3b1c36158408585a107e60b346ae42d781ea36ca15bc5a305520adc07a82a71b3a36ac08582d30ac205341f982cd8f1e209408442b781ea362a154c6ab06620b34094826b0fd60aaa146c28d05522e6c5df826b28860ada154c5a30552225c15b8ba717ca09ac2b088ad07e620a40848bd2856f15e438742a98b464ffc412826b173e2e941d584810ac20fcc22a428d97ce2fac1468bd50ac215e438785a1075612041f98555112d09ae35586ee83ff07ac17f856f095607e413581ff177e2e9c5e986ab07564dea0ffc1ff054f048409381290342325a135cdb317d604a40ff41f98b3212ac2b787470dce225c44e88a128e64ffc41d84d104d60a34153885b11ee3e4c1d58bd48183190c29085cf0c3a19540e781df018215bc2558599024607e43a386e7112e227445093ff10761344135828d054e216c01b8c831f710a9e1e083cd26ed0a3607a8bc084d7166436e86a70e5507e609184ab0ade07e413582bf06720d0c14681a902160b4c0ff84d5024e20ec6628c8b049618aa135c123095615bc09081ff17d62efc5cb8745054e0d6c154837104d50aa6255856f023e2d4c086897523620f248d242a78ade04840ff8b9704960cd43a2828d06e22d4c0d3810d0f4e0d7a146cb9704d707f45d941ff82160b4c26a8ae9029907e6255856f1712356469781a902160b4c3a2897509aa123c41f8b1d28de0df40a68c7f02420d0c05d81a082470bfc0f58339061a0c241808d248183030418683091a9903060608d7317ca38ec6a68335049606a416987450b461fbc9ff86a7279d030630e85790e1e225c9ff80f5172a2f9c19a85a30e621b7c0c38bb0810f09bc2e7866b0bf238fc34d80d50ce2190c33c861d010e072432a81df03c604dc0608d3f17b2388c7128d6b03521d1c16985a3066a092c72c83d71146048c331837118a904de18683091a81030609b81a9018104de5ee813717b50306137866b0cf218740fc8d431c5235bc3a386e705a6092c4518e5906460ccc15f80c1196907e62cc826f0e8a04dc6a08d6d05a60cd4125835f18d6527c6e6833906e20afc62b81211a4104de2cc826f0cd619e430e86dd0dce225c9ff874f0e620c8c19a82bf190e030609b80c083c7387c69e8e2117ae35a470e831103520b4c19a824b0b3a1b741eb41df8b9e175ca7e40c184de19ac2fc869b0caa17cc1a181df018200420efc5cf033d058e3a28d4117b635b4169833504961f9a043c26f0cd6190c7a581cf03f6538c09f805301ee021c0489515023e040a0a1c3ab015244b2084c3ab0902115206dc1270252324a06ac6471f36073a05ec26f05ca374c36b85f9017902de005826f0cd60b9431780d5016e14846e980bd0dad035613782e51d06325405ec66d016502de137866b0c5e002c1728059017a19e405b80d50d3638fc33686710dae175c2e7956701b6058c08f826f0cd618d430e81df028604245ee8bdb17722d345eb8bc5175a1d1436f85a3090e2fd2084c26f0cd618d4084862f073e18740f1830103f238046f78e2918ae387c243874506561aac2d1810711063684182807100ee0b9c6598b350caa02ec07b41f986020b4c3878897113a4ffc3c981f91c42314c6f686df020e46fc8d083d102a107e60fc8c5906561b7c2d1873083f3041c42c41e3821230ec6e78dbd1b9237346da830b0e8a168c387848728e623da0a1c26f0c8e3e6c0a141df8c6a078c3228f9b03be15848ae81f9020e30c462b8c3b0ed231520fccbdb175a2e843b48bd883c718d40f18b4d0dd22f5a0f1c635021218bc1cf861d0352078c083919f238e46f48c781f903fe216471441ff820e06a40ff86df1bde0f4414641ff9b7a37241878db483f30a9c17682e71b9e0cd46ad41e398b20adc1958c3a82c7035471f818681ab0b9434380b2816f02f433c826f0cd618d4317861d05ca0164260869b073e38fc33686712ace1b5c2eb85cf016e036c0c380d48287073c0f940db863609ac0c040d5898209bc08f810901aa036c0b181431795)) (q (ReplayFast.packedGroup 6 0x1af434f8029001a1b6c37c86f7067205cc090813b0a82086458183bd052257440b8824b051a069c5338aaf13222a4429283ab02123132146c92f12a2092c3f98943189a1494084424b8b6e092a0d3c291005217cc37b93bd001a1af404986f9067205cc09d854104322c0c1de869f0db616040b881a7049716ec2d185a7049629620d3d3bd0be61be437b86bd0672003404981730276150410c802916060ef40b88581034e0a443a281210d3e06d436d828d054f0cdc62688af0f5e064c0508b36851b26144bf828d12ed05c604985f30bde126c36c817107321a6a148c0290be61bdc9de800d0d7a024c37c833902e604ec2a0821916060ef4090869f1566264c5678a930b4a06943a382f329360db417f831713d625842c0828d14d6126c52689bf05a206dc148878d15460e640b842918c3a1884a678ac6851b14941d584810fbe1fd2141c967066e25ba137c6230c4a2b120bcc82b22da05e497b41ad836a26e453081ad13c9092e545897f1526149441c4219a77a17cc37c86bd0672024c0b986f7293617bc321800d027615040da800905e60db410c866b092e1294120c0c9166d086601481b518de4f4c12385ab08ca0bda0ffc57d0afe25720fcc74b0e922b0a0f2c5af1ccd078e37e85ad0df1072619c82bc817b1a1405e88f0830b0614543812b120905ee302927282e314f41f341638b0a16ac9fe4151a42a487c22890f4829f1aac1aa826a827f1a4482f81d9208504de83682172229048e21785fb0f7e14dc1d341138d663e6a07ac2f50775036e2e881e480d301a407295ba81b3018c9cf40d5819255a4065401d870e0072060c3e50bd2057c07b81ed00ad02fe00b93f2817b075c0f0917a816f4bbc14192c6810f021c8a2920d0996488a043c0f52282133c904403783c2011a005c05905ca09bc335861d001602dc05e85d70b9e148429c85410a7a021c369869f02f6030406c85a3026e06f41dd80bf006e19240e4824104861af465e86750166068406a814f01b62e845e78bb916c609ac1d5812b021322ac421851e81b70aa406d8d9b1926361419b84810756044c9098705242d03560f582ff01a903d626684c92279035607a868103f20a32059c19f027d00de05f813705ca1b4c06080d90b461a7c05e853d0a8214e4290861d04de035459686b102460ad405981eb0c5a3c9401c8037021215e43a280f506b2225c45093ff10b64f3c19a8b8d090e2e3a084c5a30e8a04245c88d611ac60b4c2be84870b9623dc089946f28e60cdc19581510e1a321c6ad81070dba39dc18b8c5482131d1419a93cf115e22c40b1824b1cb20b4c5e281091771058e6998d29021315f45f640bf817a14f409b81bd05ca1b4c06080d90b461a7c2a085390a42173c137817101aa2cb43588123056a02cc3168f25007200dc0b180a1017e35046b68335049631a205fc0bd0a4214e42a0853d05ca1b4c34f80c101b2173c09b817104de035435880b30c5a3c9401b80bf0072042c084852e82c7148405f85a30b9e06840b181e3279e0cdc19a8c8a82c7058c0938cb283c722ac3c9852e817f2f6c5e58b97017e15dc19a811282e306f42d18649039209041218171066209ac15488ab0fd20b241558121025606845b641719b422e9c6ce8d8b054e0b4c08583ab029a147c420878e826f0b940b3410985ca09bc369869f01b203042d1878f27fe4f3c19181eb06560cd41a68791279603546868d5f0d620c5c0598c290c5a15ec0b8807b1acd036617286d3018205ec34f80bd0a7a150429c85210b9e09bc06c8beb1bf638a40d4810b0212035435880b30bf618b479281f31c2200e45968487071614bc3c887950f26502c40783d30aee134c288850b1db2214a084c6491c3616841d581090f1e2094420812d067e147c0508db30242049c1a081a119890426085852f1aba00e49d08db281b30b9436980c102f602f429e85410a72148430e874701b22f745e085790d020d6444e88a1101a20ec084864907722f542d083ab09023e7c42d410985ca1b4c0bd80bd0a8214f45e0853917ba148413780d50d6202cc2fd862d1e4a07cc5e68039165a0e2c1e984d10a22483206cc74705ca1b4c060817b017a14f429c852104de0a4409b8d431be2036406a8d6f0d62092c059862d1e4a07cc7018039165a0ad42be848703d604242cc85a51c4a31b465a410985a606a42e587f928de0c9c0a88dcf020e0c5c62c40d9817a14f429c817b1be22a8c34f85210b9e175c30e826f05ca192470a85a101b238940f1857d1c0618b410c80b327d6072433a8da30ac20cfc1f98845105204220f1c481075616840d4874711ee1fd4a39882510821c3408485190db60fcc254856081b312041d585a103521d1c2b988f70fea51cc41288410e1a04242a5851881ab073c10c40c182f602f42a085390c3a09bc17280c103fe3882060c69f017a14f42a085390a42173c2eb861d04de0b9406a80c11c3e03641918331066a07ac6d38b2b1ae103666a481e301b232da0f1c2d30612042c0d487450b524f3c45588b10f263964297814d049600e40928d712742369a06cc2d302161d1413780d91ae219241a38e1727a222ac3c9814d03bf04840ce40d985a6352418481a904960d7ca4f8ea10a5d030630e80bd0bae173c29085390a8214f406a81a90e8a1ca434f826f03be03641178291026e) (q (ReplayFast.packedGroup 6 0x5b60d28a4b141a2b344df8749016f093463995b6813f0424025800d027605040da82df057a0d8401485f3034e1be439386ff0392049407e809f016e143c0b4c16904fe0a048d441698ef2459204fc0fd001a04ec0ac809f015d02de2e080b704fe170204fc5f3001a04ec0f484bb0bde51e404f83e308720e8a092c1090c0e04940848059009600a42f981b502d20b040e983bb077a086c10c809302da1b5417a95670dee1c4423381852402229c8fd421b8d421a945154219959a1aac51241d3836a0b048fc81d3030a28ac3509567144905a60928109009617cc00681b50d12050409d82df034e0af437c86ff06c20d942a281c9258605a450686a1140e2bbc3889333044a08544e14169836a4bf40148237223a195423c8465089a11c417b932f02ae056403383ff2306179482941258212012c2f9800d024a08643448141027627fc16f81a70df228f40fe816913b908665598029036a0b0450e86a303a62ab41dd83bd08e60bd20e9c1b523f20a9497e416d877614f412041258c0e0426084804b24d1042602c804b001a0424092821903a60ba400685f30976259c0da86db058205b45158a1b143a061462688af0f5e504c10d85110956287c0e481892629086e0da818926310866025800d052a05040da8800824b003402581b5024a0a540a0880082e3245c90f412580960494949804b021217cc37f8125001a00a42fa8171122e50e20e4c3bb0a7e09020b8c04b02e10496084804b024a17bc921801b004642749dc9278824b016402581b50db6490c92b8125038e08dc14191dd0d122832092c5f30dfe012c006810909764a740da92570a8a01644b380090db644242359287024a2da43d788af189a28ac16086891129049652595090505042602c8967009617cc36d812503921be410c8a2b143a313445588af11624ffca0a87af141e28640c28301066e1d140d294130142086c16382e3272239641198108843714ec5af8a250a4e0b5492182810d8508662f981c90df20164025800d036a1b6c16081210d1204ec16f853b057a2d7c1918967034a06d4141818f156628345258acd0f56524c3a48527282a0c0416a87ef0d8608c414092be8393012c00681c903a708640a041c985d2049402c8967009606d436d82c11456313445787af282605c40c4c063296d05c60da925682db259c0da82c11456313445787af066e47dc0c980a1046e05c44f7412580b2012c006829502820494559812b23b904964b386db189a22a49e58283098206d4092812b053e247495f827f050209e446c931d09d213dc08a83ad261e25440c4857f02d905c60da833b1a320bca02cc04b036a1b6c4c2899304360b044b883310d562b2c455879304a6016447a8a870a52357413f91ec80b3012c4c980591302086c1258253130a1b6c0da82c112e20cc456588b10d561d142f9853b0592074c14f81c9257e3d7c98a828104f209040b88e590dee391c124820f063252220e9c1b5058225c41648ee923ee47b413c8e590462083c0e9896d12d225941718d54839326140da82c112e21aac14f8511257e072413f828111b213a40b84253930a06d416089710d5649a2125c9850db6264c02581b504360b044b88331159622c435587450be6003400486f90402477454388f506020b241398f6f260e4b3c72c8249041e074c4b4896515fa319c024898b04ba22ea120c0291025086e02585f3001a00243448141027625b416f81a70df208040fe896902d32bf432740599326261402585f3001a06d426084bb02d2016437f8987095607241608219a832069a0e4c985001a06d40a089710d564d2498c829f244905a64c98985009617cc00686f9132205a404981a7028225c43558681098217cc2f7869b02e1069e0da81c882d3264426089850be600342f781b50d26263c33d86a102d205c44ad814082e34d5c0da931d058248bc14f897082d300340da813b11ea0b04543922e80b300344c2899300121b6c3798201065601644c786a116c222aca0a892080b3264c0068985009606d402c86ab12e20b04ab3813a80b3003400486f30402012c02c814112e209cc9028a872ace23d202cc6db132626142d1800d00121bcc100832b0e5e22bc2918745009606d4160813b0a8221842d5802916060bdc4bd847d093215dc10d88ba8097012c0b893bd012617cc35e80290bea003402c834102e604ec2a081690b560bdc22e9439001a069c09d41698be61af40b880590682553c37f4059809605c49de8c6f092e0162025d3bd02e2024c2f986bd00961bfc18c865508b24f4a025c5f30d7a012c1a086548213266410c825b04a6281457e89c2809705c437993bd012617cc35e869f036a1b6c0b98121009604244b382a702d108664f895b7133105a65258961063e4f4c57e8459021f27ac0fe8a0c82134ef40b880930be61af434f800d00121b6c1008985132624bc19585a3063e1cbc0f593ff0212259443993d2821309243a2832b2b6e06ac437810f117609c44c5404b801a17cc35e93bd012605cc09d812102e21bcc34f86db02d20424025811d034f15040498b86809706d40048ce500960902084c1091566264c5258a9314d6169419483ab0a4a063c28f88430f55042612581a702120a0c4bb41a785062612084c00d00121494141820112fe0cac1d581090e5d05c69de80930be6) (ReplayFast.packedGroup 6 0x1c32073c0e712da02ac45d40e7815a02a4463409fa3e211448784055812603ca027c4a509420152025c04b0e6a039c12581a702960134a9285df013e012c0da82c1030a03ac1718165009e0124153812b1422232415484970286285a154ca11144a06d451181f30c2a098498d9133046e27ba153c1b512e2263c4bb80f313161854154931a81e706d40b340eb836a0b0415380eb007203cc4b8898f059e149c155896d037e0934210931b1316186c250897685570b3c0da8349048e191c124898b0c2e1084154c29f269d03ce01c81b50256289429382a901e627bc1a482470c96191c1318a171446232430b80a90d2d03ce01c822f05560bfc39d81eb0cd203cc328849500a90aae126833305b21d240d2847d0eaa39643b6888916b21b1446484a514450aa60d281b506e60dac9c882a913dd03ae0da82c1054e177c0b2837306d64e4407581a5025627bc51282a986660aa44e381b7257e08dc88b42a988fa17bc11182250c3a10ec332863b14461bb44468301141d03ae0da897112da16e40df92bf03c24c6a073c24b034e0134a9285df013e012c2f781b50012128c1488cbb08ca08f432382c101920614075849f01ce05940fa83a3180a0dac11282a7055604ac4bb897f055225a2155c1b5142e28444e382a98756255439042a7933604ac4b242a38e6a012a148c009018e1264067424b809a012c0d3814b2a4a1cd432e41a7809600340d3414b809600340da869f02960504428813a82971a7c026952508fa027c02585f3001a06d4160824b09523c5476184bb0dd61bd40a581850a2e1454284829124ba1b6c1518a270e8e24f45fa88a724f90a4608a941706d6532a0a5c69f0d5a06d4160800912e2283c0a58a170c9612644f788c9018e029c876414b92e20ca40da829121da02b40a5429192e2169400480a10946064c50887ab0a4a0eac421851a84971a7c0da804d2a4a0a4404f414b815227bc464834900b3098c123404d813e17cc00681b500b20504026814b0776092c2a081e90d720a2c304828c854b17cc00681e9036a0a46304828a851b17cc2a086b9036a00340f483bb051617842f7853b284a17cc00681e90066182c973937b26be4cdca878023053e4dd45088a1b00ce0e2c25593aa85171e0414593150a224c62125c24b00950a2e28985172621077615082a503b9052e026804b005214fc0a54283836a1e042df85e0849700a40a54233a4060a84917414b8e720bda026c09f00b206140068141009600a42f985ef036a0134049814b0e6e0bdc3648d230a7a12eca12811b03aa021c0fa82311359052e0498185001a05042f985ef036a3a0c1c786d7077614e43c0942503aa07d4118814b13462c3c80441d5836a4be20a5c1b503ea08c44cd88f91346052c15087c5078e483a026c09f00b2061400681410be606d435c81d5009a07d44cd8965137623e429386a5059e48148fb91ed04661e3c13f814c84671694420860b0a3d01362f980590d72027c0c2800d028206d402691f70c0247d2026c5f300b21ae404f8185001a05042ec803903aa016404f8185001a0504025824b04a609c40ee82a112e22414512899b0b4a14a416d8929009a1e14119427180520f8463d4253801a3b0c3da80ae849701640ea824b013e06140068141009617cc2f783bb04a647e428791fd1d861bac057869509ba480c145913a84a700241508971120a2894508827f0502211c30a8a230c8e19144f780cf142e02b4a7d424b807217cc35c809f030a00340a0804b0bde47b48f191e9054225c44828a251336169429482db12521b043c791eb292608cc02683bb27761a548f386eb1d8508ce4b881b5001223249da89ef0692192c13080c9048d07562f980590d72027c0c2800d0282012c00481d10462015c11981d523da478c8f482a1144a185c51186450c8e27bc067823721dd07560068141030a08c401c85f30d7207640ea922b23fe0a844b88905144a14a4494949f110e0a043634233801a01640a0809f009600a40da823318f60bdc3c085ad1d8508ce0da83e10f6a1e02118c1b50b36092c1194185830a2a1c47a4059809600340da823105be04ec02c424b83ae0fea120c96d024e2402119c1b50b3647840ed91e88463012c1a280290be600342f781b505760af409d87370d660bdc0ab853f03d214ec0ac83bb284a138434c81d3137626b44d1875d050a19fc0238ddb07a246720e9c5ef0be61a64a1281b503a60a143908a5483a717bc2f98699006e1d7204fc04b001a027c0d3c141036a0d1409d82df0e6a0af20b6c1b502da076c0f0910c82db06d488981d72235027e0258735013d049614f82a324ad027e0da82c1143a04941fc809e824b06d41608a1d013e043e8e582a123b90426126825b13fe191c555409f836a49a48e682a5248d016639a82c08097012c084809f00b22acc0da82c10d52287202cc059013e2acc19b89670db6048408740b794961a84522409f824a0424025809f0d4e06d4160821b043228ac15082a3036a4784049800d04fe23641ea86d6813f01644b3804b0be600340da86db02421a240a0813b05be069c15e86f906460d841b2809f0e22089405b810f831e1ebc5b540b7821e292a04fc1b5009600340a0813b05be0af41b28323034e1a24090810900b2259c0d28aef013e07c40b687450d42291450380b71375))))) (q (q (q (ReplayFast.packedGroup 6 0x4441b583732a4a177c23e800900ee050c038809b045a0834546828f0b42069a0a1c411035600a42f78c0504461c9c0a1857d054f21542d089d7151a01e4116411586d60dcc555822d00e201e411189dc80ef00a429385350a5a2aac48e8a95045a13f4038807700f20454111893685073ed40254155801a055408d40df8112092c075804b069603b41b583730212037c4e98a7d044a088c30e80710ad6091e0508fb481bf21d4320886b104a11f4249849b0ca24e4405080df01c209bc4d840e1836a091a06fc36b06e6096406f80e100e2010411189ce821321b4a3988750c82092c025834b01da0444075836b08fa00a40da86db04aa0424249849b0ca24e4405080df01c201c403a803903ea06044998041128509be4d5812d1345042610680290bde002453e809b0c7e1c9c540862106221e2438689470ae639b453c40898496012c1a580ed022203ac1b583730052022455593c10e0e185430e8a59044a1c9c24d89dd04de29d2044c24b00960d2c2e880ed022203ac1b583730bbe149c084808905060894111861d06fe1c1c53e428393ca274c9e0849b0c2a273a044c36b08fa00a412a808927821c1c6a886150c3a1c9c540849b14cd022623e81b514fa124c24d8651151a29849c883ab014202244dc824785c6014c0fa4109849603ac04981f900960d2c076811106d60dcc23e80290bde06d400486db08220424153820d04aa01e4141809b0c7e227c393876d04de037c38390b5014208dc1238a04854f10441b5837300520a3c383861f0c3a089439389e8851f0dac1b985ef13ca2adc3ec82248507104401485ef0012083403c809b0c7e1c9c1378707215a2b14108857d0e19042620881ab2a4a11f401485f3001a17bc00485450b3215c425f951d10aa2084141820d00f2026c31f8a530e4e0424137838908490a0e01482830c3a089439389e50c3e27a2141c5710bbe11f4014870713ca088c038842508460e241fa84f9151a2a6c24a838b14c1092e075809303f2012c1a585d101da04441b583730bbe11f42f786db11ba239447385270506230c11282230c3a0dfc31d88d30dd623842cc8571049621d453887970cb60d7446386152722192c38580a1034d092e04988e70a4e07e423e885b14de0d5c45982df05c6092c45f42838126239c472836b08fa00a42f7820d04ae0a0c47487270c3a18fc32f8493093621ac32888d7119e20949c880a102590a0e31083111aa221b4a39867d0e1103b625280ec8223012c00481110197125c32380cb1f69042603c8ae7021108a646e88c311ae233c0efc3ab14a5044633c80eb01260b1c1b583732a4a11f42f9800d03be1bac38884bf044a044446e88e511ce230c293825703ee185c45f82dd05c6232409e88b3025304a414141f78ea21b1a088c1df0e221bac02581110cf203ac025834b06d60dcc112828f0356024c0fc82c72a4a012c11482a90a4e0a9c0fb8a23148627943528301064a095442b41f7851e0b1c04982a90a4e07e423e825d05561a943618885111221c433087070c2a09740d581f713960c041928e5883ef07dc31182b79466126c51742ab8ba200344cd82e302c10aa60fc8a25158629140fb89e6854f0a745118a4313ca09cc35281b7259d08a61b58373044a0024a8e82dd05be12d411489b913ca248c0db803d055108a60da82c102420b7c16e836b06e6089404982c704ba08a414e89e7036e0a9a14ec5270c2e0a743634229896a024c1b9847d036a26ec4da88f90a4e166415582290f06124c050959c855706ac04981f908fa0aaa153c2dd05be12d40d580092a3a024c0fc847d054e26ec4da88f90a4e166415482ab8a6600fc32889ab13464e4424d80a1034e269a154d03d2066229c81c42a7836a0a9c492803d168240aa153c5270c2e2fbc14ec60d27810a3e04981f9058e2ab45558a3d13ba07dc50e82dd05be26c425a891d0c2e06dc01e903683ef0c0c12e81ab04e62c5c6ab887127f61c1c10a828e83bf03ac04981658be617bc34a40ed893203b405c8650828717bc31f8ac511d22a040a189e881d7012c0758fb4828701e43118a530213438c28790da81db06d424c80590ca103ae2ef86d7028606d4025834b057a549423e80a108ca03b40f981eb05fe052c32380b901d6287455689b11556237416781090c2e07dc0d5829c81d707e40da816501d6289456188e72626077a14ed3c90d2e0a742de42a38eda20a443880df08ae106c38341df836a077c92b81ab04b60b2c0ec81db259e209c14c953483bf06d40ef40eb88fa092c0758a1705462a32125c2d9036a232447286a50c2e096c7e4931b29024d3a075c47d01d6126c1258a1114c20a8e35281f6849709641d5808883ef06d40fb40eb836a002420580eb142a092c53e40eb8356168429385d108fa00a436d81a705461bac2b184a9054e1a9451180eb144d0a9e29395390a3a15f44208ac510fa1b12151c1b5143e2adc125c6a503ef185c0efd31b25e6075c34b416583f211f436d899b137626ac4dc88bf0a4e1a942d081ab02ca126c4d380eb137a069c37589b4834f2c1c2b8942e82cb268c13383ab26f9052e23280090196129432840ed88ca002407641438ba2012c1a581de81db08f407680ca81e70a7c96781d9269d01360fb858115b5012e02685df0096024c15186d681d715f43a5861f2a06) (ReplayFast.packedGroup 6 0x76411b8998813717cc2f787110d290246006813d155a287454a867f09c623ca044c129144a286c33f810b2352451428b91c280f7003409e85f30d7206d448e892512322414145867f0d4a4dfc9c48511046501de1b9804f0cd601dc1b58373044a024c1b1804f009600a42f9800d01121c9c12585b529aa50fc0c0819f0df60bdc0b086fd020a137403880cb02aa14849c7853709da1ffc2b18903012201ec45f88f9132a268c12a886881130dac1b1804b001a022416e94d5022a0582044c0930cf201dc1b58373044a17cc2f786950d3202241de809b00ae03ac0f8892701260b1c088816701da1b1c5558a61151a248c44280430902203c07441678a4e14c452c4111877a2ab4532892502ee010c83140ed81da29444eb887b036e0ab2076c2c7090607da075c093058e23e44d58995137626e4133848304ae14d40fb409b809e14dc1f384f70ef902262f785f301261a6403b836b06e60894027804b005216cc17b83750a4213bc9c785370306015c06f8071035a01ec47c899504ce268c45f8257007e21a4571827f20a901ee02b81b5052603b40da8403163209a203bc36b06e60894049804f009600a42f985ef036a002403b80890b660bdc03d824b0e4e1a641ba853700ae037c335809703be0a4c22580791fc901ee0448077009e012c03d8645005216cc17b809b0a6e003408b836b00521c9c1b98225036a05e464c8099017a014405d8fb481370dac01487270b660bdc290800d022e0dcc11280570cd6026c06f82930eb9037e05d952c8137024c16389bb126626f41338c9910c501ee0278029009602242d982f700ee0dac1b9822501260d8c2f985ef00121a6429b819d033e015c06580bb0cd6025c238807b00f2426404d829301d6269a04dcfe3114e3fa2044c00d022e01dc1b58373044a024c1638363009e012c01485f30bde00241de94d501be19e434a8699022a0bdc0cf83750a6e015c33581ad1f2e1bac2078651088a02e404d81110452022453f829d14e904562f985af0b6a1bfa06fc04b06d6535403b8373044a013c01485f30e4e092c0f18fb505ee19ac06f40e181260b1c4a68a9f153a160433e887e81bf003408b81b50ca202e402881790eba326414980bd0a6e0266271822b123101de1b5804b06c617cc03b85af0b6a0bcc37f40778096013c006807701320b7409e8363036a068407281f481330dcc07b80b90176511a03bc00d022e0b7409e85f301261ae41b58373044a0d8c027804b0012025c03b85b3034201ec03c86fb03fe431c858827f210901ee0148b6680ef00241b58373044a025c1b1804f009600a403b8449081e15740ce4077877a00241b58373044a025c2f980930d72012c0da80790df607fc85b860b21a5013e0258029001a00242e880770436125c24e84a509420454027807b06c60dac1258afb0e4e026c1238079013221cc0b0409980a654940da808905263f84a418fde80f7086c334849700ee012c03d80990e2a0a2204cc07b0cf2086c25284a1022a1274004849700ee549402585f30db61be419e95d12936026403c80e115ee037a03dc21b0cd21294250804f00a6508c08a849d0bde0e8c0048497081601dc2ef85d1009600a42fa85f3001a01ec37c86f7067a5744a1c81170a0501ee25284a100a6127424b9525005200340048afd0e4e026c18f807b0112045c102875c809f086c08a849d094a01dc025802905060a3c1538afd0e4e0c7c03c849d0012129404d84a1092e54942f981b502ce1d3402780890d6a08640ff90df1fd2078485842a7851e086c252849d00ee012c2f980090df21bdc19e95d1293639dc04c8079026a1d3435e81ff218e42c414090e4851f0a0c10d8009093a125c20580770ba200a42fa85f3001a06d414786f72872158c0b38c77009e398a147c283043619a403b804b0e2a125c144d51303d50a0e08a821b0942129424e849700ee549401485f3036a00241b9836b01260b7c17182250d6a07fc04d808904961c9c1238079216242dc0ec90de84970dac1b18c8c822b199410d407b822a245203cc07900f6274a123c0290be6060438a83170df1086e03b85d10096193c326846529c508660da83431fad07fe0ff8219155907fe10d8ab30d4628720fcc343151d07c60f88ac30c3229920f8c6170c3629820efc5f30d6a26fc4dd88bf136223e413389a30d4200fc83440778e6a01da0a1c6171131045648e890d03be23f201ec03d0f0504460da81f50bde18fc03d909901d602f41778937020e23f2075c9b90c46265203dc07900f624da03cc07900ea03aa03cc8b700f2251a084c2890426085484040eda092182c83140eb91a601ee4bc807b1185037e11380df152101260da826d009207c2070c9370fe6294a06fcaaf13d2077c53340cb8be63272044c9b1132a26ac0ef89a280ef012c1a5800901da032c025824701d6024c03b8ac304960dac1b9808913ce0894111861d00e215aa044c0eb012601dc561824b00960d2c076808914fe042424d93c114ca03847328266811301e4311856a80ef092c0d580eb012607e4025834b01da0dac1b985df08fa00a40068009011221d4438864101be104414180a108ca129c08a80770a4e3b0c2ad86eb044a026c0c081ff054d01de075824b011221d432080df0506028408a804b0296119420888710356024c0fc834b01da)) (q (ReplayFast.packedGroup 6 0x59606e807f24d9058e07f927082c3037487d415f81ba496a0a7c5eb029d056e06e914e82ab0ba42a28072829f44ac39a910f00e5053606e92728293019ca7841398aa60bda09bc66f1bc503f61de80fd02a604a62d980d0822f0d0ca8240f181e21c1a08ac2b90281044619a8c68821f017c0a440e98a4603a2086d51b1c7d042e092810e8183177c060402b8b46053a00cc0190055041e1ed8cb8809b0c4c02640fb80ce4e7a076c6bb0fd9039e1a18c7081cb19dc63c40e186862c32007c00f1011029e0118394813b1614581409782020e82030c41b00c2152c9d5409583f607d416e81ce812316ac200408f868e0d0409c40898422396203dc13704260854838407980a6138203bc29f031101660f88266809f039c4bf88d7014e27ea025c9731196029c4f84043836a016201cc029001a06d4025804f007201dc17b80790086150429e853900f60eec1a182bd006f1b2401b4043809e00a403b82f70072012c65d80df0086022403d815702be1bec048407b80f201dc02580290be60034068813d00f5022603c804f005201dc17b804b0be6003429f8be901a201ee37d9579011e11c4ac44043809600e465d80df00f2013c014807705ee003404480430a7e14dc5f481610df655e407683610b1201ea044c04b007232ec06f8079009e00a403b82f70be600342f7808902ca1c54a6a86990a76034409e84710df65622044c5f3001a17bc047813d01c214ec3be86928087012c01c8cbb01be01e4027802900ee0bdc021808f01c250fc3be83170111023e37d95130339022602183bb009600e465d80df00f2013c014807705ee17cc00686f90dfa0d2c37d8fb50ac605840ac80e101d6240c29d84e102fa025421b81d30cd60392021c07900ee012c01485f30086022437c86fd1f6a11c42b1408980860eec02580391976037c03c804f005201dc17b85f50be600342f78009067a55e4a20949b033e05840ac8471017614ec27094e9012e1bdc1d281d30c8a190c072404380961df402183bb009600e465d80df00f2013c014807705ee17bc04e8543284a02240ac84e10eba074c047899b04e6267a04ec079009e00a403b82f7009617cc00685ef0a7613fc09e83a30df6058c37f4079809e00a403b82f70072012c2f9800d001212ec0f484db09ba14e465d80df027a058437d957906c20d1c32781ff0df21624393865515fa18c404e95b500f24272079c169266a062c9614047869615043598160806f046c0ea81b503ea17bca12875d011e05a40238a55006e26b2023c1b5050a372c02383cb134503b62f9804b0df601dcabc86ff0336013c01482f70bea00349c7846b287102460ff854109c206d41468aad143a29644d884530c3603cc98d4089809e00a403b82f70a76150401c804b01be02242f785f30d322ab450e8951152a043433f88f281130a94146407b8be61ae403d8089012103ae004823d298103a62b78b4a81cb32640bc40e1877a17cc00685ef027a2fa42a0853b02b2055ca1284e10d32074c4d889a3135624cc4d683ab021a05a410e40df836a562a04dc69f0a8208640ff4077809617cc2d785b5022a1bdc021c33d2a9d00e601c836b06c6013c025802929aa045417b815b033900e6049836b06e60d8c027804b0052003403b94d5022a0bdc0b082dd013600e402b85430086101420480fb019b1d7403ac293117e11d447c40438126012c1b1800d06d6535408a816105ba00e402b83bb00ee026c027802905ee010c26e943f0eba023c03a88f9134624cc0b481070796011c21e4075836a02f401b890d020e250a01bc1b5006e1c82021c093009e00a4025836b29aa045417b80390a860d8c006816105ba015c1dd807701360674090819f014214842f984ff020a045c98b80750ac61bf4021808f0d1e278459289a2811f06d458785bd1345010e1dd82c706e60334070804311f226c44d1814d007e1e3c45f882501be09ba021c09300ae0eec1b981b50526037c0478bf110f604443a480e500861c840db88fc81cb17cc2f78a59121a118c52e85a1035211fc0d340e1836a03840f081db246103864d183cb07a249b2066c057191d01d6006804b06c60daca6a8115012601dc04d804f00520bdc01c854309fe4c5cab1819e807301dc025836306d6535408a819f009e00a42f982530072092c37f85631206058c066403980520dac0258363001a535408a8161009e0bdc29b811b287e094c049807701360b74290819f058e0dcc72480e10dd606bc03a83eb01d200e402880e50446111c5ab80eb008e0a1203ac5370bde0e9c31c807481d3003408d82c706d60dcc01483eb0072014405c80e50446111c0748b5701d60a140ec869d132a24cc085830904263d72075c919129a026418589831eb90386025836306d6535408a819f1c9201dc006816105ba024c014804f05ee14dc08d943f04a6026c30e83730be61b6c37e85631206048c21b83eb044600e402880b901d203b407580e081db23e44d6821f137903a60da8f8301d103ae0ec828501d328e44ec81fd13f9038600685370236148436580e901c101d600685370236024c1b583730bde0e9c1f288b9088203ec7a681b5013202f44dd89ad117e24cc33f8075210503a60da8f83050a076402340cb836a032c4d68a9d13fa2a6c30b8047257608dc88940cb836a0a147c1804721ce) (q (ReplayFast.packedGroup 6 0x3dc06d84a9009e00e401485f3001a06d425f83bd0ace08cc2d686551a324e443268459020a182c04f4105801a0024545850715262454294802a81ef036c0278039005203dc2b385e3020a08ca09fc24113fd041606d80f3009e0a2401c81b505e24a548859259046e114405e814d13f503de58d80da81e717cc00694e1097d036e02780cd813201de01c81870ad228fc03c8289019a477c03b910a819b033488081f723a903362a591d300ee43fa04cc079051200e4178828723be442c0e38023002e081481482c5050901e601c85690512061c0da91792a3e28fa027c04f00f200e400483bd081e00a42b285ad0b9e174420586550c9a0994153404f8012102c04c8053081e00a401c80790aca1744027826d01ee10dc2d68f96817b2a1c14f8185174502660278039001201e420780290aca16b40da8ca70ca9013e01c800900f2103c01485650b5a102c02b804f048e1952027c07500ae00e40048079001a103c01485650b5e0ef42e781b5019a0514a7a8feb009e026468c931701790266014800d020a13eca758098819b002406d840e80f30024207840b0072061c01481b50ab2033417b822306d2127c1dc805300f201d40798c89040a04fc4cf40f38072061c517829d127d02f60da80bd1ffa3fec7258ff8819b13742f9800d05561ed41dc80390012103c2ac828301e608cc2ef82890be600340da84bb0a7209cc15682c10f521ad41a282bb05ba015ca9680cc855b1fec50b40f38f6a0ee401c8187145e28dc15680f3075628f2156c5f3001a0aae26d84ba8553089c4e542a787ce10bc9f842a5893a19320d6c009092a06b214ec039040e0de457a8aeb044e5562149c03904260854575875715e90a3e2398232851b00e401485ab0acd0a2645281b5248d0a163058232850717cc00681e901a204ea10dc1b50435082e033820a84eb1ad471686bc84df411c83281d9206909a625082f682ef101c22e817684cf125417e408d88be02320d3c4e701fe069c1d3426380d6051212bc0391189046608c814084ab19d425b8399077508ae11584e701fe16142d5943884a716142c584b884970bdc29c885c848f127c8754233a4ba0bc4944422b89ce03fc25c416f89ca19c425b40a5862615cc06b80a502dd089607f811c844710b4213421f8a8a515a10ec43907c61dba10dc6711bc5085e65286bc83e319d4a4a413f827e1a440f881e12615036e2d680da8273156409c421184124edc7ec4207886610a417b4205a4f607f6178925a83ef0bc403b41f183ae1a420f1c207042e085485241df80ce005cab941db80be4e6405f41d58426017c3dd8767100d04c62a582f102620bc42a5947f0d52370a0dec66f0e2a1a520dbd2790c0249ca0d9c261271901b60368903035e11c42c280cf032a15920d6d39d0a6e0bda0d0c2150f95067e0d0819f214506860cf81ad0bf243140d09097035a06cc0cf85fb217206dc2fc807f0bd618148598c851c924224837802d291e008c05388050eca375c03290bc836f01fc2f584c1099212ec85f41b3a12e067c30090c6835b067c86141a1833e430430190ba833f06840cf8023211d067e86c8281033d06860d090990bf2426a0d0c2810341069e2f584ba8343425c3019099212e43642fc90af00fe429c0d990ab09923c8c30290a103421d942f585f900fe3924300906d216200b4642908683433924031906c831713240c5419fa19a43842fd90ce816b015c02880b504c61e720c5c4af105a3f2c7b4418380fe06ca0bec03927d505e601194b8821f01fc0358f5882071d6c3b28817100a536a076c5251c9d03762fc869b0c86130474c40bf821e3aac69c408d88de0bda03fc07f01da02fc91e80bf246602fc96f8dd7017e48e404680dd017e55c40819245114e4374921408d817e023491940ed817e48da046c0bf00fe48dc05f80ed0bfa490404680ff017e0bea081c0670a96170c3e787dd11c60522046cdd70242037405f80ed0bfa040c9208179247a48e403386012486023492692450b861c0c17888930dc905e605f9464829b1ea4acd40dd817e037405840bf817e0534ad1417788da0bda05fc14d01da17ec93280bf029a03b41629016817f0534931814d1bae39249e387b902ee02fc87c417780ce018c88f416987b60eea0b2c19b0b660ef20b0c2e31f7905361408161037a053408280ed0bfa01fc94284c70bf64aa40b28dd71c92514c75382c5204905961408f2d01d902ce2f5912b272a392435e874d0e7e02ca0b0c28101da17f495180ed0bfa18420afd29b01fe456a0add44d2519047e1629026811b03b41ec912b0812375c07f814f2a860c5c08f808d197505360a6827f00fe454407685fb02b617f403382812376470430091c30d76451475380ed058a3fc20adcdd722a5053613f80ed0bfa0a048be40ed829a03b407f815b04fe057a0a6c0dd246903b60a680dd0c0a49240af80ed0242040c0b080dd02c505860b2817708e611a40b4816100c603b4090817d01ba066c0bc926f03061f742e1854526120fa40a783192a85060e0b4816100c603740c1927b030e4c242b482f11e4256bca0d4183829e0ba4aa1831904ea0fa414a85450f86073a0bcc0dd02f105f6226817781ba01fc1de926c81db0374003816502ee03b40bcc60124f105de06e91ce82d3037403f8e4924d9059e7a184771f19) (ReplayFast.packedGroup 6 0x123430a889880eb003429c86c91472046c0434037805217cc0068d230d72024c17a803680b300e4006800301a200fc1448187036a0b0402980f70216283a029ca87030a2472027cdd7005d00fe001802b001a0162017c003001a00bc02785d129c604ec0158003009e125424c8053005e06d46538075007e06d480a403f805600bc0278461092a126400182890072061c082803f053e0a14507404f809e01e401c802b005e192c0018289030e17cc00680770b6604ec08280bd0d7a03dc0c6817080ef013c03c802b005e192c0018289005200340da847b00ee03441dd868905820bd405e81ff0bc100be001802b001a013c03c802f00b304a409d404f805600e42f9800d0bcd00be01c81870056000c017804f00b20a2414f80950be600342f38098812b00340da80090ca6283c16080770b66023e51e8127040101de01485f308f603d435a40598072061c07b89f1046e43b2027c02f00560a3400180290be6003417e80db1c5e4e3c25e804f01ee01da027c5f300560a340068029005e0bf4717938f097a01e43228009020e17cc00684bd0006036c01585b11f6a0a2401485ef036a0eec05e82f504e21ea404a811b0d32032a017c02b00060a2401c85f3001a174424c8495005e013c06d8059022600fc2f380bd00f100fe0298039030e003400480f72006194c517803f11950166001802b093212540298497051200e40da84e100ea016480190491fda07dc835404f809e00aa044c09f015100be01584971f6a193a001c02b000616cc7da94e3005e023c027c4970c9d00be0018fb50be600ac2d9819b01ce1af40068e43005217bc00480ab00c6117404482f7081a14ec29f809b02b21044a12928724f200648134003805e000c0158289005217cc0da864b08ba192423682f70a7e150435a8689020a042c51281ff1446284430a92a4805f000c0158289007200a42f9800d015600bc054809f12da02940f4804f05ee116c14240a585120bac01c828701520fcc0048085011210341498a011386167c6318e61141224ec06b80a5109e006c3b881c7031d00be01c8187005206d44f8804b046e1264044846d163628fc17b924f0a7600ba055c02b051200e40c3802922160bc4236845d01120bdc58d8a3f0a764404017ca3d095628e2001c02b0072061c2f9800d051a00bc51f800321fe442c2a585e72201000e0018039030e00bc4f8802b009608dc24c8079009e023a017c02b000602ac0478495092600e42f783a3040a02a414482f1050e027c885802313e627dc017860b1db60e2c7918232815700ac01c80ab051d027e17882372215000e01580390006027c02140ab8c1602a61448039036a547a04fc47308c2023a001c1b50056192401c864b1a320a340c38029001a17bc0048201147e292c52181a50b3e0cdc04f80ab082215c424480a90006232c07887070dba21d452388230e4a10940388c04815700e40c3802b051a28fc5198493011e013c2398ad700f1027e01c8187005600340048201045e1134144809f1466124c047804f00f201dc0a08d53052a062487f409f8072061c015864b14960cdc0d281b50c92290c1468a3f1a3215c424480a90006232c04f90ff083215aa001c64b149606d49c88d190b8a000c5178a0f014703b451e409f8072061c01586491486192c52583370be6003412e80a30bce027a054c0390052187430f8725148d027e2448039030e00ac1468a3f0b3e01e492680770242063c3d6887114e219840ec81a0811f00a417b847b0a7e0eea044c5ab0111021601c8029001217442b2951c809f17cc0068f1c805700ac01c83bd008708cc14481b505e2301a015c02b0072061c0048a37010a102c207804313e2023c044842b0852013c154408f810a00242078043013d022601c80290be600342b281e905ed013e10683bd0012102c215849f0852126c11480ab00f5010e0048085081e102c01c8187146e00ac0da8d1904be272c027800d001200e40c38e27040200a42f985ad0692159402181e911960de410380a900f5013e01c8187147a00340048085081e389c10081a5036a346412f89cb051217cc525804f0e8a0cdc50786bd028204ac355826b23ee47b4458820f052e0222042c039030e28dc01580290be60034004808f040202142b381c90b5a28f452580cd009e283c35e814102561aac0a840cd810a00a401c8567013f16b432a4085801a023c2f984bf019a050404f81350072061c51b8a3d001a17cc25f8a3f077a02141d58a2f0056023c066814105be002410081b50d6629140a68d190b8a116458a88cb1486267c054816d0c2e1a5a0a6c135005600e40c38a37147a00342f984bf147e0ef404283ab145e14fc01486510e7a09a209ac02b001a023c2f984bf019a050416f81b50d1254dc15e408f8072061c51b82890be603cc58d8079011e05940cc8a3d0686283c10b829f03ba0542047c039030e03cc51f802b16363ed45258a370be604d41de8a3d0d7a283c04286ab22121144949402b8056036c047865481e700e401485af0acd023e00681b5011e242206dc00d1f6a04ea04fc655009f06d468c939108b21932015c04f0072061c014800d0012036c25480f3013e194c100814d147e159c2d68a3d1496049c2948655020a00ac507414d801a17cc2a284be820b06d40a640f7851200e417891de813f)))) (q (q (ReplayFast.packedGroup 6 0xdc39f873d0072061c0158a0f00060a2401485f3001a00243258647047a290c3a58133012607ac17f803d008e00fc05c82f7119606ac0248fbf133e0b2c3aa829900821864517849b081603cc25f807880830a2401c81870056283c001823d005e00dc39f873d0be604cc04981eb05fe191c521874b007a00fc05c88cb035602847df899f0052003402382f70bde4f0434b887510ee010432081e7145e08b424d80710426301415440498072061c001803d0172232c014802f006e1cf42f9802b0e7e04cc006804705ee00fc3258a37147a16843238a430906028441482a3025a0ada01ec039030e00dc3258a37147a1684017873d0be600ac39f8133141e000c0508029001a0024100832f0256064c3d68829025a28bc29e84a305ed00de015883d005d00ae01c8187006e00ac5224037805e00e40c386b3006e292a015c03d005e00e40c385f30d7e1ad4015864b0c8a27c41288a42805700bc2f986bf0d6a1cfc01e80030072061c0da8009009200ac15d80cf05ba191c4cf825b1485012601c8187146e00bc2f986bf0d6a1cf451e8527007a1a7c00180a10052003400481210562012c5178049007e04ec251853f05ed012612481b513e209340f9899e807f000c01c81870c8e02e4521825d119500f6017869f0072061c0068009007a292c3598a3d148a00fc07086fb0ca60ac4024864b0c8e28dc52184831132185c0d9899e80930b6c0d486fb02421d24293802f0e7e1cf434f8003014200e40c3802913e2052c17b8049146e03ac2d081eb05fe012c51787b50a6e15940368a39147e01e4255851d046a3964424404b8b420eac0968e330a3d01260d486fb02421d24017869f000600e40c384710c8a02ec1468a43119628fc248807701d228bc29b8a38807f00e40c3802f007a292c3598a45147a149c0018e490e7e1cf401485f3001a002401f81730276012c0a580c705ee01240f4853b0a7e05640ab81d3133d012e017869f000600e40c380090c96191c51b80c914860124241899f0d8a185c3a8403f801a002401c8187040200bc01e8a4b0d6629143a48a3d0d3e000c0508289058e0b7c16e86530096267c01f833313e2192c3238a371486120c0a1403f8b4a06940c987ab29261e4c3f7827b06f900f601785f30e521ad401bc0030072061c01b89f1048a00bc34f80a1001a00240498173147a04842d1803d032a080419b9564807b1ca40018039005217cc0068009007a12fc25d85670a72023420582a5027100f60018e490072061c01481b50aca28fc0d78196806f1ca401780030072061c014800d036a0024117814b0caa193c2388479051a0bdc51f803705ea015412585410a721b2451e899f00ae194c51c811b07ba12ac1374037805e17cc35a402f80060a2401c8187005217cc006802f195e292c01e89f11de2052c32a833505ee11c405d8521051a232c51f81ab049e00fc50780df147a179c1638093249a291405b8036807f00e40c3802f195e292c01e8655000611c41468a3f0b3a27c405d88cb049e06ac0148ef102960bdc29083350c9e1d14144803f05420a5c0df93cf133e22ac4588055282a3964522827d0d8500fe01c8187005e32bc525803d0caa000c238828d147e16744f880bb1196093c0a58ef1014200a4006811100f21a8c1258a44807b00bc00182890072061c2f9800d036a0d1c01e81210582067450785af053e28f472484bf051500f601c8187005e000c0628a370172232c24280a1001a002401f821901be07e43298093133e291412c803c807f00e40c3802f0006031451b80b9195e292c0508029001a0024507803f01aa013c17b8be9145e28f413594f30259013e01c8187005e32bc52583310006031451b80b9119612140d5864d0012128424e8a2f081628cc0798a3f0ae2028a01fc039030e00bc6578a4b000617cc00681b5001216bc0ca8a3d1c9212fc20786ab02e20a2a017c2890072061c01485f3001a06d40048201007e292c027864b187a0d242e785ad18f628f40178689097e103c507828b02560a840b8404f8072061c01f8a4b001a00241008003051200a40da89f1019e031c148847108f2191417e828d1f361d045218521147e283c1b1836504a2167c09280438072061c50789f10666000c0508289001a00240c987ab0f5a1e4c3eb8239052e06fc4cf804927f225ac329403f801a002401c8187000600a40da8729007e010c50782c1009e033c148847905ee28f409d8541016d013e01c8187036a00fc0218a0f0d120b02021c039030e1aac51e403f801a002401c818704020cdc2d4800301424f3c45787af032100de3a4828104f2215a017c00d036a5084160402b836a0b042f986fb06861ad404982ba800700bc015846d007e00bc001802b0072061c2f9800d0bde03440278037163612ec04881ad0746010c51e8a33009628bc8e7803f05120e3401c81b5075e43cc90b876323dd010e001800d01a200fc07b8053020a04fc1448039011100de027800d0006034401c8187006e010c025c00d0012023c3294037836a00fc0158003001a03440278029005e021417b8059006e1ea4082800900721594206818701ee27c403a84312a523064113804b00f6272a03ac009001a194c34f85f30bde06d403a86b5148a191439f8a430576094416e8077133e28bc11881ad07da28e434c808680ef) (ReplayFast.packedGroup 6 0x405a01cc03f005212a400e803d246e01440448569248a4934056923f082e0704920866d007202da056d2450706061c03381a31c9243dc0b28ca3005e490426483b71ec21f34056820a811300fc014803d011248fc20b838300ce0e442649241007205f2044c383005219cc91e801d007e02240178051239200f40338db92026551c39a8274805338d4a14941d005206da019c025002e031a014c03f0066007401e80230042031493492b305e2152c063921d04fe42748ae809522120094016902723ba07bc0a982b300521e8a062d45f0c0204c493140bda9764762054d4bb2209028e9df8fd31e9d0216289802728c100ce00e803d006602a430080848067527401992af050249a201fc0bd007e028c938405187060ae402840a3803a4a5c01e80a30c0649fa051d23b070652ec94c80a324c102ce94d828124c1028e140802f253500fe01f923524e602f492d80c502c6027613f914e80a7009c063403f817a0074027803d007e028c06580230cea014c33a8fa3070e0274057c6031d8d028e05180c9015e03fc03080b304fe52fa057c675007a010c05740a38146032e03f8002814719d41c3804324ba027499c403fa47a028c01f40c9a4ba02cc93240c780ce15447719506818b010c301926c80a7180c95091d7006a014a057c0232506019c05740c3806a00c487640bd817a52ac94e40bd817a490c934828104fe4abc5fd915c817b52cc3009263050209fc9518bfb22ad02ee033882e81730a0495740af98fa20ba054d4bb2541029630393ae813f52cc019c6010065026613f915e810f52ec9324085a4f252ec9554047870e086a00ec03d03860074918808524b2021c04c806724a2330c9189251058a011c929901503c2005c10a85dd05e2491a043c03d003a021492c923103864924043809f014a4954301924b00ce1402052ccc30cda49241c1854b0046019c04e9253082e08546f586130c1e1eda04fccc30146493a042c01d2462021403b809996024952042c085003a48c404381c3007a492466180230ce60e0c04c9253005e023c052809f239502961c1802f24aa1324339808f00ce062c6dc8545202a026eaa3837a8133019c20b82151dfe1f3c43280fb0c4e08bc32b8c6e810b007404381c3249e02140328cc2810b007404381c324920e1c339808524a6023c03f809a810b02146614087a4a2007601e801d013212a43028087247a02a42b482c503ea0292055c3810bfa024a054c077006502960c3923d20424a9c93181d70a960bc46714099803a1814043923d252e01240194065809219d40b483bb2a4a0ef413a80af04aa300c13340619d82497200ec01d0bfe1814019d2a30502498a00ec17b038602ac00e803d0bfe17240438023004219b41c18605013a4a8420b86b70996455c05291d70066018484b80992206019405440a59c920294a92912b02ae03441f840b783464e9c40c93b328aa0aba059c147008502ae0e180871dba028e0c18002803b05ec043801d0386028c2ff40a9806605e2052ce4901fa3b4a051c0230c0a4a8410a80e302ce440a00ec1c3003a021a050d2a325023f348eb409f877602cc65d82b1285900763398383005e1cd41dd82750a7a32ea001c003003902760018de28137000c16140998006342204ac00329a5024e0018e0c8123000c742401180060042047c0030bed02362a283e881174ce492e40898982132471f9240810f18143059280810b051c6ef898c80f7069c1c0822b077901e6033922080ef000c6d740758006212a038c1fd00ce512a02cc00300b101be45392a080db00fc91e4059a1f24e5c8484055800604da029c0670205014600181cf0d760ef40a08011018616cc64d403da472497caba8003251a180c93e8e4921fe497c91c815b007a0e046d79523058a4a54947901d042a0bc40318210808f000c1c0952280770bc401d403da472056c02a805124de00f402c928f0046011c01085c700a6392489587b921fe326c8e9802d086900f60288003008e171c0e8802124be09fc8a9928d03c240749a195471e9e44ac01e806f02ea13d408e405980aa014402bc0030bf219b41c185f680ab4a44140925e80a708549d24047808e01469c2927c809f000c33a8387036217da025c3c7014d01260b7947502d202741de4047a4be48e4946928b2aea567c0c186711671010e33a8df880831144a9390f6807348f401c803f8c0648da01ec2f70dc20f7a01cd1290bf248fc75284171c9243dc032803900fe17ac6fc923b072213042659149007a551c1de947b0dc100f603290131c7a3c4201cc0031bae028403f806f268500de0018e36805f000ca91400b892e002a015c59301160602014c0ef03da0142006c3a700fe0472004c27f09ad000e00186050011000e001828900720bc495340098152000e0018039030e00a42f9800d001200bc01580370e7a1cfc01e814b05ee00fc5218645019e011c099403f8072061c01785f3005600a401b873d000600f40a582f71a4628e42908a0f13e20cb434f80a105120034004865704a21944238828d147e12f403c829f037e267c01f88cb017609b4100859f0326010c3d58093282a2484522403f8072061c0158a0f0512000c01e86570ca211c42f9802f005200dc39e814b05ee348c006828d097a01e414f8a3f0e9628e434f81ab092203a451e403d805e)) (q (ReplayFast.packedGroup 6 0x361b3953080170e7426f8176801305840fd40018016007401e80110012004c00a8067001a007c012804911360bc42a580010a2254047908831089a4e4c44580f88003019c024889b05e200fc11780290002009c01681cb039e406c87e81d1056a01a49b985dc80530bc403380c7039e0a540dc87da804b00e4012860304fe013a012c1f100c1007e1d9800d807a019c00a8013001200440058381003a05a40128029005600cc8958e4907b20bdc16290291fd6152c01692210036007c7ee8ff102ea10fc204800c806700ec0138043254e077c01792ac8057477c72490ed00560b14801402b85e200ca014c02b00520b140208043807644d2020c041203d00a602091d4804b05a4033926b239a00a42a5912b1c920f6417b90f9005a488400d801f002e42448a68025202d00a6930804301fe0162012c43f08123daa00ac01300120044005801d007a19cc03a80150052019c01280770e6a516402493390a22180c88184511c723c2c2a286ff2a9e0fa2024d58123a100a600a800b0022004c004801d005200e401e867300ea00a4033804900a21cd4a2c80c31d1a08bc07d87cf0ec2007cabf86732929014603b9338809319cc03a8048809f07c48ab4049876a4a0a014c03d00ca00a200ac00b0022007400a83b3004b00f42548028802b4984005801100ca0eca009c0090022002c00e803d239248cc0129245030e012491d8569249a013c91b8013058a404a009c067009e48dc0b482f10712009c9108013002a423c8a4912b07b20bdc2218175087e01fc058951911223702027c51128fe13ac14a8f4b21ed012600e806d008319d40c18b38804b01b401e801d0016004401280298ce601d41c0873502fa053c1ec8f971d1a0ba4aa18319089a08bc04693c2804b0194036400980221a7c0058389003a00f415c8b2d009e08bc0288067280a15a40128187005200e401f83b10a960bc40a491b90fa235fc3e787cd089e0cc49e7881b106a0edc45493a72a025174a0585050aee002201fd2890466020c0a487cf0f9a20d41db945d250a13042fe908a8073376493f402980a20eca012c051165a08bc922923b246e48cc02091b88023002c00e803d0052061c0128011248649a495991dd007212a42b48049250e144401f4049823e00ee178801700a500e601c9269005602e2008c029007a004401d8056807f0bc42a58dd0807700a40128011007a002c01d82c5007d00ee2549233248a068c926905d239100460528029007a0094033800b1eda52ac00882c50c02475c953915700764082008c01d0022002a015c049058a407c00b806e80230e0407f81a7058a139c008954b00560892037d29f23aa1754029901e80b349848a680491cf900960128039004a029202bc60724ba04c49444025807a00a40058057248649a405c92b305e2019c921812100920b1494e90270a96005c03c92a5004a078488485dd04fe084c81f80912139015e02b8029018a00f202bc029007a002c00e805700b201bc059407185024a6a037c2c5012e040403d83bd02d2549408c85b305ee137c12983a680b300f400e800b0052015c91d923300f60c7202bc049058a48ec94f85d524c2407c00b80c7004a44c201fc0670c024a9c81091d70a96005c04240298052029401c40298052490c934800b00ee02e2014c03d00520074a4e809e80733b4494340298c0201ba005c00b005256149364029807e002c92d803d00ce48d401484a900724c2493d805724ea01c42e187ce80af0e0c91a802f006900e61c1803f0016496c01e8067246a00a4254803924ea08540be814f05d21f6c14a8cbc8073002c00e925b246a527401ac28124ed002e01e800b007e015c0118039004200a400e803500ce4f9402c8603254e440c8eb851109d50166ac782b9165a04f4130816103f6054cabf40359e96549c033829500463e8c02c80352b0101663b086030fba506c953400b80ae00e4014803f003a00f400580590e6a008c0338e8d045e501406187610f9e180c88180d925410166005873528b1002e339802307520084254803d0016019c39a8059010e0ae435e408781861d7c9d986030141016639a803d00ce19cc0868e3f0bf21c4472395532936130432181e50822045406194a480171cd41218f4f0caa193c0058cba80af55ec01cc03f007a00e4044805700b24a0c94482330bb5016601e8057003a00fc01480870071015e00e803f0052022401c84a90ad200f402b8083030e49741198a41050200bc9424057807a008c01084a900a2016414080572562476c569806705e2488490e802d2136025488340598706008c010926b239a152c0339221005a01640ea881d2b2d022601c803f0052007401e8089010e49749418417042a019c01180bb1dd6206c14a83fd02aa1f6a043c0230042014405e80870146019c054802d0eca52e4910875f29863c8c20b8413082a15248ac84c1098612ac78d8f1710b604bc13c8277052a0a6c1af820f1dd5022600e803f095200e4014808924ba19cc011809b23a202b487e8ebb100a022c08687112aa6526c06e40ad8e6a187411f8f4b04863d3c637865510e60a0400592852b5a06f204dc01d280a00a2044c673004612a401e8051293a2ce403380890502476c7249107005a48842a2814f07d21c64aa140898046473493392630992062c6dc85450136) (q (ReplayFast.packedGroup 5 0x38e452781bb03a207340e5823b27aa05740a982bf0156569400e400b800a00340058017050200c43b2821d04fe00a42e0907d00260132014c83700020ea43df8123085e071426084af0a8a05dc2788ebc802f016c0a280008017003403188810f721f3c13f8109037607440e5822f005900160028fa3001900262af8072800b001400b957d00190016006943d000200340048005001500961c2808e800b19c433c8063070a00c41d48edb000a20143d98029004a00ac17894d90c0608543c5808e805740a402392ad278e4a9a012cc890056029c2088024805300c40318671070a00bc01482f129b2180c10a877f011d00a693d8029007100be2af817f02de0272005c009001a002c0188edb100a0a04254902500961304303827f255e057c6f3400b806a00c4031800b050200763ad939325620bc400e94d92136098c55c400b8cee003c00540198ce20e142fe808e801300346ec800d008a010401880630eb64e4c76d88050ec20e14ac283c7004200643038799082220bc024804f005e00249558055006e4acc00e909c805f476401791dc809f144417c821f00b90126018803703b6426a020c03100c640641c282810962409481180550082004c8144045801a0124027804509ee17f49dc83a7082210bc52780631dce18dc84b404580e200c40318edb0eb2001441b87750eee1ecc140805104c610bc3df909b29220efc06982131dce1304022807d0afe20cc6a384ac80a34aa49e392a2809f05ac2fe8385001a09fc049860722b9013603b91b680930e1414090250bfa024c30390268083406480f804d1fb9007e1c38048801b007c00a925d000200340358385002a01040248ec08083003400a8037000e010493f404d804200da003c007006d003600680152512004c849404981fe5452006c015001a4972021c4af09e615140bb401f802a48da006c001002a007c006838500fe51c4a31400d870a007c03f800d0cde023a020c02124d9007e00a9237003e0054020400b84ae157c00580e480833c5493f401f870a005436d800d0cf200dc03b805524da424c00f9282801b005499c400780fe001c2a78431001a103201fc6070c064d3a01ec60726a500ee000803b04863d2c23883771de2045a00ec2f10039006e30181db2181004e00d801280774cfc0004039813249aa019c60326d1007602f801c805b41cc6509158805732241c940098572563c5988009027900a63389494804f13dca484025898212ca00fc21300be006c0ea882f083e2014433877b0c5202046f284cb0099007610982088027017c00940159bae0002009c2131dd60a54a77400b89b2002a008c3f30001) (ReplayFast.packedGroup 4 0x1500060004305956a80075634000c03b001a55ec0008003001a00140119584800b001c00690cb0007005c0008009000a003401f8019021e000a004c001000a00340048ebf004200dc00c4009801a00140059586800b0004002800d0012011c05740098012001400683850502180c9518055252e008401b909700264a9a004c00d00165612002c0050036003400580010062002403188810f72004401b800f0cea00f2008c0bf2185002601880252b0d00160008063001a001400d801d11021ee43e7828104fe456407f80370012067c00890e0801303fc01b801f042634e40e881cb039a08bc1a080b5040605840a982e915e2002415f401d801a002c00d801d00c600cc44087b90f9e09fc013803701fe453a013c39b03a2072c11781e2804b018c258401d806212c200dc0010036002c00680631102180c3dc87cf24e64fd494c401b801a00c4005806311021ee43e7860324e6008401b81db27ea4262005c00d00160884005800d0002001c00cc0310035002e005800d0002006405740118ce20092005c0110016005ea1e800c8017002c003800080170034002800b003a0a0400b9381085e009c94d40178062005c3b288370182000421794910982010a00ec00b000a0034000806311021ee414080c10062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37189 : (runProg 6 (evenMask 217) (s37189,get4 s37189 0) p37189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h26 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u90 := (R u26 Z1307 26)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s37189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z6762,(R u1 Z3 1)⟩,⟨(R u21 Z1050 21),Z4402,(R Z7348 u89 89),(R u21 Z1050 21)⟩,⟨Z1899,Z5069,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2577 49) 51),Z5800,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z272,Z3860,Z6912,Z272⟩,⟨(R u26 Z1316 26),Z4614,(R (R (R Z7455 u13 13) u77 77) u116 116),(R u26 Z1316 26)⟩,⟨(R u48 Z2035 48),Z5224,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u26 Z2965 26),Z6073,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4066,(R (R Z7075 u13 13) u77 77),(R u65 Z447 65)⟩,⟨(R u32 (R u26 Z1520 26) 32),Z4773,(R (R Z7582 u89 89) u116 116),(R u32 (R u26 Z1520 26) 32)⟩,⟨Z2187,(R Z5403 u107 107),Z2187,Z2187⟩,⟨Z3158,(R (R Z6313 u13 13) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z721 u77 77),Z4226,(R Z7238 u89 89),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4959,(R Z7797 u116 116),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z5662,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,(R Z6546 u116 116),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R (R (R Z6787 u13 13) u77 77) u116 116),(R u1 Z44 1)⟩,⟨Z1141,Z4496,(R Z7377 u116 116),Z1141⟩,⟨Z1945,(R Z5096 u107 107),Z1945,Z1945⟩,⟨Z2749,(R Z5842 u107 107),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3878,(R Z6946 u82 82),Z300⟩,⟨Z1375,Z4668,(R (R (R Z7474 u13 13) u77 77) u116 116),Z1375⟩,⟨(R u112 Z2073 112),(R Z5262 u107 107),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3005,Z6168,Z3005,Z3005⟩⟩,⟨⟨Z512,Z4104,(R (R Z7122 u89 89) u116 116),Z512⟩,⟨(R Z1570 u90 90),Z4840,(R Z7689 u89 89),(R Z1570 u90 90)⟩,⟨Z2242,Z5459,Z2242,Z2242⟩,⟨Z3206,(R (R Z6340 u13 13) u77 77),Z3206,Z3206⟩⟩,⟨⟨Z775,Z4272,Z7256,Z775⟩,⟨(R Z1760 u66 66),Z4995,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2406 48),Z5691,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,Z6590,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3716,(R Z6807 u89 89),Z160⟩,⟨(R u119 Z1192 119),Z4536,(R (R (R Z7408 u13 13) u77 77) u82 82),(R u119 Z1192 119)⟩,⟨Z1969,Z5150,Z1969,Z1969⟩,⟨(R Z2784 u117 117),Z5872,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z341,Z3988,(R (R Z6986 u89 89) u116 116),Z341⟩,⟨(R Z1410 u89 89),Z4708,(R (R Z7512 u82 82) u89 89),(R Z1410 u89 89)⟩,⟨Z2136,Z5309,Z2136,Z2136⟩,⟨Z3054,(R Z6212 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R (R Z564 u67 67) u107 107),Z4148,Z7181,(R (R Z564 u67 67) u107 107)⟩,⟨(R u96 Z1603 96),Z4907,(R Z7711 u89 89),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),Z5492,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z6373 u82 82),Z3260,Z3260⟩⟩,⟨⟨(R u51 Z943 51),Z4312,Z7284,(R u51 Z943 51)⟩,⟨Z1819,Z5020,Z1819,Z1819⟩,⟨(R u48 Z2462 48),Z5720,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,Z6641,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,Z6849,(R u1 Z201 1)⟩,⟨(R u96 Z1232 96),Z4574,(R (R (R Z7437 u13 13) u77 77) u89 89),(R u96 Z1232 96)⟩,⟨(R u119 Z2009 119),Z5189,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R Z2865 u55 55),Z6004,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z378,Z4030,Z7028,Z378⟩,⟨(R u96 Z1446 96),Z4744,(R (R Z7533 u82 82) u116 116),(R u96 Z1446 96)⟩,⟨Z2168,(R Z5367 u107 107),Z2168,Z2168⟩,⟨Z3115,(R Z6270 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z612,Z4186,(R Z7202 u82 82),Z612⟩,⟨(R u96 Z1643 96),Z4929,Z7745,(R u96 Z1643 96)⟩,⟨Z2342,Z5544,Z2342,Z2342⟩,⟨Z3325,(R Z6500 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4350,(R Z7307 u82 82),Z1005⟩,⟨Z1853,(R Z5045 u107 107),Z1853,Z1853⟩,⟨(R u112 Z2482 112),Z5749,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3564,Z6718,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3651,(R Z6768 u89 89),(R u65 Z29 65)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4414,Z7355,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1919,Z5073,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2590 49) 51),Z5809,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z281,Z3864,(R Z6921 u89 89),Z281⟩,⟨(R u26 Z1325 26),Z4624,(R (R Z7460 u13 13) u77 77),(R u26 Z1325 26)⟩,⟨(R u48 Z2044 48),Z5232,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2978,Z6108,Z2978,Z2978⟩⟩,⟨⟨Z472,Z4078,(R (R Z7080 u13 13) u77 77),Z472⟩,⟨(R u32 (R u26 Z1530 26) 32),Z4777,Z7590,(R u32 (R u26 Z1530 26) 32)⟩,⟨Z2199,Z5414,Z2199,Z2199⟩,⟨Z3180,(R (R Z6318 u13 13) u77 77),Z3180,Z3180⟩⟩,⟨⟨Z742,Z4236,(R (R Z7242 u89 89) u116 116),Z742⟩,⟨Z1712,Z4964,Z7830,Z1712⟩,⟨(R u112 Z2378 112),Z5667,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,Z6562,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R (R Z6792 u13 13) u77 77),(R u1 Z91 1)⟩,⟨(R Z1145 u85 85),Z4508,(R Z7385 u116 116),(R Z1145 u85 85)⟩,⟨Z1953,Z5113,Z1953,Z1953⟩,⟨(R (R Z2759 u50 50) u53 53),Z5852,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z3882,(R Z6951 u82 82),Z309⟩,⟨Z1383,(R Z4676 u107 107),(R (R Z7480 u13 13) u77 77),Z1383⟩,⟨Z2083,(R Z5271 u107 107),Z2083,Z2083⟩,⟨(R u51 Z3017 51),Z6183,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z522,Z4116,Z7140,Z522⟩,⟨(R u32 Z1575 32),Z4855,(R Z7694 u89 89),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),Z5466,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3211,(R (R Z6346 u13 13) u77 77),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4280,Z7262,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,Z5001,Z1765,Z1765⟩,⟨(R u48 Z2411 48),(R Z5697 u107 107),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,Z6601,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z3724,(R Z6812 u116 116),Z184⟩,⟨Z1201,Z4548,(R (R Z7413 u13 13) u77 77),Z1201⟩,⟨Z1974,Z5158,Z1974,Z1974⟩,⟨(R u119 Z2823 119),Z5942,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4002,Z6993,(R Z348 u67 67)⟩,⟨(R u32 (R u26 Z1414 26) 32),Z4720,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u32 (R u26 Z1414 26) 32)⟩,⟨Z2144,Z5318,Z2144,Z2144⟩,⟨Z3081,Z6225,Z3081,Z3081⟩⟩,⟨⟨Z581,Z4156,(R (R (R Z7188 u13 13) u77 77) u82 82),Z581⟩,⟨(R u96 Z1607 96),Z4912,(R Z7716 u89 89),(R u96 Z1607 96)⟩,⟨Z2306,(R Z5497 u107 107),Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6393 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z4324,(R (R (R Z7293 u13 13) u77 77) u82 82),Z967⟩,⟨Z1824,Z5024,Z1824,Z1824⟩,⟨(R u48 Z2469 48),(R Z5732 u107 107),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3519,(R Z6665 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,(R Z6872 u116 116),(R u65 Z221 65)⟩,⟨(R u96 Z1241 96),Z4584,(R (R (R Z7442 u13 13) u77 77) u89 89),(R u96 Z1241 96)⟩,⟨(R u119 Z2015 119),Z5196,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2876 119),Z6029,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z385,Z4042,(R Z7047 u116 116),Z385⟩,⟨Z1466,Z4753,(R Z7539 u82 82),Z1466⟩,⟨Z2172,Z5375,Z2172,Z2172⟩,⟨Z3132,Z6285,Z3132,Z3132⟩⟩,⟨⟨Z671,Z4194,(R Z7208 u82 82),Z671⟩,⟨(R u96 Z1647 96),Z4933,(R Z7754 u116 116),(R u96 Z1647 96)⟩,⟨(R Z2346 u77 77),(R Z5566 u107 107),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3331,(R (R Z6512 u89 89) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z1014,Z4362,(R (R Z7314 u82 82) u116 116),Z1014⟩,⟨Z1866,Z5053,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z5759,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3575,Z6729,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3658,Z6777,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u21 Z1100 21),Z4474,(R Z7364 u116 116),(R u21 Z1100 21)⟩,⟨Z1924,(R Z5082 u107 107),Z1924,Z1924⟩,⟨(R u51 Z2635 51),Z5816,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z288,Z3870,(R (R (R Z6935 u13 13) u77 77) u89 89),Z288⟩,⟨(R u26 Z1330 26),Z4642,(R (R Z7465 u13 13) u77 77),(R u26 Z1330 26)⟩,⟨(R u48 Z2050 48),Z5249,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2989,(R Z6114 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z489,Z4086,(R Z7087 u82 82),Z489⟩,⟨(R u32 Z1534 32),Z4782,Z7598,(R u32 Z1534 32)⟩,⟨Z2204,Z5445,Z2204,Z2204⟩,⟨Z3189,(R (R Z6324 u13 13) u77 77),Z3189,Z3189⟩⟩,⟨⟨(R Z748 u13 13),Z4246,(R Z7247 u89 89),(R Z748 u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),Z4972,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z5673,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z6570,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3701,(R Z6797 u82 82),(R u1 Z101 1)⟩,⟨(R u21 Z1149 21),Z4516,(R (R (R Z7398 u13 13) u77 77) u82 82),(R u21 Z1149 21)⟩,⟨Z1957,Z5131,Z1957,Z1957⟩,⟨Z2774,(R Z5862 u107 107),Z2774,Z2774⟩⟩,⟨⟨Z326,Z3886,(R Z6957 u82 82),Z326⟩,⟨Z1396,(R Z4688 u107 107),(R (R Z7487 u13 13) u77 77),Z1396⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5292 u107 107),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3029,Z6198,Z3029,Z3029⟩⟩,⟨⟨(R Z538 u9 9),Z4124,Z7149,(R Z538 u9 9)⟩,⟨(R u32 Z1579 32),Z4875,(R (R Z7699 u89 89) u116 116),(R u32 Z1579 32)⟩,⟨(R u48 Z2259 48),Z5472,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3235 u55 55),(R Z6350 u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4290 u107 107),(R Z7272 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u51 Z1775 51),Z5007,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2435 112),Z5706,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3467,Z6609,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3756,(R Z6829 u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1210 32),Z4558,(R (R (R Z7417 u13 13) u77 77) u116 116),(R u32 Z1210 32)⟩,⟨Z1990,Z5164,Z1990,Z1990⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z5973 u82 82),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z353,Z4012,Z7004,Z353⟩,⟨(R u32 (R u26 Z1424 26) 32),Z4732,(R Z7522 u82 82),(R u32 (R u26 Z1424 26) 32)⟩,⟨Z2157,Z5331,Z2157,Z2157⟩,⟨(R Z3099 u116 116),(R Z6240 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z591,(R Z4166 u107 107),(R (R Z7193 u13 13) u77 77),Z591⟩,⟨(R u32 Z1630 32),Z4916,(R Z7724 u89 89),(R u32 Z1630 32)⟩,⟨(R Z2319 u13 13),Z5504,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6416,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z4332,(R (R Z7298 u13 13) u77 77),Z989⟩,⟨Z1834,(R Z5030 u107 107),Z1834,Z1834⟩,⟨(R u112 Z2474 112),(R Z5738 u107 107),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3525,Z6684,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z247,Z3829,Z6896,Z247⟩,⟨(R u96 Z1247 96),Z4594,(R (R Z7446 u13 13) u77 77),(R u96 Z1247 96)⟩,⟨(R u119 Z2019 119),(R Z5202 u107 107),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2927 113),Z6040,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4050,Z7055,Z392⟩,⟨(R u21 Z1484 21),Z4760,(R Z7550 u82 82),(R u21 Z1484 21)⟩,⟨Z2179,Z5382,Z2179,Z2179⟩,⟨Z3138,(R (R (R Z6296 u13 13) u77 77) u82 82),Z3138,Z3138⟩⟩,⟨⟨Z697,Z4206,(R Z7213 u82 82),Z697⟩,⟨(R u96 Z1651 96),Z4940,Z7771,(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R Z5575 u107 107),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3339,(R Z6529 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R Z1036 u82 82),Z4378,Z7324,(R Z1036 u82 82)⟩,⟨(R Z1870 u116 116),Z5059,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2518 113),Z5773,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z6749 u13 13) u77 77),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R (R Z6783 u13 13) u77 77),(R u1 Z39 1)⟩,⟨Z1107,Z4484,Z7370,Z1107⟩,⟨Z1931,Z5091,Z1931,Z1931⟩,⟨Z2647,Z5834,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u66 66),Z3874,(R (R Z6941 u13 13) u77 77),(R Z295 u66 66)⟩,⟨Z1371,Z4656,(R (R Z7469 u13 13) u77 77),Z1371⟩,⟨(R u112 Z2065 112),Z5257,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2996 u90 90),Z6136,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z507 u66 66),Z4094,(R Z7096 u89 89),(R Z507 u66 66)⟩,⟨(R u96 Z1549 96),(R Z4807 u107 107),Z7616,(R u96 Z1549 96)⟩,⟨Z2210,Z5450,Z2210,Z2210⟩,⟨Z3193,(R (R Z6330 u13 13) u77 77),Z3193,Z3193⟩⟩,⟨⟨(R Z771 u77 77),Z4258,(R Z7251 u116 116),(R Z771 u77 77)⟩,⟨Z1749,Z4991,Z1749,Z1749⟩,⟨(R u48 Z2402 48),Z5679,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,(R Z6578 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R Z6801 u82 82),Z141⟩,⟨(R Z1173 u55 55),Z4526,(R (R (R Z7403 u13 13) u77 77) u82 82),(R Z1173 u55 55)⟩,⟨Z1962,Z5139,Z1962,Z1962⟩,⟨Z2780,Z5867,Z2780,Z2780⟩⟩,⟨⟨Z334,Z3980,(R Z6982 u89 89),Z334⟩,⟨Z1406,Z4698,(R Z7494 u82 82),Z1406⟩,⟨(R Z2131 u107 107),Z5303,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3049 u107 107) u115 115),Z6206,(R (R Z3049 u107 107) u115 115),(R (R Z3049 u107 107) u115 115)⟩⟩,⟨⟨(R Z559 u67 67),Z4132,Z7175,(R Z559 u67 67)⟩,⟨(R u96 Z1599 96),Z4903,(R (R Z7706 u89 89) u116 116),(R u96 Z1599 96)⟩,⟨(R u112 Z2280 112),Z5479,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u119 Z3251 119),(R Z6361 u82 82),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R u26 Z900 26),Z4298,(R Z7278 u116 116),(R u26 Z900 26)⟩,⟨(R (R Z1812 u107 107) u115 115),Z5014,(R (R Z1812 u107 107) u115 115),(R (R Z1812 u107 107) u115 115)⟩,⟨(R u48 Z2457 48),Z5712,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z6629 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3761,(R Z6837 u89 89),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),(R Z4566 u107 107),(R (R Z7422 u13 13) u77 77),(R u32 Z1218 32)⟩,⟨(R Z2002 u55 55),Z5177,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2852,Z5992,Z2852,Z2852⟩⟩,⟨⟨Z366,Z4022,(R Z7016 u116 116),Z366⟩,⟨(R u32 Z1431 32),Z4736,(R Z7526 u82 82),(R u32 Z1431 32)⟩,⟨Z2164,Z5356,Z2164,Z2164⟩,⟨(R Z3104 u116 116),Z6255,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z600,Z4174,(R (R Z7197 u13 13) u77 77),Z600⟩,⟨(R u32 Z1636 32),Z4922,(R Z7731 u89 89),(R u32 Z1636 32)⟩,⟨Z2332,Z5508,Z2332,Z2332⟩,⟨Z3319,(R Z6425 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z993,Z4342,(R (R Z7302 u13 13) u77 77),Z993⟩,⟨Z1845,Z5037,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z5744,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3543,Z6712,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z263,Z3848,Z6907,Z263⟩,⟨(R u26 Z1312 26),Z4602,(R (R Z7451 u13 13) u77 77),(R u26 Z1312 26)⟩,⟨(R u119 Z2023 119),Z5213,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2946,(R Z6045 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z404,Z4058,(R (R (R Z7071 u13 13) u77 77) u89 89),Z404⟩,⟨(R (R Z1516 u77 77) u85 85),Z4767,(R Z7564 u82 82),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2183,Z5389,Z2183,Z2183⟩,⟨(R Z3153 u117 117),(R (R (R Z6308 u13 13) u77 77) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z717,Z4216,Z7220,Z717⟩,⟨(R u96 Z1655 96),Z4951,Z7779,(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z5654,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3375,Z6535,Z3375,Z3375⟩⟩,⟨⟨(R Z1040 u116 116),Z4388,(R Z7344 u89 89),(R Z1040 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5065,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2553 113),Z5785,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z6754,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z6764 u13 13) u77 77),(R u1 Z4 1)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4404,(R Z7350 u89 89),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1901,Z5070,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2578 49) 51),Z5801,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z275,Z3861,Z6914,Z275⟩,⟨(R u26 Z1317 26),Z4616,(R (R Z7456 u13 13) u77 77),(R u26 Z1317 26)⟩,⟨(R u48 Z2038 48),Z5225,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6076,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4068,(R (R (R Z7076 u13 13) u77 77) u116 116),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1521 32),Z4774,(R Z7583 u89 89),(R u32 Z1521 32)⟩,⟨Z2188,(R Z5407 u107 107),Z2188,Z2188⟩,⟨Z3163,(R (R Z6314 u13 13) u77 77),Z3163,Z3163⟩⟩,⟨⟨Z723,Z4228,(R Z7239 u89 89),Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4960 u107 107),Z7809,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z5663,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,(R Z6548 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R (R Z6788 u13 13) u77 77),(R u1 Z45 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4498,Z7380,(R (R Z1142 u82 82) u85 85)⟩,⟨Z1948,Z5097,Z1948,Z1948⟩,⟨Z2750,Z5845,Z2750,Z2750⟩⟩,⟨⟨Z302,Z3879,(R (R Z6948 u82 82) u89 89),Z302⟩,⟨Z1376,Z4670,(R (R (R Z7476 u13 13) u77 77) u116 116),Z1376⟩,⟨(R u112 Z2074 112),Z5263,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3006,(R (R Z6174 u13 13) u77 77),Z3006,Z3006⟩⟩,⟨⟨Z517,Z4106,(R Z7123 u89 89),Z517⟩,⟨Z1572,Z4848,(R Z7690 u89 89),Z1572⟩,⟨(R u48 Z2243 48),Z5460,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3207,(R (R Z6342 u13 13) u77 77),Z3207,Z3207⟩⟩,⟨⟨Z777,Z4274,Z7257,Z777⟩,⟨(R Z1761 u66 66),(R Z4996 u107 107),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2407 48),Z5692,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,Z6592,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z161,Z3719,Z6808,Z161⟩,⟨(R u119 Z1193 119),Z4538,(R (R (R Z7409 u13 13) u77 77) u82 82),(R u119 Z1193 119)⟩,⟨Z1970,(R Z5151 u107 107),Z1970,Z1970⟩,⟨(R Z2785 u117 117),(R (R Z5895 u13 13) u77 77),(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z342,Z3990,(R Z6987 u89 89),Z342⟩,⟨Z1411,Z4710,(R (R Z7513 u82 82) u89 89),Z1411⟩,⟨Z2138,Z5310,Z2138,Z2138⟩,⟨Z3075,Z6216,Z3075,Z3075⟩⟩,⟨⟨Z565,Z4150,(R Z7182 u116 116),Z565⟩,⟨(R u96 Z1604 96),Z4909,(R (R Z7712 u89 89) u116 116),(R u96 Z1604 96)⟩,⟨(R Z2292 u107 107),Z5493,(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3264,(R (R Z6380 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z953,Z4314,Z7290,Z953⟩,⟨Z1820,Z5021,Z1820,Z1820⟩,⟨(R u48 Z2464 48),Z5723,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3514,Z6646,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3813,(R Z6850 u116 116),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1235 96),Z4576,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116),(R u96 Z1235 96)⟩,⟨Z2010,Z5191,Z2010,Z2010⟩,⟨Z2866,(R Z6005 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z379,Z4032,Z7029,Z379⟩,⟨(R u96 Z1456 96),Z4746,(R Z7534 u82 82),(R u96 Z1456 96)⟩,⟨Z2169,Z5368,Z2169,Z2169⟩,⟨Z3121,(R Z6272 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z614,Z4188,(R Z7205 u82 82),Z614⟩,⟨(R u96 Z1644 96),Z4930,(R Z7748 u116 116),(R u96 Z1644 96)⟩,⟨(R Z2343 u77 77),Z5552,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3326,(R Z6504 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z1008,Z4352,(R (R Z7309 u82 82) u89 89),Z1008⟩,⟨Z1857,(R Z5046 u107 107),Z1857,Z1857⟩,⟨(R u112 Z2483 112),Z5750,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3566,Z6723,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3653,Z6770,(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4416,(R Z7356 u116 116),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1920 u117 117),Z5078,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 (R u49 Z2591 49) 51),Z5810,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z282,Z3866,Z6923,Z282⟩,⟨(R u26 Z1327 26),(R Z4626 u107 107),(R (R Z7461 u13 13) u77 77),(R u26 Z1327 26)⟩,⟨(R u48 Z2045 48),Z5233,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2983,(R (R Z6110 u13 13) u77 77),Z2983,Z2983⟩⟩,⟨⟨(R u26 Z475 26),Z4080,(R (R Z7081 u13 13) u77 77),(R u26 Z475 26)⟩,⟨(R u32 (R u26 Z1531 26) 32),(R Z4778 u107 107),(R Z7591 u116 116),(R u32 (R u26 Z1531 26) 32)⟩,⟨Z2200,Z5417,Z2200,Z2200⟩,⟨Z3181,(R (R Z6320 u13 13) u77 77),Z3181,Z3181⟩⟩,⟨⟨Z743,Z4238,(R Z7243 u89 89),Z743⟩,⟨Z1723,Z4965,Z7847,Z1723⟩,⟨(R u112 Z2385 112),Z5670,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,Z6565,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,(R Z6793 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4510,(R Z7386 u116 116),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1954,Z5127,Z1954,Z1954⟩,⟨Z2771,(R Z5855 u107 107),Z2771,Z2771⟩⟩,⟨⟨Z310,Z3883,(R Z6952 u82 82),Z310⟩,⟨Z1385,(R Z4678 u107 107),(R (R Z7481 u13 13) u77 77),Z1385⟩,⟨Z2084,Z5272,Z2084,Z2084⟩,⟨Z3018,(R Z6192 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z531,Z4118,Z7142,Z531⟩,⟨(R u32 Z1576 32),Z4857,(R Z7695 u89 89),(R u32 Z1576 32)⟩,⟨(R u48 Z2253 48),(R Z5467 u107 107),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3232 u55 55),(R (R Z6347 u13 13) u77 77),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4282,Z7263,(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z5003,Z1770,Z1770⟩,⟨(R u112 Z2429 112),Z5700,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3463,Z6602,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z185,Z3733,Z6815,Z185⟩,⟨(R u32 Z1203 32),Z4550,(R (R Z7414 u13 13) u77 77),(R u32 Z1203 32)⟩,⟨Z1976,(R Z5159 u107 107),Z1976,Z1976⟩,⟨(R u119 Z2833 119),Z5956,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4006,(R Z6995 u116 116),(R Z349 u67 67)⟩,⟨(R u32 Z1418 32),Z4722,(R (R Z7517 u82 82) u89 89),(R u32 Z1418 32)⟩,⟨Z2145,Z5320,Z2145,Z2145⟩,⟨Z3082,Z6227,Z3082,Z3082⟩⟩,⟨⟨Z586,Z4158,(R (R Z7189 u13 13) u77 77),Z586⟩,⟨(R u96 Z1608 96),Z4913,(R (R Z7718 u89 89) u116 116),(R u96 Z1608 96)⟩,⟨Z2312,(R Z5498 u107 107),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6396 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4326,(R (R Z7294 u13 13) u77 77),(R (R Z985 u67 67) u115 115)⟩,⟨Z1828,Z5027,Z1828,Z1828⟩,⟨(R u48 Z2471 48),Z5733,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R Z6668 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3826,(R Z6873 u116 116),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z4586,(R (R (R Z7443 u13 13) u77 77) u89 89),(R u96 Z1242 96)⟩,⟨Z2016,Z5197,Z2016,Z2016⟩,⟨(R Z2892 u116 116),Z6035,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z386,Z4044,Z7050,Z386⟩,⟨(R u21 Z1477 21),Z4754,(R Z7541 u82 82),(R u21 Z1477 21)⟩,⟨Z2176,(R Z5376 u107 107),Z2176,Z2176⟩,⟨Z3134,Z6288,Z3134,Z3134⟩⟩,⟨⟨(R Z692 u13 13),Z4196,(R (R Z7209 u82 82) u116 116),(R Z692 u13 13)⟩,⟨(R u96 Z1648 96),Z4934,(R Z7756 u116 116),(R u96 Z1648 96)⟩,⟨(R Z2347 u77 77),Z5567,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3333,(R Z6516 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z1015,Z4366,(R Z7317 u82 82),Z1015⟩,⟨(R Z1867 u116 116),Z5056,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2508 113),Z5760,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3579,(R (R Z6733 u13 13) u77 77),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3660,(R (R (R Z6779 u13 13) u77 77) u82 82),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),Z4476,Z7367,(R u21 Z1101 21)⟩,⟨Z1925,Z5083,Z1925,Z1925⟩,⟨(R u51 Z2638 51),(R Z5817 u107 107),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z289,Z3871,(R (R Z6937 u13 13) u77 77),Z289⟩,⟨(R u26 Z1333 26),Z4646,(R (R Z7466 u13 13) u77 77),(R u26 Z1333 26)⟩,⟨(R u112 Z2058 112),Z5251,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2993,(R Z6115 u82 82),Z2993,Z2993⟩⟩,⟨⟨Z492,Z4088,(R (R Z7089 u82 82) u116 116),Z492⟩,⟨(R u32 Z1535 32),(R Z4793 u107 107),(R Z7599 u116 116),(R u32 Z1535 32)⟩,⟨Z2205,Z5447,Z2205,Z2205⟩,⟨Z3190,(R (R (R Z6326 u13 13) u77 77) u116 116),Z3190,Z3190⟩⟩,⟨⟨Z749,Z4250,Z7248,Z749⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z4973 u107 107),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z5674 u107 107),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,Z6573,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R Z6798 u82 82),(R u1 Z102 1)⟩,⟨(R u21 Z1151 21),Z4518,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),(R u21 Z1151 21)⟩,⟨Z1958,Z5136,Z1958,Z1958⟩,⟨Z2775,Z5864,Z2775,Z2775⟩⟩,⟨⟨Z328,Z3974,(R Z6960 u89 89),Z328⟩,⟨Z1403,(R Z4690 u107 107),(R (R Z7488 u13 13) u77 77),Z1403⟩,⟨Z2116,Z5296,Z2116,Z2116⟩,⟨Z3032,Z6199,Z3032,Z3032⟩⟩,⟨⟨Z541,Z4126,(R Z7161 u116 116),Z541⟩,⟨(R u32 Z1580 32),(R Z4883 u107 107),(R Z7700 u89 89),(R u32 Z1580 32)⟩,⟨(R u48 Z2260 48),Z5474,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3236 u55 55),(R Z6351 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4292 u107 107),Z7273,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u51 Z1784 51),Z5010,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2436 112),Z5707,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3488,Z6617,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3758,(R Z6830 u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1212 32),Z4560,(R (R Z7418 u13 13) u77 77),(R u32 Z1212 32)⟩,⟨Z1992,(R Z5172 u107 107),Z1992,Z1992⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z5974 u82 82),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z354,Z4014,Z7007,Z354⟩,⟨(R u32 (R u26 Z1425 26) 32),Z4733,(R Z7523 u82 82),(R u32 (R u26 Z1425 26) 32)⟩,⟨Z2158,Z5352,Z2158,Z2158⟩,⟨(R Z3100 u116 116),Z6241,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z593,(R Z4168 u107 107),(R (R Z7194 u13 13) u77 77),Z593⟩,⟨(R u32 Z1631 32),Z4919,(R Z7725 u89 89),(R u32 Z1631 32)⟩,⟨Z2326,Z5505,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6418,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z990,Z4334,(R (R Z7299 u13 13) u77 77),Z990⟩,⟨Z1840,Z5034,Z1840,Z1840⟩,⟨(R u112 Z2475 112),(R Z5741 u107 107),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3528,Z6688,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z258,Z3830,(R (R Z6902 u13 13) u77 77),Z258⟩,⟨(R u26 Z1255 26),Z4596,(R (R (R Z7447 u13 13) u77 77) u116 116),(R u26 Z1255 26)⟩,⟨(R u119 Z2020 119),Z5208,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2930 113),(R (R Z6041 u13 13) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z398,Z4052,Z7059,Z398⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4761,(R (R Z7555 u82 82) u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2180,Z5383,Z2180,Z2180⟩,⟨Z3141,(R (R Z6298 u13 13) u77 77),Z3141,Z3141⟩⟩,⟨⟨Z714,Z4210,(R Z7214 u82 82),Z714⟩,⟨(R u96 Z1652 96),Z4943,Z7773,(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z5579,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3341,(R Z6532 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4382,Z7325,(R (R Z1037 u82 82) u116 116)⟩,⟨Z1871,Z5062,Z1871,Z1871⟩,⟨(R u113 Z2519 113),(R Z5777 u107 107),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R Z6750 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z6784 u13 13) u77 77),(R u1 Z41 1)⟩,⟨Z1114,Z4486,(R Z7371 u116 116),Z1114⟩,⟨Z1934,Z5092,Z1934,Z1934⟩,⟨Z2648,Z5837,Z2648,Z2648⟩⟩,⟨⟨(R Z296 u66 66),Z3875,(R (R Z6943 u13 13) u77 77),(R Z296 u66 66)⟩,⟨Z1372,Z4658,(R (R Z7471 u13 13) u77 77),Z1372⟩,⟨(R u112 Z2067 112),Z5258,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2997 u90 90),(R Z6146 u116 116),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4096,(R Z7101 u116 116),(R (R Z509 u66 66) u90 90)⟩,⟨(R u96 Z1559 96),Z4808,(R Z7621 u116 116),(R u96 Z1559 96)⟩,⟨Z2211,Z5453,Z2211,Z2211⟩,⟨Z3201,(R (R Z6331 u13 13) u77 77),Z3201,Z3201⟩⟩,⟨⟨(R Z772 u77 77),Z4266,Z7252,(R Z772 u77 77)⟩,⟨Z1750,Z4992,Z1750,Z1750⟩,⟨(R u48 Z2403 48),Z5680,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,(R Z6580 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3710,(R Z6803 u82 82),Z146⟩,⟨(R u119 Z1181 119),Z4528,(R (R (R Z7404 u13 13) u77 77) u82 82),(R u119 Z1181 119)⟩,⟨Z1966,Z5141,Z1966,Z1966⟩,⟨(R Z2781 u117 117),Z5868,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z335,Z3982,(R Z6983 u89 89),Z335⟩,⟨(R Z1407 u89 89),Z4702,(R (R Z7495 u82 82) u116 116),(R Z1407 u89 89)⟩,⟨(R Z2133 u107 107),Z5305,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R (R Z3050 u107 107) u115 115),Z6208,(R (R Z3050 u107 107) u115 115),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z560 u67 67) u107 107),Z4134,(R Z7177 u89 89),(R (R Z560 u67 67) u107 107)⟩,⟨(R u96 Z1600 96),Z4904,(R Z7707 u89 89),(R u96 Z1600 96)⟩,⟨(R u112 Z2281 112),Z5480,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u119 Z3252 119),(R Z6366 u82 82),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4302,(R Z7280 u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u107 107) u115 115),(R Z5015 u107 107),(R (R (R Z1815 u67 67) u107 107) u115 115),(R (R (R Z1815 u67 67) u107 107) u115 115)⟩,⟨(R u48 Z2458 48),Z5716,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R Z6630 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3762,Z6839,Z194⟩,⟨(R u32 Z1219 32),(R Z4568 u107 107),(R (R (R Z7434 u13 13) u77 77) u89 89),(R u32 Z1219 32)⟩,⟨Z2004,(R Z5181 u107 107),Z2004,Z2004⟩,⟨(R Z2861 u55 55),Z5994,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z374,Z4024,Z7017,Z374⟩,⟨(R u32 Z1432 32),Z4737,(R Z7528 u82 82),(R u32 Z1432 32)⟩,⟨Z2165,(R Z5357 u107 107),Z2165,Z2165⟩,⟨Z3105,Z6256,Z3105,Z3105⟩⟩,⟨⟨Z601,Z4178,(R (R Z7199 u13 13) u77 77),Z601⟩,⟨(R u32 Z1637 32),Z4923,Z7733,(R u32 Z1637 32)⟩,⟨Z2333,Z5535,Z2333,Z2333⟩,⟨Z3321,(R Z6426 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z999,Z4344,(R (R Z7304 u13 13) u77 77),Z999⟩,⟨Z1846,Z5040,Z1846,Z1846⟩,⟨(R u112 Z2479 112),Z5745,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3559,Z6714,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z267,Z3854,Z6909,Z267⟩,⟨(R u26 Z1313 26),Z4604,(R (R Z7452 u13 13) u77 77),(R u26 Z1313 26)⟩,⟨Z2025,Z5215,Z2025,Z2025⟩,⟨Z2958,(R Z6046 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z405,Z4060,(R (R Z7072 u13 13) u77 77),Z405⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4768,(R Z7578 u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2184,(R Z5397 u107 107),Z2184,Z2184⟩,⟨(R Z3155 u117 117),(R (R Z6309 u13 13) u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z718 u77 77),Z4218,(R Z7221 u116 116),(R Z718 u77 77)⟩,⟨(R u96 Z1656 96),Z4954,Z7780,(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z5656,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3378,Z6536,Z3378,Z3378⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4390,(R Z7345 u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5066,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2554 113),Z5788,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,Z6755,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3641,(R Z6765 u82 82),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4406,(R Z7351 u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1912,Z5071,Z1912,Z1912⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z5805 u107 107),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z276,Z3862,Z6915,Z276⟩,⟨(R u26 Z1322 26),Z4620,(R (R Z7458 u13 13) u77 77),(R u26 Z1322 26)⟩,⟨(R u48 Z2039 48),Z5226,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,Z6084,Z2973,Z2973⟩⟩,⟨⟨Z459,Z4074,(R (R Z7077 u13 13) u77 77),Z459⟩,⟨(R u32 Z1522 32),Z4775,(R Z7585 u89 89),(R u32 Z1522 32)⟩,⟨Z2191,Z5410,Z2191,Z2191⟩,⟨Z3164,(R (R Z6316 u13 13) u77 77),Z3164,Z3164⟩⟩,⟨⟨Z724,(R Z4230 u107 107),(R Z7240 u89 89),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4961,(R Z7818 u116 116),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),Z5665,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z6557,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R (R Z6790 u13 13) u77 77),(R u1 Z89 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4502,Z7381,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1950,Z5101,Z1950,Z1950⟩,⟨Z2754,Z5846,Z2754,Z2754⟩⟩,⟨⟨Z305,Z3880,(R Z6949 u82 82),Z305⟩,⟨Z1380,Z4672,(R (R (R Z7477 u13 13) u77 77) u116 116),Z1380⟩,⟨(R u112 Z2076 112),Z5264,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3009,(R Z6180 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z518,Z4110,(R Z7125 u89 89),Z518⟩,⟨(R u32 Z1573 32),Z4850,(R (R Z7691 u89 89) u116 116),(R u32 Z1573 32)⟩,⟨(R u48 Z2247 48),Z5462,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,(R (R Z6344 u13 13) u77 77),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4276,Z7258,(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u66 66),Z4997,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2408 48),(R Z5693 u107 107),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3458,Z6596,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z163,Z3721,Z6809,Z163⟩,⟨(R u119 Z1194 119),Z4542,(R (R (R Z7410 u13 13) u77 77) u82 82),(R u119 Z1194 119)⟩,⟨Z1971,Z5155,Z1971,Z1971⟩,⟨(R u119 Z2821 119),Z5926,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z346,Z3992,(R Z6989 u89 89),Z346⟩,⟨(R Z1412 u89 89),Z4714,(R (R Z7514 u82 82) u89 89),(R Z1412 u89 89)⟩,⟨Z2139,Z5312,Z2139,Z2139⟩,⟨Z3077,Z6221,Z3077,Z3077⟩⟩,⟨⟨Z567,Z4152,Z7185,Z567⟩,⟨(R u96 Z1605 96),Z4910,(R Z7713 u89 89),(R u96 Z1605 96)⟩,⟨Z2295,(R Z5494 u107 107),Z2295,Z2295⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6384 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u51 Z955 51),Z4316,Z7291,(R u51 Z955 51)⟩,⟨Z1821,Z5022,Z1821,Z1821⟩,⟨(R u48 Z2465 48),Z5724,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3515,(R Z6656 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3816,(R Z6863 u116 116),(R u1 Z207 1)⟩,⟨(R u96 Z1236 96),Z4578,(R (R (R Z7439 u13 13) u77 77) u89 89),(R u96 Z1236 96)⟩,⟨(R u119 Z2013 119),Z5192,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2869 119),(R Z6008 u116 116),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z380,Z4034,Z7034,Z380⟩,⟨(R u96 Z1457 96),Z4749,(R Z7536 u82 82),(R u96 Z1457 96)⟩,⟨Z2170,Z5371,Z2170,Z2170⟩,⟨(R (R Z3130 u53 53) u57 57),Z6276,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z616,Z4190,(R Z7206 u82 82),Z616⟩,⟨(R u96 Z1645 96),(R Z4931 u107 107),Z7751,(R u96 Z1645 96)⟩,⟨(R Z2344 u77 77),Z5554,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3327,(R Z6505 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z1010,Z4354,(R Z7311 u82 82),Z1010⟩,⟨Z1859,Z5049,Z1859,Z1859⟩,⟨(R u112 Z2484 112),Z5751,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3569,(R Z6725 u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R Z6773 u116 116),(R u65 Z31 65)⟩,⟨Z1095,Z4418,Z7359,Z1095⟩,⟨(R Z1922 u117 117),Z5079,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 Z2633 51),Z5813,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z283,Z3868,(R Z6926 u116 116),Z283⟩,⟨(R u26 Z1328 26),Z4634,(R (R (R Z7462 u13 13) u77 77) u116 116),(R u26 Z1328 26)⟩,⟨(R u48 Z2047 48),Z5247,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2984,(R (R Z6112 u13 13) u77 77),Z2984,Z2984⟩⟩,⟨⟨(R u26 Z478 26),Z4082,(R Z7082 u82 82),(R u26 Z478 26)⟩,⟨(R u32 (R u26 Z1532 26) 32),Z4779,Z7594,(R u32 (R u26 Z1532 26) 32)⟩,⟨Z2201,Z5429,Z2201,Z2201⟩,⟨Z3182,(R (R Z6321 u13 13) u77 77),Z3182,Z3182⟩⟩,⟨⟨(R Z746 u13 13),Z4240,(R Z7245 u89 89),(R Z746 u13 13)⟩,⟨Z1725,Z4969,Z1725,Z1725⟩,⟨(R u112 Z2386 112),Z5671,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,Z6568,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3697,(R (R Z6795 u82 82) u89 89),(R u1 Z99 1)⟩,⟨(R Z1147 u82 82),Z4512,(R Z7387 u116 116),(R Z1147 u82 82)⟩,⟨Z1955,Z5128,Z1955,Z1955⟩,⟨Z2772,(R Z5856 u107 107),Z2772,Z2772⟩⟩,⟨⟨Z320,Z3884,(R Z6954 u82 82),Z320⟩,⟨Z1394,(R Z4682 u107 107),(R (R Z7482 u13 13) u77 77),Z1394⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5279 u107 107),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3019 51),Z6193,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z533 u9 9),Z4120,Z7143,(R Z533 u9 9)⟩,⟨(R u32 Z1577 32),Z4858,(R Z7696 u89 89),(R u32 Z1577 32)⟩,⟨(R u48 Z2254 48),Z5468,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3233 u55 55),(R (R Z6348 u13 13) u77 77),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4286,(R Z7266 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u51 Z1771 51),Z5005,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2430 112),Z5701,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3464,(R Z6606 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z186,Z3735,Z6816,Z186⟩,⟨(R u32 Z1206 32),Z4554,(R (R Z7415 u13 13) u77 77),(R u32 Z1206 32)⟩,⟨Z1977,Z5160,Z1977,Z1977⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5958,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4008,Z6996,(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z4726,(R (R Z7519 u82 82) u89 89),(R u32 Z1419 32)⟩,⟨Z2146,(R Z5321 u107 107),Z2146,Z2146⟩,⟨Z3088,(R (R Z6234 u13 13) u77 77),Z3088,Z3088⟩⟩,⟨⟨Z588,Z4162,(R (R (R Z7191 u13 13) u77 77) u89 89),Z588⟩,⟨(R u32 Z1627 32),Z4914,(R (R Z7720 u89 89) u116 116),(R u32 Z1627 32)⟩,⟨Z2316,Z5501,Z2316,Z2316⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6398 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4328,(R (R (R Z7296 u13 13) u77 77) u89 89),(R (R Z986 u67 67) u115 115)⟩,⟨Z1830,Z5028,Z1830,Z1830⟩,⟨(R u112 Z2472 112),Z5736,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,(R Z6672 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3827,(R Z6887 u82 82),(R u65 Z233 65)⟩,⟨(R u96 Z1244 96),Z4588,(R (R Z7444 u13 13) u77 77),(R u96 Z1244 96)⟩,⟨(R u119 Z2017 119),Z5198,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2921 113),Z6036,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z389,Z4046,(R (R Z7053 u13 13) u77 77),Z389⟩,⟨Z1479,Z4757,(R Z7543 u82 82),Z1479⟩,⟨Z2177,Z5377,Z2177,Z2177⟩,⟨Z3135,(R (R (R Z6293 u13 13) u77 77) u82 82),Z3135,Z3135⟩⟩,⟨⟨(R Z694 u13 13),Z4198,(R Z7210 u82 82),(R Z694 u13 13)⟩,⟨(R u96 Z1649 96),Z4935,(R Z7758 u116 116),(R u96 Z1649 96)⟩,⟨Z2348,Z5570,Z2348,Z2348⟩,⟨Z3335,(R Z6524 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1021,Z4368,(R Z7318 u82 82),Z1021⟩,⟨(R Z1868 u116 116),Z5057,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2509 113),(R Z5768 u107 107),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z6742 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3661,(R (R Z6780 u13 13) u77 77),(R u1 Z37 1)⟩,⟨(R u21 Z1102 21),Z4478,Z7368,(R u21 Z1102 21)⟩,⟨Z1929,Z5087,Z1929,Z1929⟩,⟨Z2645,Z5822,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3872,(R (R Z6938 u13 13) u77 77),Z293⟩,⟨Z1360,(R Z4650 u107 107),(R (R Z7467 u13 13) u77 77),Z1360⟩,⟨(R u112 Z2061 112),Z5254,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2994 u90 90),Z6120,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z498,Z4090,(R Z7090 u82 82),Z498⟩,⟨(R u96 Z1547 96),Z4802,Z7603,(R u96 Z1547 96)⟩,⟨Z2208,(R Z5448 u107 107),Z2208,Z2208⟩,⟨Z3191,(R (R (R Z6328 u13 13) u77 77) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z768,Z4254,Z7249,Z768⟩,⟨(R (R Z1736 u33 33) u50 50),Z4974,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z5675,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3436,Z6574,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,(R Z6799 u82 82),(R u1 Z103 1)⟩,⟨(R u21 Z1159 21),Z4520,(R (R (R Z7401 u13 13) u77 77) u82 82),(R u21 Z1159 21)⟩,⟨Z1959,Z5137,Z1959,Z1959⟩,⟨Z2776,Z5865,Z2776,Z2776⟩⟩,⟨⟨Z329,Z3976,Z6966,Z329⟩,⟨Z1404,(R Z4692 u107 107),(R (R Z7490 u82 82) u89 89),Z1404⟩,⟨Z2128,Z5297,Z2128,Z2128⟩,⟨(R (R Z3046 u107 107) u115 115),Z6201,(R (R Z3046 u107 107) u115 115),(R (R Z3046 u107 107) u115 115)⟩⟩,⟨⟨Z544,Z4128,(R (R Z7173 u13 13) u77 77),Z544⟩,⟨(R u32 Z1581 32),Z4887,(R Z7702 u89 89),(R u32 Z1581 32)⟩,⟨(R u48 Z2261 48),(R Z5475 u107 107),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u119 Z3248 119),(R (R Z6357 u82 82) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4294,Z7275,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u51 Z1785 51),Z5011,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2437 112),Z5710,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3489,Z6624,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3759,(R (R Z6833 u89 89) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z4562,(R (R Z7420 u13 13) u77 77),(R u32 Z1215 32)⟩,⟨(R Z1998 u55 55),Z5173,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5977,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z356,Z4016,(R Z7010 u116 116),Z356⟩,⟨(R u32 (R u26 Z1426 26) 32),Z4734,(R Z7524 u82 82),(R u32 (R u26 Z1426 26) 32)⟩,⟨Z2159,Z5353,Z2159,Z2159⟩,⟨Z3101,Z6244,Z3101,Z3101⟩⟩,⟨⟨Z594,Z4170,(R (R Z7195 u13 13) u77 77),Z594⟩,⟨(R u32 Z1633 32),Z4920,(R Z7726 u89 89),(R u32 Z1633 32)⟩,⟨Z2327,Z5506,Z2327,Z2327⟩,⟨Z3317,Z6420,Z3317,Z3317⟩⟩,⟨⟨Z991,Z4336,(R (R Z7300 u13 13) u77 77),Z991⟩,⟨Z1843,Z5035,Z1843,Z1843⟩,⟨(R u112 Z2476 112),(R Z5742 u107 107),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3533,Z6701,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z261,Z3831,(R Z6903 u82 82),Z261⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z4598 u107 107),(R (R Z7448 u13 13) u77 77),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2021,Z5211,Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R (R Z6042 u13 13) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z401,Z4054,Z7066,Z401⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z4762 u107 107),(R (R Z7556 u82 82) u116 116),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2181,(R Z5384 u107 107),Z2181,Z2181⟩,⟨Z3147,(R (R (R Z6306 u13 13) u77 77) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z715,Z4212,(R Z7216 u89 89),Z715⟩,⟨(R u96 Z1653 96),Z4945,Z7774,(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z5583,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z6533,Z3352,Z3352⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4384,(R Z7326 u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1873,Z5063,Z1873,Z1873⟩,⟨(R u113 Z2520 113),Z5781,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3617,Z6751,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R (R Z6785 u13 13) u77 77),(R u1 Z42 1)⟩,⟨Z1121,(R Z4490 u107 107),Z7374,Z1121⟩,⟨Z1937,Z5093,Z1937,Z1937⟩,⟨Z2734,(R Z5838 u107 107),Z2734,Z2734⟩⟩,⟨⟨(R Z298 u66 66),Z3876,(R (R Z6944 u13 13) u77 77),(R Z298 u66 66)⟩,⟨Z1373,Z4662,(R (R Z7472 u13 13) u77 77),Z1373⟩,⟨(R u112 Z2070 112),Z5259,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2998 u90 90),Z6158,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R Z4098 u107 107),(R Z7119 u89 89),(R (R Z510 u66 66) u90 90)⟩,⟨(R u96 Z1560 96),Z4811,Z7630,(R u96 Z1560 96)⟩,⟨Z2212,Z5454,Z2212,Z2212⟩,⟨Z3202,(R (R Z6332 u13 13) u77 77),Z3202,Z3202⟩⟩,⟨⟨(R Z773 u77 77),Z4268,Z7254,(R Z773 u77 77)⟩,⟨Z1755,Z4993,Z1755,Z1755⟩,⟨(R u48 Z2404 48),Z5685,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,Z6584,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3713,(R Z6804 u82 82),Z158⟩,⟨(R u119 Z1184 119),(R Z4530 u107 107),(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),(R u119 Z1184 119)⟩,⟨Z1967,Z5143,Z1967,Z1967⟩,⟨(R Z2782 u117 117),Z5870,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z336,Z3984,(R Z6984 u89 89),Z336⟩,⟨(R Z1408 u89 89),Z4704,(R Z7496 u82 82),(R Z1408 u89 89)⟩,⟨Z2134,Z5307,Z2134,Z2134⟩,⟨(R (R Z3051 u107 107) u115 115),(R Z6209 u116 116),(R (R Z3051 u107 107) u115 115),(R (R Z3051 u107 107) u115 115)⟩⟩,⟨⟨(R (R Z562 u67 67) u107 107),Z4142,Z7178,(R (R Z562 u67 67) u107 107)⟩,⟨(R u96 Z1601 96),Z4905,(R Z7709 u89 89),(R u96 Z1601 96)⟩,⟨(R u112 Z2285 112),(R Z5488 u107 107),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u119 Z3254 119),(R Z6368 u82 82),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z936,Z4306,(R Z7281 u116 116),Z936⟩,⟨(R (R (R Z1817 u67 67) u107 107) u115 115),Z5016,(R (R (R Z1817 u67 67) u107 107) u115 115),(R (R (R Z1817 u67 67) u107 107) u115 115)⟩,⟨(R u48 Z2459 48),Z5718,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R Z6632 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,Z6841,(R u1 Z195 1)⟩,⟨(R u32 Z1221 32),Z4570,(R (R (R Z7435 u13 13) u77 77) u89 89),(R u32 Z1221 32)⟩,⟨(R u119 Z2006 119),(R Z5182 u107 107),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2862 u55 55),Z5996,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z375,(R Z4026 u107 107),(R Z7024 u116 116),Z375⟩,⟨(R u96 Z1444 96),Z4740,(R Z7530 u82 82),(R u96 Z1444 96)⟩,⟨Z2166,Z5362,Z2166,Z2166⟩,⟨Z3108,Z6260,Z3108,Z3108⟩⟩,⟨⟨Z605,Z4182,(R (R Z7200 u13 13) u77 77),Z605⟩,⟨(R u32 Z1639 32),Z4926,Z7738,(R u32 Z1639 32)⟩,⟨Z2335,Z5537,Z2335,Z2335⟩,⟨Z3322,Z6432,Z3322,Z3322⟩⟩,⟨⟨Z1001,(R Z4346 u107 107),(R (R Z7305 u13 13) u77 77),Z1001⟩,⟨Z1848,Z5041,Z1848,Z1848⟩,⟨(R u112 Z2480 112),Z5746,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3560,(R (R Z6716 u13 13) u77 77),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z268,Z3858,Z6910,Z268⟩,⟨(R u26 Z1314 26),Z4606,(R (R Z7453 u13 13) u77 77),(R u26 Z1314 26)⟩,⟨Z2030,Z5217,Z2030,Z2030⟩,⟨(R u26 Z2959 26),(R Z6048 u82 82),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4062,(R (R Z7073 u13 13) u77 77),(R u65 Z434 65)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4769,(R Z7579 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2185,Z5398,Z2185,Z2185⟩,⟨(R Z3156 u117 117),(R (R Z6310 u13 13) u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z719 u77 77),Z4220,Z7224,(R Z719 u77 77)⟩,⟨(R u96 Z1657 96),Z4956,(R Z7785 u116 116),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),(R Z5657 u107 107),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3380,Z6541,Z3380,Z3380⟩⟩,⟨⟨(R u21 Z1044 21),Z4394,(R Z7346 u89 89),(R u21 Z1044 21)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z5067 u107 107),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2556 113),(R Z5796 u107 107),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,(R Z6758 u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3644,Z6766,(R u65 Z28 65)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4410,Z7353,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1918 u117 117),Z5072,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z5806 u107 107),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z277,Z3863,(R Z6918 u82 82),Z277⟩,⟨(R u26 Z1324 26),Z4622,(R (R Z7459 u13 13) u77 77),(R u26 Z1324 26)⟩,⟨(R u48 Z2041 48),Z5228,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2975,Z6102,Z2975,Z2975⟩⟩,⟨⟨(R u26 Z471 26),Z4076,(R (R Z7079 u13 13) u77 77),(R u26 Z471 26)⟩,⟨(R u32 Z1523 32),Z4776,(R Z7586 u89 89),(R u32 Z1523 32)⟩,⟨Z2192,Z5411,Z2192,Z2192⟩,⟨Z3165,(R (R Z6317 u13 13) u77 77),Z3165,Z3165⟩⟩,⟨⟨Z741,Z4234,(R Z7241 u89 89),Z741⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4962,(R Z7820 u116 116),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),(R Z5666 u107 107),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,Z6561,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,(R (R Z6791 u13 13) u77 77),(R u1 Z90 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4506,(R Z7383 u116 116),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1951,Z5104,Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),Z5849,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z308,Z3881,(R Z6950 u82 82),Z308⟩,⟨Z1382,(R Z4674 u107 107),(R (R (R Z7478 u13 13) u77 77) u116 116),Z1382⟩,⟨Z2079,Z5266,Z2079,Z2079⟩,⟨(R u51 Z3016 51),Z6181,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z519,Z4114,Z7134,Z519⟩,⟨(R u32 Z1574 32),Z4854,(R Z7692 u89 89),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),Z5463,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3210,(R (R Z6345 u13 13) u77 77),Z3210,Z3210⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4278,(R Z7259 u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u66 66),Z5000,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2409 48),(R Z5696 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3460,Z6600,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3722,Z6811,Z164⟩,⟨(R Z1195 u85 85),Z4546,(R (R (R Z7412 u13 13) u77 77) u89 89),(R Z1195 u85 85)⟩,⟨Z1972,Z5156,Z1972,Z1972⟩,⟨(R u119 Z2822 119),Z5934,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z347 u67 67),Z3994,(R Z6990 u89 89),(R Z347 u67 67)⟩,⟨Z1413,Z4718,(R (R Z7515 u82 82) u89 89),Z1413⟩,⟨Z2141,Z5315,Z2141,Z2141⟩,⟨Z3078,Z6224,Z3078,Z3078⟩⟩,⟨⟨Z580,Z4154,Z7186,Z580⟩,⟨(R u96 Z1606 96),Z4911,(R Z7715 u89 89),(R u96 Z1606 96)⟩,⟨Z2301,(R Z5495 u107 107),Z2301,Z2301⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6390 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z957 u17 17),Z4322,Z7292,(R Z957 u17 17)⟩,⟨Z1822,(R Z5023 u107 107),Z1822,Z1822⟩,⟨(R u48 Z2467 48),Z5727,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3517,(R Z6664 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3817,(R Z6871 u116 116),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1238 96),Z4582,(R (R (R Z7441 u13 13) u77 77) u89 89),(R u96 Z1238 96)⟩,⟨Z2014,Z5194,Z2014,Z2014⟩,⟨(R u119 Z2870 119),Z6020,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z383,Z4038,(R Z7042 u89 89),Z383⟩,⟨(R u96 Z1458 96),Z4751,(R Z7537 u82 82),(R u96 Z1458 96)⟩,⟨Z2171,Z5372,Z2171,Z2171⟩,⟨(R (R Z3131 u53 53) u57 57),Z6284,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z617,Z4192,(R Z7207 u82 82),Z617⟩,⟨(R u96 Z1646 96),Z4932,Z7752,(R u96 Z1646 96)⟩,⟨(R Z2345 u77 77),Z5557,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3328,(R Z6506 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1011,Z4358,(R Z7313 u82 82),Z1011⟩,⟨(R Z1865 u116 116),Z5050,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2485 112),Z5752,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3572,Z6726,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3656,Z6776,(R u65 Z32 65)⟩,⟨(R u21 Z1096 21),Z4470,Z7360,(R u21 Z1096 21)⟩,⟨(R Z1923 u117 117),Z5081,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 Z2634 51),Z5815,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z287,Z3869,(R (R (R Z6932 u13 13) u77 77) u82 82),Z287⟩,⟨(R u26 Z1329 26),Z4638,(R (R Z7463 u13 13) u77 77),(R u26 Z1329 26)⟩,⟨(R u48 Z2048 48),Z5248,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2986,(R Z6113 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z486,Z4084,(R Z7086 u82 82),Z486⟩,⟨(R u32 Z1533 32),Z4781,Z7595,(R u32 Z1533 32)⟩,⟨Z2203,Z5444,Z2203,Z2203⟩,⟨Z3184,(R (R Z6322 u13 13) u77 77),Z3184,Z3184⟩⟩,⟨⟨(R Z747 u13 13),Z4242,(R Z7246 u89 89),(R Z747 u13 13)⟩,⟨Z1727,Z4970,Z1727,Z1727⟩,⟨(R u112 Z2387 112),Z5672,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,Z6569,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,(R Z6796 u82 82),(R u1 Z100 1)⟩,⟨Z1148,Z4514,Z7395,Z1148⟩,⟨Z1956,Z5129,Z1956,Z1956⟩,⟨Z2773,(R Z5859 u107 107),Z2773,Z2773⟩⟩,⟨⟨Z323,Z3885,(R Z6956 u82 82),Z323⟩,⟨Z1395,(R Z4686 u107 107),(R (R Z7486 u13 13) u77 77),Z1395⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5289,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3026,Z6195,Z3026,Z3026⟩⟩,⟨⟨(R Z536 u9 9),Z4122,Z7147,(R Z536 u9 9)⟩,⟨(R u32 Z1578 32),Z4861,(R Z7697 u89 89),(R u32 Z1578 32)⟩,⟨(R u48 Z2255 48),Z5471,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3234,(R Z6349 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4288,Z7267,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u51 Z1773 51),(R Z5006 u107 107),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2431 112),Z5704,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,(R Z6608 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z187,Z3741,Z6817,Z187⟩,⟨(R u32 Z1209 32),Z4556,(R (R Z7416 u13 13) u77 77),(R u32 Z1209 32)⟩,⟨Z1988,Z5163,Z1988,Z1988⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z5970 u13 13) u77 77),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4010,Z6998,(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z4730,(R (R Z7520 u82 82) u89 89),(R u32 Z1420 32)⟩,⟨Z2156,Z5326,Z2156,Z2156⟩,⟨Z3094,(R Z6237 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z590,Z4164,(R (R Z7192 u13 13) u77 77),Z590⟩,⟨(R u32 Z1628 32),(R Z4915 u107 107),(R (R Z7721 u89 89) u116 116),(R u32 Z1628 32)⟩,⟨(R Z2318 u13 13),Z5502,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6400 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4330,(R (R Z7297 u13 13) u77 77),(R (R Z988 u67 67) u115 115)⟩,⟨Z1831,Z5029,Z1831,Z1831⟩,⟨(R u112 Z2473 112),Z5737,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,Z6680,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3828,(R Z6890 u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1245 96),Z4590,(R (R Z7445 u13 13) u77 77),(R u96 Z1245 96)⟩,⟨Z2018,Z5201,Z2018,Z2018⟩,⟨(R u113 Z2924 113),Z6037,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z391,Z4048,(R Z7054 u82 82),Z391⟩,⟨(R u21 Z1481 21),Z4758,(R Z7549 u82 82),(R u21 Z1481 21)⟩,⟨Z2178,Z5381,Z2178,Z2178⟩,⟨Z3137,(R (R (R Z6294 u13 13) u77 77) u82 82),Z3137,Z3137⟩⟩,⟨⟨(R Z695 u13 13),Z4200,(R Z7212 u82 82),(R Z695 u13 13)⟩,⟨(R u96 Z1650 96),Z4937,Z7760,(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z5571,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3337,(R Z6525 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1023,Z4374,Z7323,Z1023⟩,⟨(R Z1869 u116 116),Z5058,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2510 113),Z5772,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z6748,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R (R (R Z6782 u13 13) u77 77) u89 89),(R u1 Z38 1)⟩,⟨(R u21 Z1105 21),Z4482,Z7369,(R u21 Z1105 21)⟩,⟨Z1930,Z5090,Z1930,Z1930⟩,⟨Z2646,(R Z5826 u107 107),Z2646,Z2646⟩⟩,⟨⟨(R Z294 u66 66),Z3873,(R (R (R Z6940 u13 13) u77 77) u116 116),(R Z294 u66 66)⟩,⟨Z1362,Z4654,(R (R (R Z7468 u13 13) u77 77) u116 116),Z1362⟩,⟨(R u112 Z2064 112),Z5256,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2995 u90 90),Z6129,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R (R Z506 u66 66) u90 90),Z4092,(R Z7093 u82 82),(R (R Z506 u66 66) u90 90)⟩,⟨(R u96 Z1548 96),Z4804,Z7615,(R u96 Z1548 96)⟩,⟨Z2209,Z5449,Z2209,Z2209⟩,⟨Z3192,(R (R Z6329 u13 13) u77 77),Z3192,Z3192⟩⟩,⟨⟨Z770,Z4256,Z7250,Z770⟩,⟨(R (R Z1737 u33 33) u50 50),Z4977,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2401,Z5678,Z2401,Z2401⟩,⟨Z3437,Z6576,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R (R Z6800 u82 82) u116 116),(R u1 Z104 1)⟩,⟨(R u21 Z1160 21),Z4522,(R (R (R Z7402 u13 13) u77 77) u82 82),(R u21 Z1160 21)⟩,⟨Z1960,Z5138,Z1960,Z1960⟩,⟨Z2779,Z5866,Z2779,Z2779⟩⟩,⟨⟨Z330,Z3978,Z6969,Z330⟩,⟨Z1405,Z4694,(R Z7491 u82 82),Z1405⟩,⟨(R Z2130 u107 107),(R Z5301 u107 107),(R Z2130 u107 107),(R Z2130 u107 107)⟩,⟨(R Z3047 u115 115),Z6205,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z550,Z4130,(R Z7174 u82 82),Z550⟩,⟨(R u32 Z1582 32),Z4900,(R Z7703 u89 89),(R u32 Z1582 32)⟩,⟨(R u112 Z2279 112),Z5476,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3249,(R (R Z6359 u82 82) u89 89),Z3249,Z3249⟩⟩,⟨⟨(R u26 Z894 26),Z4296,Z7277,(R u26 Z894 26)⟩,⟨(R Z1787 u33 33),Z5012,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2456 48),(R Z5711 u107 107),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,Z6628,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3760,(R Z6836 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z4564,(R (R Z7421 u13 13) u77 77),(R u32 Z1216 32)⟩,⟨(R Z2001 u55 55),Z5176,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2840,Z5979,Z2840,Z2840⟩⟩,⟨⟨Z357,Z4018,Z7013,Z357⟩,⟨(R u32 Z1430 32),Z4735,(R (R Z7525 u82 82) u116 116),(R u32 Z1430 32)⟩,⟨Z2162,Z5354,Z2162,Z2162⟩,⟨(R Z3103 u116 116),Z6253,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z595,Z4172,(R (R (R Z7196 u13 13) u77 77) u116 116),Z595⟩,⟨(R u32 Z1634 32),Z4921,(R Z7730 u89 89),(R u32 Z1634 32)⟩,⟨Z2329,Z5507,Z2329,Z2329⟩,⟨Z3318,Z6422,Z3318,Z3318⟩⟩,⟨⟨Z992,Z4338,(R (R (R Z7301 u13 13) u77 77) u116 116),Z992⟩,⟨Z1844,(R Z5036 u107 107),Z1844,Z1844⟩,⟨(R u112 Z2477 112),Z5743,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3540,Z6708,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z262,Z3832,(R Z6906 u89 89),Z262⟩,⟨(R u26 Z1309 26),(R Z4600 u107 107),(R (R Z7450 u13 13) u77 77),(R u26 Z1309 26)⟩,⟨(R u119 Z2022 119),Z5212,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2936 113),(R (R Z6044 u13 13) u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z403,Z4056,(R (R (R Z7068 u13 13) u77 77) u82 82),Z403⟩,⟨(R (R Z1515 u77 77) u89 89),Z4763,(R Z7558 u82 82),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2182,Z5385,Z2182,Z2182⟩,⟨(R Z3152 u117 117),(R (R (R Z6307 u13 13) u77 77) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z716,Z4214,Z7217,Z716⟩,⟨(R u96 Z1654 96),(R Z4946 u107 107),(R Z7776 u116 116),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z5653,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3372,Z6534,Z3372,Z3372⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4386,Z7330,(R (R Z1039 u82 82) u116 116)⟩,⟨Z1880,Z5064,Z1880,Z1880⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z5782,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3618,(R Z6753 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3672,(R (R Z6786 u13 13) u77 77),(R u1 Z43 1)⟩,⟨Z1137,Z4494,Z7375,Z1137⟩,⟨Z1943,Z5095,Z1943,Z1943⟩,⟨Z2748,(R Z5841 u107 107),Z2748,Z2748⟩⟩,⟨⟨(R Z299 u66 66),Z3877,(R (R Z6945 u13 13) u77 77),(R Z299 u66 66)⟩,⟨Z1374,Z4666,(R (R Z7473 u13 13) u77 77),Z1374⟩,⟨(R u112 Z2071 112),Z5261,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z6164,Z2999,Z2999⟩⟩,⟨⟨(R (R Z511 u66 66) u90 90),Z4102,(R Z7120 u89 89),(R (R Z511 u66 66) u90 90)⟩,⟨(R u96 Z1561 96),Z4812,(R Z7688 u89 89),(R u96 Z1561 96)⟩,⟨Z2214,Z5455,Z2214,Z2214⟩,⟨Z3204,(R (R Z6338 u13 13) u77 77),Z3204,Z3204⟩⟩,⟨⟨(R Z774 u77 77),Z4270,Z7255,(R Z774 u77 77)⟩,⟨Z1759,Z4994,Z1759,Z1759⟩,⟨(R u48 Z2405 48),(R Z5687 u107 107),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,Z6589,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z159,Z3715,(R Z6805 u82 82),Z159⟩,⟨Z1191,Z4534,(R (R (R Z7406 u13 13) u77 77) u82 82),Z1191⟩,⟨Z1968,Z5147,Z1968,Z1968⟩,⟨(R Z2783 u117 117),Z5871,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z340,Z3986,(R Z6985 u89 89),Z340⟩,⟨(R Z1409 u89 89),Z4706,(R Z7499 u82 82),(R Z1409 u89 89)⟩,⟨(R Z2135 u107 107),Z5308,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3052,(R Z6211 u116 116),Z3052,Z3052⟩⟩,⟨⟨(R (R Z563 u67 67) u107 107),Z4146,Z7179,(R (R Z563 u67 67) u107 107)⟩,⟨(R u96 Z1602 96),Z4906,(R Z7710 u89 89),(R u96 Z1602 96)⟩,⟨(R u112 Z2286 112),Z5489,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3255 119),(R Z6370 u82 82),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z941,Z4310,(R Z7282 u116 116),Z941⟩,⟨Z1818,Z5019,Z1818,Z1818⟩,⟨(R u48 Z2460 48),(R Z5719 u107 107),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3509,Z6636,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3764,(R Z6842 u116 116),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1229 96),Z4572,(R (R (R Z7436 u13 13) u77 77) u89 89),(R u96 Z1229 96)⟩,⟨Z2007,Z5186,Z2007,Z2007⟩,⟨(R Z2864 u55 55),Z5998,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z377,(R Z4028 u107 107),(R Z7025 u116 116),Z377⟩,⟨(R u96 Z1445 96),Z4742,(R Z7531 u82 82),(R u96 Z1445 96)⟩,⟨Z2167,Z5363,Z2167,Z2167⟩,⟨Z3109,Z6265,Z3109,Z3109⟩⟩,⟨⟨Z606,Z4184,(R (R Z7201 u13 13) u77 77),Z606⟩,⟨(R u32 Z1642 32),Z4928,Z7739,(R u32 Z1642 32)⟩,⟨Z2338,Z5540,Z2338,Z2338⟩,⟨Z3323,Z6441,Z3323,Z3323⟩⟩,⟨⟨Z1002,(R Z4348 u107 107),(R (R Z7306 u13 13) u77 77),Z1002⟩,⟨Z1851,(R Z5042 u107 107),Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z5748,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3561,(R Z6717 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z270,Z3859,(R Z6911 u116 116),Z270⟩,⟨(R u26 Z1315 26),Z4610,(R (R Z7454 u13 13) u77 77),(R u26 Z1315 26)⟩,⟨(R u48 Z2032 48),Z5220,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u26 Z2962 26),Z6061,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4064,(R (R Z7074 u13 13) u77 77),(R u65 Z441 65)⟩,⟨Z1519,Z4770,(R Z7580 u89 89),Z1519⟩,⟨Z2186,Z5402,Z2186,Z2186⟩,⟨(R Z3157 u117 117),(R (R Z6312 u13 13) u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z720 u77 77),Z4222,Z7225,(R Z720 u77 77)⟩,⟨(R u96 Z1658 96),Z4957,Z7794,(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z5658,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,Z6543,Z3384,Z3384⟩⟩,⟨⟨(R u21 Z1045 21),(R Z4398 u107 107),(R (R Z7347 u89 89) u116 116),(R u21 Z1045 21)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5068,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2574 u82 82) u116 116),Z5797,(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3635,Z6761,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37189 ok37189)
