import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s9895 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 3440913) (lf 141841429446666) (lf 141841429446666)) (node (lf 1368207) (lf 9371765736944066543656) (lf 1368207) (lf 1368207)) (node (lf 1679437) (lf 9372081032898448162936) (lf 1679437) (lf 1679437)) (lf 16577781927)) (node (node (lf 44531361882121) (lf 3244363) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 9150539922645040398388) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 141300398063636) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 972878685320454294) (lf 3285391) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105529) (lf 1080983764853276730) (lf 2105529) (lf 2105529)) (node (lf 8120901719) (lf 1157532867514368038) (lf 8120901719) (lf 8120901719)) (lf 9298276040563618382004)) (node (node (lf 1319071) (lf 1144046255204073539) (lf 1319071) (lf 1319071)) (node (lf 15436726472) (lf 9372026966613175435342) (lf 15436726472) (lf 15436726472)) (node (lf 2105567) (lf 1157560358258262098) (lf 2105567) (lf 2105567)) (lf 139654890217714))) (node (node (node (lf 40133852274697) (lf 3408159) (lf 40133852274697) (lf 40133852274697)) (node (lf 1491124) (lf 1116985074618155048) (lf 1491124) (lf 1491124)) (node (lf 1695823) (lf 1157540562082611208) (lf 1695823) (lf 1695823)) (lf 66528037642281)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 9371846809433940754486) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400518164) (lf 141303619682324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16846348531)) (node (node (lf 14631026844) (lf 3211639) (lf 14631026844) (lf 14631026844)) (node (lf 614467) (lf 1135043453861691450) (lf 614467) (lf 614467)) (node (lf 14564384969) (lf 1157540566109143108) (lf 14564384969) (lf 14564384969)) (lf 9372063017957968363734)) (node (node (lf 319523) (lf 9372026932528314974224) (lf 319523) (lf 319523)) (node (lf 12101532535098593320968) (lf 9372026969911710318676) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 194620672196642) (lf 1157560360539963508) (lf 194620672196642) (lf 194620672196642)) (lf 2105473))) (node (node (node (lf 5033271307) (lf 3326247) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 9298140890235679752232) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 10804822028) (lf 7583965257) (lf 7583965257)) (lf 9150666052579048063176)) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 9372080996614564446262) (lf 4228309023) (lf 4228309023)) (node (lf 1098999269854716114) (lf 141300398063652) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2007157)) (node (node (lf 10478164998020239958036) (lf 3473785) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1459208065542299714) (lf 9298239987019668127816) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9224371956933029675210) (lf 1157562556342026308) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 113643749955257345633878072)) (node (node (lf 12282306727) (lf 9372026936926361485336) (lf 12282306727) (lf 12282306727)) (node (lf 8560262142083443753096) (lf 9372026971011221946454) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16242229476) (lf 2105585))) (node (node (node (lf 113810124972175) (lf 3293509) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282290327) (lf 9298275998224501112872) (lf 12282290327) (lf 12282290327)) (node (lf 1522263958689046594) (lf 141302814277644) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 1876173)) (node (node (lf 13745439023113) (lf 3342691) (lf 13745439023113) (lf 13745439023113)) (node (lf 466993) (lf 1135017065582231610) (lf 466993) (lf 466993)) (node (lf 65427317907479) (lf 141303619682340) (lf 65427317907479) (lf 65427317907479)) (lf 68727329169461)) (node (node (lf 10671546511) (lf 3416479) (lf 10671546511) (lf 10671546511)) (node (lf 13758963909) (lf 9371900864724097204300) (lf 13758963909) (lf 13758963909)) (node (lf 14967070879) (lf 1157560357721391178) (lf 14967070879) (lf 14967070879)) (lf 68727732002875)) (node (node (lf 57727112241189) (lf 9371756724247253647390) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 9372063002007264231514) (lf 120410416455883) (lf 120410416455883)) (lf 1876165) (lf 3350935)))) (node (node (node (node (lf 1613961) (lf 3408153) (lf 1613961) (lf 1613961)) (node (lf 12752044174) (lf 900812289283145768) (lf 12752044174) (lf 12752044174)) (node (lf 42336231399437) (lf 141296371073032) (lf 42336231399437) (lf 42336231399437)) (lf 1892519)) (node (node (lf 82209907429036952849072136) (lf 3162451) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 9372026952319524274228) (lf 8120639541) (lf 8120639541)) (node (lf 64327135158341) (lf 141300800765972) (lf 64327135158341) (lf 64327135158341)) (lf 16846332147)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105505) (lf 1117012562409111610) (lf 2105505) (lf 2105505)) (node (lf 8120901717) (lf 1157552658723962918) (lf 8120901717) (lf 8120901717)) (lf 9298276040562678857908)) (node (node (lf 1319069) (lf 1144050653250650179) (lf 1319069) (lf 1319069)) (node (lf 15436792008) (lf 8855419056655101018196) (lf 15436792008) (lf 15436792008)) (node (lf 2105565) (lf 1157562557281550418) (lf 2105565) (lf 2105565)) (lf 139654890217690))) (node (node (node (lf 11342651529) (lf 3178789) (lf 11342651529) (lf 11342651529)) (node (lf 16241836212) (lf 1134999473396072488) (lf 16241836212) (lf 16241836212)) (node (lf 13893197967) (lf 1157559253780561928) (lf 13893197967) (lf 13893197967)) (lf 62129453998121)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 9371900852629469298742) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 141304022384660) (lf 134704470319301) (lf 134704470319301)) (lf 2023667)) (node (node (lf 1786012) (lf 3252619) (lf 1786012) (lf 1786012)) (node (lf 680003) (lf 1144050653250650170) (lf 680003) (lf 680003)) (node (lf 1794139) (lf 1157552660737228868) (lf 1794139) (lf 1794139)) (lf 9372063017957968363702)) (node (node (lf 160531382312994) (lf 9372062961325334003728) (lf 160531382312994) (lf 160531382312994)) (node (lf 99135754527527676485861384) (lf 9298276022413756923988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 1157562559563251828) (lf 1892581) (lf 1892581)) (lf 2105599))) (node (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987297813) (lf 9371927866530652176424) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 17247272972) (lf 5436416017) (lf 5436416017)) (lf 1007723)) (node (node (lf 30238650343447) (lf 3228003) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564855) (lf 981894675969933370) (lf 1564855) (lf 1564855)) (node (lf 1098999269854716100) (lf 141300800765988) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 68727597867093)) (node (node (lf 14765260957) (lf 3187075) (lf 14765260957) (lf 14765260957)) (node (lf 1459212463588810818) (lf 9372026963314640552008) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 8389369885) (lf 1157540566511796298) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 127005875314855) (lf 9371765730346996776988) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 9298239996915272777818) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1908965) (lf 3187075))) (node (node (node (lf 13892837519) (lf 3342661) (lf 13892837519) (lf 13892837519)) (node (lf 16577388711) (lf 9372062974519473537064) (lf 16577388711) (lf 16577388711)) (node (lf 1522266157712302146) (lf 141303619682316) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 138554573095116)) (node (node (lf 84628054252200188107210772) (lf 3211625) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 1144024264971190330) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577650899) (lf 141303753916452) (lf 16577650899) (lf 16577650899)) (lf 134706483601589)) (node (node (lf 8191210140627843072142) (lf 1144026463994478627) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14295834821) (lf 9372026965513663807564) (lf 14295834821) (lf 14295834821)) (node (lf 778329) (lf 1157562556744679498) (lf 778329) (lf 778329)) (lf 68727731871803)) (node (node (lf 127555698237606) (lf 9371900839435329765406) (lf 127555698237606) (lf 127555698237606)) (node (lf 13826097355) (lf 9298276037806919712880) (lf 13826097355) (lf 13826097355)) (lf 16443547845) (lf 3416479)))) (node (node (node (node (lf 1122313) (lf 3391773) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 981877083783774248) (lf 3288670225) (lf 3288670225)) (node (lf 13758980293) (lf 141296371138568) (lf 13758980293) (lf 13758980293)) (lf 1908841)) (node (node (lf 114359947894926) (lf 3277139) (lf 114359947894926) (lf 114359947894926)) (node (lf 8120639529) (lf 9372062981116543303732) (lf 8120639529) (lf 8120639529)) (node (lf 46734814781461) (lf 141301337702420) (lf 46734814781461) (lf 46734814781461)) (lf 16443662547)) (node (node (lf 972878685320454280) (lf 3408241) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 140750240546976) (lf 1117024657037197370) (lf 140750240546976) (lf 140750240546976)) (node (lf 8120901705) (lf 1157562554328760358) (lf 8120901705) (lf 8120901705)) (lf 2023543)) (node (node (lf 1319065) (lf 9371657637358869921808) (lf 1319065) (lf 1319065)) (node (lf 15436792014) (lf 9150566961834990714964) (lf 15436792014) (lf 15436792014)) (node (lf 2105561) (lf 1157559260223012968) (lf 2105561) (lf 2105561)) (lf 14020102025498824769596))) (node (node (node (lf 13490135177) (lf 3309861) (lf 13490135177) (lf 13490135177)) (node (lf 1982644) (lf 1144006672785031208) (lf 1982644) (lf 1982644)) (node (lf 999913480378728590) (lf 17247141900) (lf 999913480378728590) (lf 999913480378728590)) (lf 66527500509225)) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107765) (lf 9372026953419035902006) (lf 8389107765) (lf 8389107765)) (node (lf 9003002018649834406084) (lf 141298384551972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056435)) (node (node (lf 1786014) (lf 3408249) (lf 1786014) (lf 1786014)) (node (lf 1613893) (lf 9298140907827865796680) (lf 1613893) (lf 1613893)) (node (lf 67626072694859) (lf 1157559257807093828) (lf 67626072694859) (lf 67626072694859)) (lf 66528440393833)) (node (node (lf 160532187619362) (lf 9372080975723843518480) (lf 160532187619362) (lf 160532187619362)) (node (lf 15638012101) (lf 9372062998708729348180) (lf 15638012101) (lf 15638012101)) (node (lf 1990885) (lf 1157562559697469558) (lf 1990885) (lf 1990885)) (lf 2105597))) (node (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 16376070325) (lf 9298239969427482083368) (lf 16376070325) (lf 16376070325)) (node (lf 1728595) (lf 141298384551948) (lf 1728595) (lf 1728595)) (lf 876619)) (node (node (lf 118208171548823) (lf 3260771) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564831) (lf 1080973869248479290) (lf 1564831) (lf 1564831)) (node (lf 1761367) (lf 141301337702436) (lf 1761367) (lf 1761367)) (lf 68727597867061)) (node (node (lf 10551816850933027094542) (lf 3219847) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1459212463857246274) (lf 9298276015816687157320) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 14832853149) (lf 1157552661139882058) (lf 14832853149) (lf 14832853149)) (lf 69827377979483)) (node (node (lf 126456052383911) (lf 9372026939125384740892) (lf 126456052383911) (lf 126456052383911)) (node (lf 99740291233316286277107722) (lf 9372026973210245202010) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 15638241477) (lf 3227907))) (node (node (node (lf 26939175854093) (lf 3424585) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651826838) (lf 9372080988917983051816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133605361377491) (lf 141303753916428) (lf 133605361377491) (lf 133605361377491)) (lf 201219084468302)) (node (node (lf 84628054252200188107210760) (lf 3211631) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564857) (lf 1117009263874179130) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 137449758998564) (lf 14430134423) (lf 14430134423)) (lf 9298276040563618513108)) (node (node (lf 270365) (lf 1144026463994478659) (lf 270365) (lf 270365)) (node (lf 14295867589) (lf 9372062994310682837068) (lf 14295867589) (lf 14295867589)) (node (lf 106390194915959185433296928) (lf 1157552661676752978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 69827243630651)) (node (node (lf 127555698237576) (lf 9372026940224896368670) (lf 127555698237576) (lf 127555698237576)) (node (lf 14631403723) (lf 9372063014101892137072) (lf 14631403723) (lf 14631403723)) (lf 1908967) (lf 3449251)))) (node (node (node (node (lf 22541666230281) (lf 3440925) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 1080956277062320168) (lf 7583703057) (lf 7583703057)) (node (lf 990906280989769924) (lf 1157532865501102088) (lf 990906280989769924) (lf 990906280989769924)) (lf 66528037642313)) (node (node (lf 114359947894920) (lf 3293523) (lf 114359947894920) (lf 114359947894920)) (node (lf 8120639513) (lf 9372080995515052818484) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 141302814277652) (lf 64327135043605) (lf 64327135043605)) (lf 2007283)) (node (node (lf 1294492) (lf 3441009) (lf 1294492) (lf 1294492)) (node (lf 565315) (lf 1135039055815114810) (lf 565315) (lf 565315)) (node (lf 8120901657) (lf 1157536168062566468) (lf 8120901657) (lf 8120901657)) (lf 1684415537923154006)) (node (node (lf 303139) (lf 9371756716550672252944) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 9298239993616737894484) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 1157562558757945448) (lf 2105553) (lf 2105553)) (lf 8523833463))) (node (node (node (lf 110512261243017) (lf 3326245) (lf 110512261243017) (lf 110512261243017)) (node (lf 1982646) (lf 9371846801737359360040) (lf 1982646) (lf 1982646)) (node (lf 5436465225) (lf 141297310679052) (lf 5436465225) (lf 5436465225)) (lf 1621361843598065704)) (node (node (lf 46732801187861) (lf 3162467) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 9372062982216054931510) (lf 8389107741) (lf 8389107741)) (node (lf 990910679573217476) (lf 107762944606244) (lf 990910679573217476) (lf 990910679573217476)) (lf 1990867)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 11953868503918762827842) (lf 9371927884122838220872) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14698569931) (lf 1157560357318737988) (lf 14698569931) (lf 14698569931)) (lf 113643749955258445950812216)) (node (node (lf 161630893957154) (lf 9371765728147973521432) (lf 161630893957154) (lf 161630893957154)) (node (lf 13490495625) (lf 9372081013107238862932) (lf 13490495625) (lf 13490495625)) (lf 1990887) (lf 2105593))) (node (node (node (lf 10671497359) (lf 3260741) (lf 10671497359) (lf 10671497359)) (node (lf 12416639143) (lf 9372026945722454507560) (lf 12416639143) (lf 12416639143)) (node (lf 12470404365078758056002) (lf 141301337702412) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 8255266891)) (node (node (lf 118209782161559) (lf 3309923) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 1117002666804314170) (lf 516145) (lf 516145)) (node (lf 65426781003799) (lf 141302814277668) (lf 65426781003799) (lf 65426781003799)) (lf 66528305913909)) (node (node (lf 86441664369572614550765582) (lf 3391869) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111747322053) (lf 9372062992111659581512) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1157559258209747018) (lf 14832804045) (lf 14832804045)) (lf 69827377979451)) (node (node (lf 1384489) (lf 9372080982320913285148) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 9298276025712291807322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007269) (lf 3252619))) (node (node (node (lf 26939175854089) (lf 3457353) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 9371864822732938641460) (lf 3825655833) (lf 3825655833)) (node (lf 133055269994707) (lf 141304022384652) (lf 133055269994707) (lf 133055269994707)) (lf 13577380161131920359472)) (node (node (lf 84628054252200188107194376) (lf 3244399) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105535) (lf 1135023662652096570) (lf 2105535) (lf 2105535)) (node (lf 9076798002144061571222) (lf 141304022384676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298276040563618513076)) (node (node (lf 270361) (lf 1144030862041055267) (lf 270361) (lf 270361)) (node (lf 14430101705) (lf 9372081008709192351820) (lf 14430101705) (lf 14430101705)) (node (lf 1827037) (lf 1157559258746617938) (lf 1827037) (lf 1827037)) (lf 69827243499579)) (node (node (lf 1564839) (lf 9372062969021915398174) (lf 1564839) (lf 1564839)) (node (lf 14631420107) (lf 9372081028500401651824) (lf 14631420107) (lf 14631420107)) (lf 2023655) (lf 3482023)))))
set_option maxRecDepth 524288 in
private def p9895 : Prog := (q (q (ReplayFast.packedGroup 6 0x2fc06080070062019413880a7028e059c061802704d207b417f80af02a601740f48165036600ac006805103f6081c101824d03fa00fc0e882290012061409482d3019a03c2005c12103d607c405f80c1000e00c4032827102ce030c013826900320bd40a78261003a0b4c00483030612004c08d805f0446002c0f98307042a035200ec16502c6036c09740198296013c0254015800e00c4056400f808209c2005c1f103d6000c06c80dd05a60ba4005800e800f07b40f581f105fe02bc0a981ef05fa07a4060800703f6095c04f81e500320a8a007c1eb03e2059c061802704d205940608045060a0024138400d83d607c412b81ed05fe02bc0a981ef05fa07a40d981e4801707c40f5816501860304015804504e1001e0f581f100ba07bc17e81670186080c126800f0546002c1388147014e00f4002802704d2001c14b81e90182025403e81b1030a0742005c1650186030402081eb03de07c417e800d014a002c14b400d83d607c400782a3002a0bc40f581f103d209340f782fd0282059406180c1008a003404a81b103a1002e06180c102ca002c022401583d607c410981ed05fe02bc02e81ef05fa07a401a803704fa02e405080b1017607ac0f8820900ba059c0b280c30182011400e8269004a005402a401d83e207ac042800b052d003e1098209040607b40f581f105fe02bc02e81ef05fa07a40b380c3014600a4138803b02b605040a282f105a602b401a803704fa02e405880bb00ae00540128269003e07c40f58165018202dc042801d052e015c007827d006a010a00fc1eb03e207bc17e803b028a0b4c0a082f102b6080c01482710146084c10481ed05fe02bc02e81e9061e00d401b827d017202c405d8057010a007c14b800f060500ee0f581ef03e20bf405181ed05fe06d40f4824d03a2080c014827102ca030c0608045001b0034005808a8053028c02e8147005200ea04dc1ef03d6060404d81ab0395043e0f781ed025606940de40eb861600e419440e982ea0642056c0c301820594020409f836a02b2045c1f103d6022c0c3809e811707c40f5808b05a5033e12a8248813f063414b408b83120a3a043c1a702e101ae117816880bf00cc035809103da07c40f5825b04ba07bc16e82df05b605940b1805f03660b64189816b02da05cc0bc812d010e07340c3813b069e033c19d4087866e0df41a5405f83e207ac12d825d03de0b7402f82da80d707b40f881eb04b609740f782dd05be0b6c14f8033036a017e19c831302e605e41b2834d030e0624068822b00d500ce0f881ed02ee066a016c20504b2080a00cc1b10129005e00b8019005a06ec047402d83de07b40bb81a7037d008e0e1816d038100660f781ed034e05dc0de4017806202e4019801902c2030c05f8017005a008c02d402d83d6030413d802d012a09e2011c0c1012a02e401880330032005c01181ef03d6017c176802d0549017e07381e9030e017c098819f048e07f410e80e880bf07c40f7836502e606440b7808a804707c40f580c105d200b4100401983e207ac0b080c3017e0444089810f04fa09a4170801900b5005e0b281630266027c0f881eb02ce058406180bf0046005c02d827d010e0094132401782ca058c09981f103d6059c061801704fa021c1328003004d005e0b28163026603340f881ef03d6017c075821f03fe094412282fd010e005c135424583e207ac0f480c103a204c415e8201812a0a8a098c1ed03d6021c09881b5002e09b2098c1eb0182005c04a8266804703340b080c3017e04c4011805a826307c40f781eb03d209f413f818701d6067c10e824f048d008e06681e900be03ac10e81fd048e067c011405f83e207ac06081850262061c0c6805f052d04c60c281f103de07ac06082fd03160a6c02fc00300f9008e00a805f03e207ac1008023002e09a205cc1eb03de0abc0f682b102ca058c1bc80b902f205cc0bb8365036604cc15540b983d607bc15781f103da05940b1819b067a02e40a1814505560aa406b812e815b02b40f240b9867a07ac0b180c3026209cc1bc81eb03de0abc0f882ad03da0ac40f48165018603040a980af03ca0dfc12b80b9014a029c0fd828104de0914022819f001e0444154413183d607bc15781ed056205940b181b1036604c21bfc0af02a607440f2824d04b2095a1bec37d01a9033e067837d8436083c036433d867a0694047422b841a0866115821886f706bc0b8437986f20cf2092c12506510de60f581f1055a07bc1578189050206140bb81a7018205c40c1807a86ef03441bac169042a094e129822e867b030404a808884e7014c139432f812601b2189c1f103da066a0abc0d702ae041a188c331065e0312144c31306220312143c33d067e0312032c06500860594062404380ca010a141c1ab02e108c61188168842307c40f782890506061c14341f983f20842110c24b044104c609882aa835b07b40f581ad057f05b40f0420f83f2083a0d6c2bf035a05c2082c17902090afe0f681eb02de0782082c1f103da0412120c3730445089e1158226844b090411242bd83e207bc0f681eb05fa06d417f4105820a066a11ac1ef03da0af40da82be83ef08d40b441f584a6082a000c0f5044207dc0fa800086e7094c10a413b83de07ac09d81c886e303240b4436f846605a208bc0cb022d01c6060807100f5) (ReplayFast.packedGroup 6 0x7ac017834f039a079c16b402f832e00c40f781ed03d600bc01bc1cd05aa0b5c0eb82b6805f032419d806700e6086404e81030639003e007817903a6000c015816302c205c40178151023a038a018c00300620d5c06481970672019c1b7806b04420dcc00780ad069a05e418981010116004418d400f804e07b40f5800e806305dc0e98003005607b40f5816302c205c40d28151005e009c007402f83da07ac15982cf03ae0b32007c2bb03aa0ae2001c105000600bc1a480cb035a0d440c9800f0662019c016820f00ca0c82017c105000606b41a88193001e0cc4033802b03de07ac00c834f03ce06bc0688173069607341318231005e033c01880a3038d000e007802b018e012400180e101ca03ec07f80e7026a04040a5809d042e086411280c3066a019c03981ad00a1000e0b1810502ca003c0d88049025a00f40b980bf0212042c0418199014a03f40a5809b018e00ac0f781eb006e013c04f833506ba0d8405781cd008a000c0dc82ec809f090c02a403780560144091809f041a090c0538065009e08d401b832a80ab01cc03380a680a3064c1b14049807a05b4007810500a2042c0158161017e0154071813d00b6058c0a78015009101560d880df00a9029e19d8031067d01560b281630266047a01ec163020a059400781b100aa04b40f881ed033604040158171007a029c04e80a101ce048c070836301f20022053c0a7001e07b40f8819b020201540b1810502ca06c4096802b02e200f410d820f00ca06b419540a7801e07b40f8819b020201540b1810502ca06c4096802b02e200f406080bf066a0a1c0918009014203e410b80e5044a029a01ec0c703d6074c0c981ab007a0cd419d812303ce028412f8374807b031c0f781ed03d6019c039806b043207d4050804f024606dc0dc80af0601003e08280cd001e0d34069833900ce064c08480c7005607dc1b78225007a00c41b4801906be035407380e3026a02c403740d5820a0334007834d018e0ce40c9806700e60864056c0ad0139034e066800f032604141a680c7005603ec08080e101ce0ce40338376819b003c06640d1805605c2066c1ad06d502960f881ed03d60afc0cd409f844e086409180c3014a027a061c123022d02ee064806a8173030405f831106660cb4144819500d200440818024816f06540c9835a816302c4092835e8163048c0938324815f0d840f38362815b07c40f681010182066c0b68052814f04d403740a581ce04d407140258126088401240a3826a0424072400d83460032005c02b0015028606380d4813f031c069409d818e0342049c0c901e5022e06480f4810f032407b408584aa08ea039c23702d101be065811880db01a4037406580ce0cba02dc06100b5017e06080528063064c018405d82e6064202bc18b0421005e0f681eb002d0156015837a80a70254046404580ce0112028c14f01fd013e033806c8057060c015404580da010e0b48253041500ae0bf80bf0056020a020c1ef03d6001417c8189052500fe0f881ed000a0bcc0eb82c0807b092c11f403b806a07c40f7802903ae0844162818d056900a60f881ef03da00a201ac1ef03d60014045803503160b5a01cc059009900de0ec81dd000500d60f781eb01160a6a018c1e7033900be12a823c805705bc0618163018202fc047809d00b200aa016c23902d100ae029804680530bec14a818d05a1009e0ef81db0005009611983708043058c0b28133018202540f7832306aa0d641a3833306ae024c09381cd054100560318052800703040b18165018607ac0f6800f000604cc00a82ef00a609dc0178095054d0056001800f002a0ca200bc1a903c1000e00e800303da07ac0f78301000a030403e829d0312005a00fc0ef00f900760f881ef02fa03b40744017801e0d9419b81ed03d6030400b4019835e05fc09d4017864e025404982a6802b003c0f681eb03de0c040b281630182025409982a7036e0bba009c17b021d003e0b180c300a605dc0078183010d003e06080bf034e05c4023808f02fe027402c8082801b05ec0b8400b82ee05c2004c1ed03d6078a003c00503de07ac1658189051900160f881eb02c6030c002805304e900160f581f102ce030c06080bf000e00c4002802700ca09a4138800900be004c1818039061900260f581ef03e20bf406081ed05fe002400581b50401002e00481eb03e202fc06080070062001403280eb04e100260b3800902c6041c0bc81eb03de07c417e80bf0182001c018800500ca09c405381470186009c13481ed05fe02bc0a9805d03d205940b081b1021e079412b81fb045a09340e781c5027e0bc409b8139062e0c24010815c800b0024003803103da07ac0f882ff015e054c0f782fd03d2059c0b2816302c2030405f800500160ba400a8271028e029c006800f0362006402f8157020e0b4c095801703ca0dfc12b808b03f609340e781c5027e027403980e280330404019800f83d607c4002800b05d205940b180030265003602e800c801707ac0f781f105fa07b417f8007006202bc0a98165018603040074009800e00c40f681eb03e20bfc057815303de0bf40b280c301820024002800b05d2003e007814300ba029c015800d807e00b4028400b801207c40f5801905ea053c0b28163000604ba004c1f103d6002400582e8801307ac0f781f105fa)) (q (ReplayFast.packedGroup 5 0xd540d6835b000a066c083801f006a003c01d81d700ad00160048003035a0d6c0038355000207bc0f681eb02ca058c0bc8177068e0d5c0058353025a048c0068005030e0bac0ea82ec800b07c40f6800503aa0b9a006c009000605e41a3817706ae002c1a9812302c6059409681ad02c205440038355000207c40f782e5030e0b8a005c0030012001c0bc817700320082004c00902ce0034001816100460432004c19502ce00340018161021a02040098167001a000c0b0810d010200240648067002200b41a081f90015004e0068003021202e2008c167001a000c0b0810d0102001c0048001018201ec00780e7006a0424064806706de00b411081f90022024c043810102060754052831e8023059c006800302c20434040800900220c54005c07900d9002601280c9000e0d0c1a5800906ca01a40058073043202840938326801f039c0f781ed0052062c0c38298801b0004073802b01c1001e00080e7005607c40f7805c8003003c00e8007001e005c009835d00060d54064817900560c4c006833702020d9c0338319032e05340088000802f001c1b28003000e0d54064833700ce06540218065064d003e00181f103da059c0b1800f02e6005a012c00303e207b40b3816302ee005e083819a801f001c19b834b001602741b9800900ce000c05d83548017000c1aa810306310026001819506a9001e001802b03e207bc0f681eb02ce058c0c2800b0032005c004800f004a041c0cd816d0392072c09a8071000e0d6c1b18351063e048c081809d048201ba012c00b005605e4141401f800600ac0b38161018201ec03e808101de0092007c0030016005c00481850056059c0b180c1004e041c0bc817103420dac007801f000d009e0c2802b03e207bc0f681eb033600cc0b6836b039601c400340178032058c0b0801702a1002e0d6800a804b043407040238056058c01380e1002a006c023400b805e0db4011836b039a000c05b800b022a00c4064802b02ce05940b0833f00ce08c4042818f00ee01e41a2808100ea043404c813f01c9008e001802f016e00c4064802b02ce058c0bb8313067e0404033831f020e004401280450212024401180e0801700bc0d68363006e0dac0d2800a806f00bc0d681b106c606bc02f4031805e000c0d6835a804707bc0f6803301ae008a003c031000d00be017800303e207b40b381630182009c083819b02da00cc029402782f203641894007800e009c020403183e207bc0f68031004e075416382c903120a2a018c1ed007e00c40c4829103ae0a12018c1ef03da0bdc0eb82c2805f00c400181ef03da07ac017803706b100be007803103de) (ReplayFast.packedGroup 3 0x2000c00c8007001a001400480110036003a000c001001500260af81590029000e0b780088003060c03f800300020222002c0050099000604b8000801f005c072400d801e004c0064019835600260468013011d000e00180088027000c05480128017020c05e80b3011e002c0444017827e052407040018006000200ac015009500260048000802702cc0004011816a016a007c1af011d00360d7808c8017069c04a4009815602a403a400780b200e4002c04702aa0052001c06100c6011a000c0c503e207b40b381630006000407380070012)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9895 : (runProg 5 (evenMask 217) (s9895,get4 s9895 0) p9895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h67 h69 h74 h77 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u118 (R u86 (R u85 Z1125 85) 86) 118)
  have u82 := (R u118 (R u86 (R u85 Z1128 85) 86) 118)
  have u94 := (R u118 (R u86 (R u85 Z1130 85) 86) 118)
  have u70 := (R u118 (R u86 (R u85 Z1131 85) 86) 118)
  have u23 := (R u87 Z1148 87)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s9895 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3394,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u87 (R u85 Z1186 85) 87),Z5362,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨Z1924,Z5872,Z1924,Z1924⟩,(R u113 Z2616 113)⟩,⟨⟨Z366,Z3665,Z366,Z366⟩,⟨(R u32 Z1420 32),Z5635,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,(R Z6196 u74 74),Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z614 u74 74),Z3823,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1654 96),(R Z5743 u93 93),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2248 48),Z6412,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z2995⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4719,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5834,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨(R u112 Z2475 112),Z6648,(R u112 Z2475 112),(R u112 Z2475 112)⟩,(R (R Z3153 u93 93) u117 117)⟩⟩,⟨⟨⟨Z159,Z3462,Z159,Z159⟩,⟨(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),(R Z5370 u93 93),(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93)⟩,⟨Z1977,Z6004,Z1977,Z1977⟩,Z2646⟩,⟨⟨Z471,Z3710,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5671,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2162,(R Z6224 u74 74),Z2162,Z2162⟩,(R u113 Z2930 113)⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z3852,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5750 u93 93),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2273 112),Z6544,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3046⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4900,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1843 u35 35),Z5849,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6704,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R (R Z6046 u70 70) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2675⟩,⟨⟨Z512,Z3767,Z512,Z512⟩,⟨(R u32 Z1578 32),Z5707,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2185 u74 74),(R Z6364 u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z2946⟩,⟨⟨(R Z694 u13 13),Z3862,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5784,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,Z3078⟩,⟨⟨(R u87 Z967 87),Z5053,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1870,Z5859,Z1870,Z1870⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z335,Z3639,Z335,Z335⟩,⟨(R u89 Z1400 89),Z5415,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6080 u70 70),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R u118 (R u86 Z2779 86) 118)⟩,⟨⟨Z567,Z3774,Z567,Z567⟩,⟨(R u32 Z1636 32),(R Z5715 u93 93),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2208,(R Z6392 u82 82),Z2208,Z2208⟩,Z2965⟩,⟨⟨(R u77 Z761 77),Z3875,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u66 Z1751 66),Z5801,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2431 112),Z6624,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3114⟩,⟨⟨Z993,Z5246,Z993,Z993⟩,⟨Z1899,Z5867,Z1899,Z1899⟩,(R u118 (R u113 Z2554 113) 118),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3433,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u119 119),(R Z5363 u93 93),(R (R (R u87 Z1199 87) u88 88) u119 119),(R (R (R u87 Z1199 87) u88 88) u119 119)⟩,⟨Z1931,(R Z5956 u70 70),Z1931,Z1931⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z378,Z3697,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5649,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2144,(R Z6204 u74 74),Z2144,Z2144⟩,(R u113 Z2924 113)⟩,⟨⟨Z616,Z3824,Z616,Z616⟩,⟨(R u96 Z1657 96),(R Z5744 u93 93),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2254 48),Z6428,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z2998⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4727,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5843,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨(R u112 Z2479 112),Z6652,(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R (R Z3155 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3488,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z5371 u93 93),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u99 Z2016 99),Z6020,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2647⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,⟨(R u96 Z1450 96),Z5692,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,(R Z6232 u74 74),Z2170,Z2170⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),Z3854,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5751 u93 93),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2295,Z6548,Z2295,Z2295⟩,Z3047⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u50 50),Z4902,(R (R (R Z906 u2 2) u22 22) u50 50),(R (R (R Z906 u2 2) u22 22) u50 50)⟩,⟨Z1844,Z5850,Z1844,Z1844⟩,⟨(R u113 Z2506 113),Z6708,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z262,Z3615,Z262,Z262⟩,⟨Z1327,Z5411,Z1327,Z1327⟩,⟨(R u48 Z2048 48),(R (R Z6048 u70 70) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u55 (R u49 Z2692 49) 55)⟩,⟨⟨Z518,Z3769,Z518,Z518⟩,⟨(R u96 (R u87 Z1603 87) 96),(R Z5712 u93 93),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨(R Z2188 u74 74),(R Z6372 u82 82),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z2958⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z3866,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5785,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2364 48),Z6604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3105⟩,⟨⟨Z971,Z5137,Z971,Z971⟩,⟨Z1894,Z5864,Z1894,Z1894⟩,(R u118 (R u113 Z2549 113) 118),Z3318⟩⟩,⟨⟨⟨(R u87 Z346 87),Z3641,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u89 Z1401 89),Z5416,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6092 u70 70),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R u118 (R Z2781 u117 117) 118)⟩,⟨⟨Z588,Z3794,Z588,Z588⟩,⟨(R u32 Z1642 32),(R Z5716 u93 93),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u99 Z2229 99),(R Z6396 u82 82),(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2982⟩,⟨⟨Z775,Z4617,Z775,Z775⟩,⟨(R u66 Z1753 66),Z5813,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u48 Z2457 48),Z6628,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3115⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z5297,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5869,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u113 Z2556 113),Z3331⟩⟩⟩,⟨⟨⟨⟨Z141,Z3452,Z141,Z141⟩,⟨(R u32 Z1218 32),(R Z5368 u93 93),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1956 118),(R Z5964 u74 74),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2628⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3703,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u32 Z1431 32),Z5651,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2145,(R Z6208 u74 74),Z2145,Z2145⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z617 u74 74),Z3827,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5747 u93 93),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u48 Z2259 48),Z6448,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z2999⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4783,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5844,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨(R u112 Z2482 112),Z6664,(R u112 Z2482 112),(R u112 Z2482 112)⟩,(R Z3184 u54 54)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3495,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R Z5372 u93 93),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93)⟩,⟨(R Z2027 u119 119),(R (R Z6036 u70 70) u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2648⟩,⟨⟨Z475,Z3759,Z475,Z475⟩,⟨(R u32 Z1532 32),Z5704,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2183,(R Z6352 u82 82),Z2183,Z2183⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),Z3859,(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨Z2312,Z6560,Z2312,Z2312⟩,Z3054⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u50 50),Z4903,(R (R (R Z908 u2 2) u22 22) u50 50),(R (R (R Z908 u2 2) u22 22) u50 50)⟩,⟨(R u99 Z1847 99),Z5851,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2508 113),Z6712,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z300,Z3632,Z300,Z300⟩,⟨(R (R (R Z1359 u74 74) u82 82) u94 94),Z5413,(R (R (R Z1359 u74 74) u82 82) u94 94),(R (R (R Z1359 u74 74) u82 82) u94 94)⟩,⟨Z2083,(R Z6052 u70 70),Z2083,Z2083⟩,(R u55 (R u49 Z2693 49) 55)⟩,⟨⟨Z545,Z3771,Z545,Z545⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z5713 u93 93),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨Z2189,(R Z6376 u82 82),Z2189,Z2189⟩,Z2959⟩,⟨⟨(R Z745 u13 13),Z3868,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5786,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2378 112),Z6608,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3108⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5189,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1896,Z5865,Z1896,Z1896⟩,(R u113 Z2551 113),Z3321⟩⟩,⟨⟨⟨Z356,Z3654,Z356,Z356⟩,⟨Z1411,Z5417,Z1411,Z1411⟩,⟨Z2121,(R Z6096 u70 70),Z2121,Z2121⟩,(R u55 (R (R Z2813 u23 23) u51 51) 55)⟩,⟨⟨Z590,Z3820,Z590,Z590⟩,⟨(R u96 Z1644 96),(R Z5735 u93 93),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u99 Z2230 99),(R Z6398 u82 82),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2993⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4619,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u66 Z1756 66),Z5815,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2471 48),Z6632,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3120⟩,⟨⟨(R (R Z1041 u82 82) u88 88),Z5309,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5870,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u113 (R u99 Z2604 99) 113),Z3333⟩⟩⟩,⟨⟨⟨⟨Z158,Z3454,Z158,Z158⟩,⟨(R u32 Z1221 32),(R Z5369 u93 93),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1972 u70 70),Z5992,(R Z1972 u70 70),(R Z1972 u70 70)⟩,Z2645⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3704,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u32 Z1432 32),Z5652,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,(R Z6212 u74 74),Z2156,Z2156⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),Z3828,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5748 u93 93),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2261 48),Z6540,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4837,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z5848,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6672,(R u112 Z2484 112),(R u112 Z2484 112)⟩,(R u55 Z3222 55)⟩⟩,⟨⟨⟨Z187,Z3496,Z187,Z187⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),Z5381,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93)⟩,⟨(R u48 Z2035 48),(R Z6040 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨Z478,Z3765,Z478,Z478⟩,⟨(R u32 Z1535 32),Z5706,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2184 u74 74),(R Z6362 u82 82),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨Z671,Z3861,Z671,Z671⟩,⟨(R Z1733 u50 50),Z5782,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u77 Z2339 77),Z6564,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3075⟩,⟨⟨(R (R (R Z959 u3 3) u23 23) u51 51),Z5001,(R (R (R Z959 u3 3) u23 23) u51 51),(R (R (R Z959 u3 3) u23 23) u51 51)⟩,⟨(R u99 Z1848 99),Z5852,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2512 113),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R u87 Z334 87),Z3637,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u89 Z1388 89),Z5414,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2105 u9 9),(R Z6076 u70 70),(R Z2105 u9 9),(R Z2105 u9 9)⟩,(R u49 Z2698 49)⟩,⟨⟨Z548,Z3773,Z548,Z548⟩,⟨(R u32 Z1629 32),(R Z5714 u93 93),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2205,(R Z6380 u82 82),Z2205,Z2205⟩,Z2962⟩,⟨⟨Z749,Z3874,Z749,Z749⟩,⟨Z1749,Z5787,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6620,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3109⟩,⟨⟨Z989,Z5192,Z989,Z989⟩,⟨Z1897,Z5866,Z1897,Z1897⟩,(R u118 (R u113 Z2553 113) 118),Z3322⟩⟩,⟨⟨⟨Z359,Z3656,Z359,Z359⟩,⟨(R u32 Z1419 32),Z5624,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6100 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z2866 u54 54)⟩,⟨⟨Z591,Z3821,Z591,Z591⟩,⟨(R u96 Z1647 96),(R Z5736 u93 93),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2238,(R Z6400 u82 82),Z2238,Z2238⟩,Z2994⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4669,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1796 99),Z5816,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2472 112),Z6644,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3121⟩,⟨⟨(R u87 (R u85 Z1185 85) 87),Z5311,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5871,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u113 (R u99 Z2615 99) 113),Z3335⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9895 ok9895)
