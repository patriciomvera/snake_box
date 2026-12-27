import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36853 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3506497) (lf 1125991174495322132) (lf 2113542)) (node (lf 270353) (lf 112161125810252) (lf 1062958370959016006) (lf 270353)) (node (lf 178126521466949) (lf 1135002772065714222) (lf 178126521466949) (lf 178126521466949)) (node (lf 1153043564894748832) (lf 1098989370558283850) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 1206988891270283277) (lf 3178869) (lf 909809593067388950) (lf 1206988891270283277)) (node (lf 97318390243469) (lf 6420241635954756255760) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 725156514947497992) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177905) (lf 738665111182671880) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674638256168252850316) (lf 981874339165716504) (lf 9224470999834437779482) (lf 7674638256168252850316)) (node (lf 103366442524836) (lf 7600770212876601507868) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855378520966094717072) (lf 88520216166414) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072701) (lf 9002749775282748817420) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834273307) (lf 954870334929666092) (lf 1098969576328806438) (lf 1270064576834273307)) (node (lf 8389107757) (lf 8043555122140730982430) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195859) (lf 11141128230) (lf 67626341195859) (lf 67626341195859)) (node (lf 3211543) (lf 747675606824828942) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 891820483057057812) (lf 13221798021)) (node (lf 99517413499013) (lf 1117009268907638868) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839052807) (lf 918834387998048310) (lf 5839052807) (lf 5839052807)) (node (lf 16644636840) (lf 639585915219591176) (lf 16644636840) (lf 16644636840))) (node (node (lf 112711552966797) (lf 3309947) (lf 9224281846451064619030) (lf 112711552966797)) (node (lf 11879702695) (lf 7822320286348798918672) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697804) (lf 1157532865501102088) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139104664576181) (lf 129751499767816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47830836387863) (lf 918823944650850332) (lf 134151425392676) (lf 47830836387863)) (node (lf 12282290327) (lf 9297933718055750565916) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726248130400518164) (lf 107762944606228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1720445434923532350) (lf 909804095509250060) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 8043618171440365453450) (lf 918833290969448500) (lf 111063962566726) (lf 8043618171440365453450)) (node (lf 4228309039) (lf 8043618172535514284062) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 13154394180) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 78070828908558) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3293523) (lf 137447141425172) (lf 40133852274697)) (node (lf 100067236438178) (lf 138549404876924) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399367) (lf 1135009369135480890) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441399271468) (lf 9126969352) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 81605370723245044590043142) (lf 734170311808974864) (lf 8707610884998695272474) (lf 81605370723245044590043142)) (node (lf 7583703081) (lf 8043483061248158040088) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 1157509776025010188) (lf 122609439695047) (lf 122609439695047)) (node (lf 16644980918) (lf 8707754990291166740488) (lf 16644980918) (lf 16644980918))) (node (node (lf 118209782161559) (lf 900809546275553310) (lf 9224263839749136498724) (lf 118209782161559)) (node (lf 16711622839) (lf 819740902544556060) (lf 16711622839) (lf 16711622839)) (node (lf 14564384919) (lf 17248206870) (lf 14564384919) (lf 14564384919)) (node (lf 3260675) (lf 693632409685622798) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 954863187500105782) (lf 909834881834975282) (lf 846764701413228684)) (node (lf 1056831) (lf 9298140884738121613342) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 16375881844) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 82468875190292) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900803498022609028) (lf 3473761) (lf 9002749780780306956310) (lf 900803498022609028)) (node (lf 97318121808009) (lf 6862891436130552741904) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019851) (lf 1080980467258097748) (lf 181425459019851) (lf 181425459019851)) (node (lf 16108044494) (lf 8707538817509052563464) (lf 16108044494) (lf 16108044494))) (node (node (lf 9346855575561) (lf 1116982327450206224) (lf 1098962979258777626) (lf 9346855575561)) (node (lf 168228903354419) (lf 7822257240352062128152) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 1098966829160628236) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979451) (lf 639588118403596300) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 900812295390167080) (lf 134151559610406) (lf 84628054252200188107210760)) (node (lf 138001528610971) (lf 918820094346887196) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901657) (lf 1098966830100152346) (lf 8120901657) (lf 8120901657)) (node (lf 3244301) (lf 675618014934253582) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031895) (lf 102265521160250) (lf 1099008059235991602) (lf 105014032031895)) (node (lf 1515697) (lf 7600977387255553949740) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 107762944720964) (lf 761945) (lf 761945)) (node (lf 3326259) (lf 90163309215764) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 13556596756) (lf 1597573)) (node (lf 1319057) (lf 981897981551394894) (lf 9224471024023693590598) (lf 1319057)) (node (lf 117111747289221) (lf 9297996781644673400884) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 134149076582482) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3252619) (lf 1125982378402398230) (lf 95117487743115)) (node (lf 130304812884133) (lf 7600833256674315042832) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 88519813005320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007157) (lf 91268592222216) (lf 2007157) (lf 2007157))) (node (node (lf 10335994003) (lf 1134996726496591896) (lf 7305658340891777351716) (lf 10335994003)) (node (lf 134153036538020) (lf 8855148809891132719132) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505580115) (lf 1098966829294845966) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792889672658419772) (lf 7453232280287582666764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120407194837147) (lf 1135001675037114412) (lf 13288128562) (lf 120407194837147)) (node (lf 12685107357) (lf 6862999530218191224862) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 891803996489564198) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375385) (lf 747675608972312590) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 1126007667169984532) (lf 4764803079)) (node (lf 1368103) (lf 116561319805012) (lf 1368103) (lf 1368103)) (node (lf 113263121064130) (lf 1135007170112225334) (lf 113263121064130) (lf 113263121064130)) (node (lf 15906726091) (lf 6124958618387998687240) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 9224470997635414523926) (lf 7527046286980976582794)) (node (lf 11745419407) (lf 9150503874056812068880) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 141296371646472) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905641074869) (lf 891787497708077064) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 30238650327047) (lf 981874339434151964) (lf 909817289648783396) (lf 30238650327047)) (node (lf 3825655849) (lf 7527055294175667142684) (lf 3825655849) (lf 3825655849)) (node (lf 16376332501) (lf 111061479538708) (lf 16376332501) (lf 16376332501)) (node (lf 2105473) (lf 7453367388276404027404) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 963869287243235380) (lf 137452242026566) (lf 33537051025429)) (node (lf 8523341871) (lf 837756400565698590) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 13288611910) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 8707745986390446866446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9740205143287027277830) (lf 3359063) (lf 6051225692985136201750) (lf 9740205143287027277830)) (node (lf 22542605918217) (lf 6346364587667236257808) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 8855419052257054507084) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091565) (lf 909801896485748744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938927759) (lf 774708755769425936) (lf 107762474844186) (lf 96217938927759)) (node (lf 11879702697) (lf 7379409281792660979736) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 1157516373094875148) (lf 122609439694991) (lf 122609439694991)) (node (lf 2039929) (lf 8707773004689676255240) (lf 2039929) (lf 2039929))) (node (node (lf 118209782210711) (lf 954870333990141982) (lf 1062939679261343780) (lf 118209782210711)) (node (lf 12416524441) (lf 7822257242551085383708) (lf 12416524441) (lf 12416524441)) (node (lf 14430036119) (lf 141297311170582) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 882783596853755918) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 1116992774085738550) (lf 1126007667169984562) (lf 34636696870935)) (node (lf 1056825) (lf 7379508369780556333096) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 17249026170) (lf 8523603999) (lf 8523603999)) (node (lf 3522857) (lf 738675003700232212) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597722763) (lf 3178861) (lf 8707610882799672016918) (lf 9597722763)) (node (lf 11342749833) (lf 7822122127965194256400) (lf 11342749833) (lf 11342749833)) (node (lf 129207314784459) (lf 9298239996915272777818) (lf 129207314784459) (lf 129207314784459)) (node (lf 15705161902) (lf 84671522357256) (lf 15705161902) (lf 15705161902))) (node (node (lf 82209907356971112272592904) (lf 756694357796782104) (lf 9224254827052323602458) (lf 82209907356971112272592904)) (node (lf 31339638579221) (lf 7896125281440327368728) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 725164211931660302) (lf 5436416017) (lf 5436416017)) (node (lf 1702428837122097210) (lf 76969169551372) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119309428007063) (lf 963862690173468712) (lf 7305793449980110340134) (lf 119309428007063)) (node (lf 1126004373065261210) (lf 954848891365916700) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 1157516374705487908) (lf 14564384921) (lf 14564384921)) (node (lf 3244303) (lf 693632413443768334) (lf 3244303) (lf 3244303))) (node (node (lf 122608365592731) (lf 963880282359513160) (lf 8707755023276515573828) (lf 122608365592731)) (node (lf 2105521) (lf 954857687458938924) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 1157559257807093828) (lf 1056849) (lf 1056849)) (node (lf 3424567) (lf 90165456699412) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 16778215444) (lf 1335443)) (node (lf 29140078370853) (lf 113260637438030) (lf 9003074068540780544074) (lf 29140078370853)) (node (lf 954875284410613892) (lf 8043735278220454035508) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 581671) (lf 630578715964833800) (lf 581671) (lf 581671))) (node (node (lf 112711552835723) (lf 3449251) (lf 9002893895968383074326) (lf 112711552835723)) (node (lf 1062952877965025444) (lf 7527055287578597376016) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871749) (lf 738678858701897736) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 8707610875103090622472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 756694358065217564) (lf 9002758795676143108132) (lf 46732801187861)) (node (lf 30239992635415) (lf 6862945485923151052828) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 88521021014036) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067245805) (lf 107761535320076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120409073885339) (lf 927837191689322542) (lf 16375513138) (lf 120409073885339)) (node (lf 16980091061) (lf 6863008537417445982238) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 141298384912422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 107761669537806) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1098987168514752532) (lf 2617434119)) (node (lf 2751782919) (lf 117658683949142) (lf 2751782919) (lf 2751782919)) (node (lf 44535120453701) (lf 8043708259921224646714) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 7305550239107557474312) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 3539325) (lf 7305649328194964455450) (lf 17043571204103)) (node (lf 3288719405) (lf 1134986279391297552) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 1125988426656464904) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1117027414004367540) (lf 1098953083654127624) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10256777031044749778950) (lf 1134996726765027356) (lf 7305793448880598712356) (lf 10256777031044749778950)) (node (lf 3825639449) (lf 6862999529118679597084) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587207) (lf 141303082745876) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056881) (lf 891789697536802828) (lf 1056881) (lf 1056881))) (node (node (lf 85835946946058649289785356) (lf 1116991674574110772) (lf 137452510462026) (lf 85835946946058649289785356)) (node (lf 12819325087) (lf 7896125284738862252062) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 13557047370) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 9224281842053018107918) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110510650499205) (lf 3359067) (lf 9002704744784033169430) (lf 110510650499205)) (node (lf 10920724719606218145800) (lf 7895891089861657165840) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399305) (lf 1080976069211586636) (lf 14027399305) (lf 14027399305)) (node (lf 1135039063399415980) (lf 1125974681820758024) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 113811198697611) (lf 837759150552727568) (lf 129752707727386) (lf 113811198697611)) (node (lf 11879686289) (lf 7527046284777389129752) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 88520081686540) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710125068344) (lf 9224434961141814099976) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 963870386419859607) (lf 1080953531370700830) (lf 9224434976534976888868) (lf 963870386419859607)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 1125988427595989014) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 1062927584632930318) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 900822190994817082) (lf 1126008766681628722) (lf 52231030431771)) (node (lf 1564857) (lf 7822320299542938452008) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 10805198898) (lf 14967070879) (lf 14967070879)) (node (lf 3506477) (lf 891797393312530452) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624270987) (lf 3285391) (lf 108861718052886) (lf 13624270987)) (node (lf 1417261) (lf 702640715162943504) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456770) (lf 1117024657439916144) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200477232) (lf 9002704737087451774984) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 79724190736521) (lf 819744752580083736) (lf 9002902905366661087258) (lf 79724190736521)) (node (lf 64324987412517) (lf 1134990677437808664) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 1157516373229092878) (lf 16174948559) (lf 16174948559)) (node (lf 138005018534075) (lf 1062926485121302540) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7969822190145161576584) (lf 92369916510248) (lf 891803991187963942) (lf 7969822190145161576584)) (node (lf 4094124085) (lf 981870489130188828) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 891802896977936420) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 7231862345302922264590) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 1135017068199903304) (lf 9002920942854914785348) (lf 8191075032088930599054)) (node (lf 1630403) (lf 1116987274044571692) (lf 1630403) (lf 1630403)) (node (lf 1827025) (lf 108862456348742) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 11140382740) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 11074084997) (lf 3424585) (lf 5503336468) (lf 11074084997)) (node (lf 160532187676709) (lf 981901280086278228) (lf 9224471044914414518380) (lf 160532187676709)) (node (lf 5839069255) (lf 1080962875072053300) (lf 5839069255) (lf 5839069255)) (node (lf 16711753897) (lf 630578717978099720) (lf 16711753897) (lf 16711753897))) (node (node (lf 112711552868493) (lf 3187075) (lf 9224263832052555104278) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 7527091316375616405520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 9127862280) (lf 130306155323533) (lf 130306155323533)) (node (lf 1675407238955171892) (lf 107761266884616) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243039680132513813) (lf 819744752848519196) (lf 108862657576996) (lf 1243039680132513813)) (node (lf 12416639127) (lf 7527046286976412385308) (lf 12416639127) (lf 12416639127)) (node (lf 48933972254741) (lf 270356) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606975724) (lf 129751768203276) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6862900449933387776138) (lf 95668451393582) (lf 13154009156) (lf 6862900449933387776138)) (node (lf 1564735) (lf 7527109338470707314718) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 1318962) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277083) (lf 129751902421006) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 1098989367538040852) (lf 13745036271623)) (node (lf 100617059377319) (lf 131952335110256) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101460473106039078920) (lf 9150566947541339553850) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68726792233005) (lf 675614712372822024) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 3441023) (lf 9224110711864247484442) (lf 43433863667727)) (node (lf 3288703017) (lf 6862891440528599253016) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 141296639574028) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712097975) (lf 8707745983091911983112) (lf 16712097975) (lf 16712097975))) (node (node (lf 100615582834835) (lf 783715955963707422) (lf 9224254832549881741348) (lf 100615582834835)) (node (lf 8120639513) (lf 810733703289798684) (lf 8120639513) (lf 8120639513)) (node (lf 12617996333166656897046) (lf 725164212468531222) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3162371) (lf 9002920912068589207564) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 98966986276916) (lf 134156257230956) (lf 85837127663781805736230924)) (node (lf 860289795624386718) (lf 8043735266125826129950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087631) (lf 2105426) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 747680004065902612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 7231862349700968775702) (lf 110511187435657)) (node (lf 11879653543) (lf 6346382602065745772560) (lf 11879653543) (lf 11879653543)) (node (lf 50033081294923) (lf 1080977168723214414) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161551) (lf 7231799291609604079624) (lf 16175161551) (lf 16175161551))) (node (node (lf 927837190414786698) (lf 954852740864573456) (lf 891797393312727066) (lf 927837190414786698)) (node (lf 16174686353) (lf 7822230218754297856024) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 88520081948684) (lf 5436465229) (lf 5436465229)) (node (lf 2039993) (lf 639588116256112652) (lf 2039993) (lf 2039993))) (node (node (lf 31337759301653) (lf 783718705078321192) (lf 108862791794726) (lf 31337759301653)) (node (lf 67623924949019) (lf 7600977378459460927516) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 891801247240732698) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6124994650483552600078) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 981886984287633466) (lf 1126010965704917042) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 7822230229749414133804) (lf 1548473) (lf 1548473)) (node (lf 778333) (lf 891820489163980868) (lf 778333) (lf 778333)) (node (lf 3195187) (lf 1098962979258581012) (lf 3195187) (lf 3195187)))) (node (node (node (lf 24740957921293) (lf 3457393) (lf 134150485868566) (lf 24740957921293)) (node (lf 59926403915789) (lf 7526983229984559317008) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478159274122) (lf 88520082333708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177905) (lf 738665109035188232) (lf 16175177905) (lf 16175177905))) (node (node (lf 114908697043081) (lf 918823944382414872) (lf 1062934181703204890) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 6641539521041959993372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 88520215904270) (lf 14027432081) (lf 14027432081)) (node (lf 1135045111048782010) (lf 7453160222693544607756) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 50029859676187) (lf 900814494413422636) (lf 909818389697478694) (lf 50029859676187)) (node (lf 4094074925) (lf 7379454321087469649950) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 1157554857613033508) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 8707601871202370748430) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 981896879892283468) (lf 9003074065242245660740) (lf 1318945)) (node (lf 1459212463857270853) (lf 9297996778346138517550) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 2105561) (lf 1157559257941311558) (lf 2105561) (lf 2105561)) (node (lf 3375425) (lf 909818389160312852) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1138821) (lf 3522881) (lf 409620) (lf 1138821)) (node (lf 1319071) (lf 112163273293900) (lf 1098987168514850886) (lf 1319071)) (node (lf 117111747322053) (lf 819754096684089396) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 1157562556744679498) (lf 1990891) (lf 1990891))) (node (node (lf 1207006483456327693) (lf 3277173) (lf 82468875419670) (lf 1207006483456327693)) (node (lf 130304007577765) (lf 6641602564839673528336) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551661581) (lf 630578723279699976) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007283) (lf 8707601867903835865096) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252850312) (lf 981891931351760920) (lf 91270471270436) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 7822131141761518780444) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 50033618231379) (lf 78073983287310) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727732084845) (lf 9224110704167666089996) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834289691) (lf 963864889196724268) (lf 1125991174495682598) (lf 1270064576834289691)) (node (lf 8389107741) (lf 774706005782396958) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 17248337958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 7231871352502177021966) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 909834881834975252) (lf 1006706695)) (node (lf 774711505958748292) (lf 1135023665269669972) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12027664488512367419398) (lf 954863185017077814) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 136355549610152) (lf 5534662808028219293704) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 6346382602072256233604) (lf 3342715) (lf 1062931982679949334) (lf 6346382602072256233604)) (node (lf 11879702671) (lf 900799098767605776) (lf 11879702671) (lf 11879702671)) (node (lf 1062963875027648652) (lf 891801246032773128) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 134706483601589) (lf 134149546344456) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238247673863) (lf 927831143905607708) (lf 137449960325156) (lf 30238247673863)) (node (lf 855785096552431766) (lf 774704906270769180) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 134704738771141) (lf 108862456250388) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577273406) (lf 76971317280780) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8043618172539877081226) (lf 927840490224205876) (lf 13288226886) (lf 8043618172539877081226)) (node (lf 4228309023) (lf 8855274911780210950174) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 17248583748) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 7305793436785970806798) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 1099008059235991572) (lf 40134926016521)) (node (lf 1384489) (lf 138551552360572) (lf 1384489) (lf 1384489)) (node (lf 114912455614601) (lf 1080973870188331080) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 74770146295816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598982) (lf 734172510832263184) (lf 9002758790178584969242) (lf 9961593105864873598982)) (node (lf 7583703057) (lf 702645113209454616) (lf 7583703057) (lf 7583703057)) (node (lf 13893198023) (lf 738678858970333196) (lf 13893198023) (lf 13893198023)) (node (lf 136355683942582) (lf 9002902895471056437256) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 100615985488019) (lf 918823944785068062) (lf 909817290185850916) (lf 100615985488019)) (node (lf 12416622761) (lf 7379535384781250838556) (lf 12416622761) (lf 12416622761)) (node (lf 14967038151) (lf 141297310908438) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 738668406630416398) (lf 3293443) (lf 3293443))) (node (node (lf 103364831715468) (lf 954870335600754742) (lf 107757643006002) (lf 103364831715468)) (node (lf 499769) (lf 981871588641816606) (lf 499769) (lf 499769)) (node (lf 6376054815) (lf 17248977012) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1062931982679457812) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294115631236) (lf 3490145) (lf 9224110709665224228886) (lf 900812294115631236)) (node (lf 11879653541) (lf 7379400270195359711248) (lf 11879653541) (lf 11879653541)) (node (lf 120410416455883) (lf 1135023662786642004) (lf 120410416455883) (lf 120410416455883)) (node (lf 16108044462) (lf 9002686722688942260232) (lf 16108044462) (lf 16108044462))) (node (node (lf 26939175854093) (lf 89619862372368) (lf 1125984577425653786) (lf 26939175854093)) (node (lf 168229171789875) (lf 8043618169236979400728) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 1157562552583929868) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 738667307118788620) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107194376) (lf 918826693899681832) (lf 137450094542886) (lf 84628054252200188107194376)) (node (lf 104466222637210) (lf 8043708243428550230044) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 1125988427864424474) (lf 14564384981) (lf 14564384981)) (node (lf 3293453) (lf 6125012664882062114830) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076311) (lf 918844286085726280) (lf 1126029657402867762) (lf 122606218076311)) (node (lf 1515681) (lf 8043699245025388494892) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 141300398178372) (lf 761937) (lf 761937)) (node (lf 3391797) (lf 882795691481792532) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 671764) (lf 1204363)) (node (lf 1351843) (lf 1080977171206242382) (lf 1062960569982271562) (lf 1351843)) (node (lf 954875284611965122) (lf 7822320306140008218676) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1990819) (lf 141304022384722) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 3375481) (lf 7305793441184017317910) (lf 112709673787531)) (node (lf 130303739076749) (lf 7895981161854204739600) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 141296371138568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727597867093) (lf 7305658325498614562824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004497941) (lf 89620399243288) (lf 7453232293481722200100) (lf 29139004497941)) (node (lf 1098981675520925860) (lf 9150296715071022415900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 1157562552718147598) (lf 185823505596499) (lf 185823505596499)) (node (lf 114852675792889672658288700) (lf 747674509460684812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102814874558611) (lf 94568939765804) (lf 13556596786) (lf 102814874558611)) (node (lf 16980091067) (lf 7379508364282998194206) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694811) (lf 891803994342080550) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408153) (lf 8707610878401625505806) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3342667) (lf 909835981346619412) (lf 1543626759)) (node (lf 30239724216359) (lf 981902377450422358) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661167575234) (lf 8043681238323460374586) (lf 117661167575234) (lf 117661167575234)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 90170288537626) (lf 7527046286980775231620)) (node (lf 12819226767) (lf 918813497277120528) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 1157554855733985288) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664330421) (lf 909801896485994504) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836371463) (lf 981891931620196380) (lf 90165456814116) (lf 47830836371463)) (node (lf 3825655833) (lf 7600842270470639566876) (lf 3825655833) (lf 3825655833)) (node (lf 16376307908) (lf 5503197204) (lf 16376307908) (lf 16376307908)) (node (lf 1056895) (lf 882782498282045452) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 981883685752750132) (lf 13556662346) (lf 51129237069845)) (node (lf 8523341855) (lf 8043681222930297585694) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 17248600134) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 7453376396575170412558) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152083120300038) (lf 3424599) (lf 84672461881366) (lf 9740205152083120300038)) (node (lf 26940786647049) (lf 6862873421732043227152) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399365) (lf 9298140910026889052236) (lf 14027399365) (lf 14027399365)) (node (lf 132507057627309) (lf 74772293779464) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 783715955024183312) (lf 108861986488346) (lf 113810124972175)) (node (lf 11879702673) (lf 7822131139562495524888) (lf 11879702673) (lf 11879702673)) (node (lf 13893197967) (lf 9395511308) (lf 13893197967) (lf 13893197967)) (node (lf 1693423836756607064) (lf 9002920909869565952008) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 819742003801809042) (lf 963859941058854942) (lf 1098968476817178660) (lf 819742003801809042)) (node (lf 16711622825) (lf 8043618171436002656284) (lf 16711622825) (lf 16711622825)) (node (lf 999917878962077846) (lf 1062938032812687382) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3416479) (lf 891790796242714638) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 1135007172595253302) (lf 909835981346619442) (lf 52228882915351)) (node (lf 401441) (lf 7822230227550390878248) (lf 401441) (lf 401441)) (node (lf 105785658223678075989245982) (lf 107762944606258) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375405) (lf 747682203089190932) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10403029131) (lf 3244397) (lf 9224119716864478986262) (lf 10403029131)) (node (lf 11879653513) (lf 7895909104260166680592) (lf 11879653513) (lf 11879653513)) (node (lf 120410282221707) (lf 1080983765792981082) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 693629112761401352) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 774708756306296856) (lf 7453376403172240179226) (lf 82209907429036952849072140)) (node (lf 33538661834773) (lf 918817895323631640) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965201) (lf 1157509776159227918) (lf 7583965201) (lf 7583965201)) (node (lf 1702429936633724986) (lf 891789696731086860) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 828750302635278472) (lf 1080956280485314600) (lf 882796791933206566) (lf 828750302635278472)) (node (lf 137451571470490) (lf 8855419025868775440412) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 11006148641) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 9002704740385986658318) (lf 3375377) (lf 3375377))) (node (node (lf 105014031999119) (lf 981894680869027912) (lf 9002902928456405270596) (lf 105014031999119)) (node (lf 2105505) (lf 9298140892434703007788) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 1126007669787672644) (lf 663585) (lf 663585)) (node (lf 3473719) (lf 1062939679260966932) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597587) (lf 3162439) (lf 107756703334420) (lf 1597587)) (node (lf 1315079681447624741) (lf 963886879429279828) (lf 9224434997425697816650) (lf 1315079681447624741)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 6051162634893771505672) (lf 16712081609) (lf 16712081609))) (node (node (lf 112709673787525) (lf 3473785) (lf 9224254824853300346902) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 7379508356586416799760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 112713566560397) (lf 747686057956655112) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407239156768852) (lf 9002758780282980319240) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1243022086335823893) (lf 774708756574732316) (lf 9224119724561060380708) (lf 1243022086335823893)) (node (lf 11437260579666835849238) (lf 7379454319987958022172) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 64327135158341) (lf 90170758299668) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245757) (lf 108861046964236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120407194820755) (lf 954858789453594670) (lf 16778215474) (lf 120407194820755)) (node (lf 12684992669) (lf 8043600158137004769310) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356763) (lf 1062940782329954342) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522841) (lf 108861181181966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 1126008766681628692) (lf 4764917767)) (node (lf 3691372583) (lf 1135026963804553306) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 927843786276061242) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930637) (lf 7453124191697502322696) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 3359103) (lf 7453223280784909303834) (lf 25840603766799)) (node (lf 3288719401) (lf 5829873772398985314328) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720590862) (lf 725157614727577612) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135041812513849524) (lf 1125974681821003784) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777044238889312262) (lf 89620667678748) (lf 7453367401470543560740) (lf 10256777044238889312262)) (node (lf 8120639541) (lf 7379508363183486566428) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587159) (lf 134151224066068) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105597) (lf 8707754992490189996044) (lf 2105597) (lf 2105597))) (node (node (lf 85837127537679366701088780) (lf 1116999922052169780) (lf 15838576722) (lf 85837127537679366701088780)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 17248632906) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 1062927584633438222) (lf 3522847) (lf 3522847)))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 9224065673668950442006) (lf 92919001325701)) (node (lf 10920724719606218129416) (lf 684626316653428752) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14564270217) (lf 9298276018015710412876) (lf 14564270217) (lf 14564270217)) (node (lf 1080994218401956012) (lf 5682272789415183171592) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113811198828687) (lf 900809545336029200) (lf 134150754304026) (lf 113811198828687)) (node (lf 16174686381) (lf 7379481339386699038744) (lf 16174686381) (lf 16174686381)) (node (lf 14966972559) (lf 882794047046451212) (lf 14966972559) (lf 14966972559)) (node (lf 2040053) (lf 9224470989938833129480) (lf 2040053) (lf 2040053))) (node (node (lf 963870386419851410) (lf 1134996726899245086) (lf 9224471005331995918372) (lf 963870386419851410)) (node (lf 33539064487963) (lf 837755301054070812) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 10335035418) (lf 8120901719) (lf 8120901719)) (node (lf 3547567) (lf 1098956382188765198) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 927843788759089210) (lf 111056177938482) (lf 34636696838159)) (node (lf 1564849) (lf 1080956278002286632) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 129753177489458) (lf 14967038159) (lf 14967038159)) (node (lf 3457327) (lf 909811792090447892) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3375473) (lf 111060741341206) (lf 13624369291)) (node (lf 26941055082509) (lf 6346391609265000529936) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 1135039055949430896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132188794928) (lf 9224065665972369047560) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 114908697059469) (lf 837759151089598488) (lf 9224263834251578359834) (lf 114908697059469)) (node (lf 64324987412501) (lf 6198817663272125448220) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 9529729038) (lf 14027448465) (lf 14027448465)) (node (lf 138004481663163) (lf 1098955282677137420) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 972878685320454280) (lf 783720904101576748) (lf 8707755006783841157158) (lf 972878685320454280)) (node (lf 4094124077) (lf 1080949680932519964) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1157533966891794468) (lf 14564270233) (lf 14564270233)) (node (lf 3490065) (lf 7305649321597894688782) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104918) (lf 109962102554696) (lf 9224281871739832057924) (lf 8191210140627843104918)) (node (lf 1663171) (lf 1135001672554086444) (lf 1663171) (lf 1663171)) (node (lf 2105567) (lf 141300532396102) (lf 2105567) (lf 2105567)) (node (lf 3391803) (lf 91262820859924) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 13221568645) (lf 3457353) (lf 129749620244500) (lf 13221568645)) (node (lf 99517413531813) (lf 1080980469741125716) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528711) (lf 1135006070600597556) (lf 4899528711) (lf 4899528711)) (node (lf 16644964552) (lf 7305541231908302716936) (lf 16644964552) (lf 16644964552))) (node (node (lf 95118293049477) (lf 3219847) (lf 909809593604456470) (lf 95118293049477)) (node (lf 1433647) (lf 819734305474789392) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 88519813251080) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320661) (lf 108860778528776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237015) (lf 837759151358033948) (lf 111061680865316) (lf 1237015)) (node (lf 105015642742935) (lf 7600833263271384809500) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995510293) (lf 1318932) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606975676) (lf 134149814779916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043492070650799079562) (lf 819754099167117364) (lf 129755526299716) (lf 8043492070650799079562)) (node (lf 4228341815) (lf 7600896314765679738910) (lf 4228341815) (lf 4228341815)) (node (lf 137453853434010) (lf 2105394) (lf 137453853434010) (lf 137453853434010)) (node (lf 3293467) (lf 134149948997646) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541129293831) (lf 3195219) (lf 1126010965704917012) (lf 22541129293831)) (node (lf 819750800968704162) (lf 131954482593904) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 119310502125765) (lf 9298140900131284402234) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868428) (lf 693629111150739464) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 9961448981879765196806) (lf 3473791) (lf 91269800181786) (lf 9961448981879765196806)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 725162012774154252) (lf 14027448519) (lf 14027448519)) (node (lf 16711868599) (lf 9224254817156718952456) (lf 16711868599) (lf 16711868599))) (node (node (lf 118207768879251) (lf 810737553727979550) (lf 891802891676336164) (lf 118207768879251)) (node (lf 12416639157) (lf 6863008536317934354460) (lf 12416639157) (lf 12416639157)) (node (lf 12617996333166656798742) (lf 738678859641421846) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3187075) (lf 1062926485121810444) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 107214464335924) (lf 137454792163436) (lf 103914386186381)) (node (lf 516153) (lf 8043744273325080887326) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 15839010924) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 10066509844) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261177481) (lf 3375457) (lf 7453223278585886048278) (lf 110512261177481)) (node (lf 101716168335497) (lf 6420169578360718196752) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627659) (lf 1135020364251758670) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16175161519) (lf 7305586267904576503816) (lf 16175161519) (lf 16175161519))) (node (node (lf 927837191354318991) (lf 954870333050617872) (lf 909811792090644506) (lf 927837191354318991)) (node (lf 8855234388183685070992) (lf 8043591147639215128600) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 141296640081932) (lf 5436465225) (lf 5436465225)) (node (lf 16712114393) (lf 7231763265011608305676) (lf 16712114393) (lf 16712114393))) (node (node (lf 48929945329673) (lf 810740302842593320) (lf 111061815083046) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 7822338307344378200092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 1157536165243994138) (lf 5973385241) (lf 5973385241)) (node (lf 3260681) (lf 82472901722126) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798350) (lf 981891933633462330) (lf 129749620506674) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 819749698637578284) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 891820487016497220) (lf 778329) (lf 778329)) (node (lf 3227955) (lf 1125984577425457172) (lf 3227955) (lf 3227955)))) (node (node (node (lf 42333143965709) (lf 3482023) (lf 137449020801046) (lf 42333143965709)) (node (lf 59927477723149) (lf 7895918111459421437968) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 1319041) (lf 1679437) (lf 1679437)) (node (lf 1974481) (lf 7231862342004387381256) (lf 1974481) (lf 1974481))) (node (node (lf 114910844559501) (lf 927831143637172248) (lf 1098962979259039770) (lf 114910844559501)) (node (lf 93091568025198314593222676) (lf 6862900449926877265948) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 891801246435426318) (lf 16174948553) (lf 16174948553)) (node (lf 1135045110511911098) (lf 9002686724887965515788) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 50031738724379) (lf 918828892922937388) (lf 9002920926362240368678) (lf 50031738724379)) (node (lf 4094074909) (lf 8043537107742221467678) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278171) (lf 1098968479837356068) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293461) (lf 9002749776382260445198) (lf 3293461) (lf 3293461))) (node (node (lf 270367) (lf 1080976071694614604) (lf 909835981883523142) (lf 270367)) (node (lf 1459212463857270853) (lf 837765196658720814) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1777825) (lf 1126008769299300422) (lf 1777825) (lf 1777825)) (node (lf 3408193) (lf 91264968343572) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1204357) (lf 3547567) (lf 13153894420) (lf 1204357)) (node (lf 1319069) (lf 963883580894396494) (lf 1126008766681727046) (lf 1319069)) (node (lf 112713432342661) (lf 7896044232040197341236) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 141303082745938) (lf 1925315) (lf 1925315))) (node (node (lf 1207006484530069517) (lf 3309941) (lf 1062931982679687190) (lf 1207006484530069517)) (node (lf 130304007577741) (lf 6715389541134645952528) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344237589254090412032012) (lf 1157502079175065608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846332147) (lf 9002749773083725561864) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252833928) (lf 1080953530968047640) (lf 747687701452734500) (lf 7674638256168252833928)) (node (lf 134153036562613) (lf 7895918118056491204636) (lf 134153036562613) (lf 134153036562613)) (node (lf 1522266157846528083) (lf 1062938032275816462) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727732084829) (lf 91268860657676) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 87421711769747) (lf 1080958479508570156) (lf 9224434977634488516646) (lf 87421711769747)) (node (lf 12685107381) (lf 6862972508620426952734) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1157532867514368038) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7305658328797149446158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 107757643005972) (lf 1543577607)) (node (lf 810740302977712260) (lf 1135023667417153620) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 118211393167559) (lf 1080963974583681078) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941739) (lf 5682236760618164142088) (lf 1941739) (lf 1941739))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 1098960780235784214) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 7600977371862391160848) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 909815644542287880) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 137448081276936) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830433718279) (lf 954852741669879836) (lf 882795691481907236) (lf 47830433718279)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 134154915848388) (lf 141300532297748) (lf 134154915848388) (lf 134154915848388)) (node (lf 14093889002893577273406) (lf 1098955282677383180) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1286173) (lf 954862087988478004) (lf 129755660517446) (lf 1286173)) (node (lf 8523341879) (lf 9150422816960100646942) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 13288128545) (lf 8389369947) (lf 8389369947)) (node (lf 3473693) (lf 7453367389375915655182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 1126029657402867732) (lf 40134926082057)) (node (lf 26940786663461) (lf 5756068777307456864272) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270279) (lf 1135017065716875336) (lf 14564270279) (lf 14564270279)) (node (lf 130307900154029) (lf 882780298318872584) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96216999387275) (lf 734173610343907344) (lf 9224119719063502241818) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 6641539518842936737816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 113813078204559) (lf 1157515273583230988) (lf 113813078204559) (lf 113813078204559)) (node (lf 16644751542) (lf 9224263824355973709832) (lf 16644751542) (lf 16644751542))) (node (node (lf 118208171532435) (lf 927831144039825438) (lf 9002920925262728740900) (lf 118208171532435)) (node (lf 12416622745) (lf 7527109337371195686940) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 882794047717539862) (lf 122609976533143) (lf 122609976533143)) (node (lf 3318163) (lf 9529622542) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 963870386754863158) (lf 1062957271447273522) (lf 1302559)) (node (lf 499761) (lf 1080950780444147742) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 16778215457) (lf 8523604047) (lf 8523604047)) (node (lf 3457321) (lf 1098960780235292692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652502148) (lf 3514795) (lf 91269531746326) (lf 900812294652502148)) (node (lf 101716168319113) (lf 7526974222785304559632) (lf 101716168319113) (lf 101716168319113)) (node (lf 129206509478091) (lf 1080981566769725526) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957100495022) (lf 9224047651573859532808) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 26939175854089) (lf 734172511369134104) (lf 7453367395972985421850) (lf 26939175854089)) (node (lf 168229171806259) (lf 7822320290746845429784) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 88520215658510) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 747674506507747340) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101715094462601) (lf 927833893154439208) (lf 909818389160411174) (lf 101715094462601)) (node (lf 137451705696443) (lf 8043735265026314502172) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 1157562553523453978) (lf 14564384969) (lf 14564384969)) (node (lf 3326221) (lf 84671925010446) (lf 3326221) (lf 3326221))) (node (node (lf 105014032031887) (lf 918844288233209928) (lf 7453376426261984362564) (lf 105014032031887)) (node (lf 2105529) (lf 918828890439909420) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 1157554859760517188) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 891802890870751252) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 15838576660) (lf 1335435)) (node (lf 1368227) (lf 1117005968225271886) (lf 1098989367538106442) (lf 1368227)) (node (lf 918844288368394372) (lf 7822338320538517733428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1597603) (lf 1157559260491448428) (lf 1597603) (lf 1597603))) (node (node (lf 95118293049483) (lf 3408249) (lf 7453367393773962166294) (lf 95118293049483)) (node (lf 130304812884109) (lf 9150359758868735950864) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 725162012505718792) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867061) (lf 7453232278088559411208) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46731190542357) (lf 734173611149213724) (lf 747687703600218148) (lf 46731190542357)) (node (lf 1499191) (lf 9297870667660967264284) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 88520752545812) (lf 1744981) (lf 1744981)) (node (lf 114852675792889672121417788) (lf 8707610877302113878028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120407060603027) (lf 810743601377476654) (lf 671794) (lf 120407060603027)) (node (lf 12685058221) (lf 7822230222052832739358) (lf 12685058221) (lf 12685058221)) (node (lf 67626072629275) (lf 909818394999078950) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424537) (lf 9224119712466432475150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 108857154650132) (lf 2617368583)) (node (lf 30239321546759) (lf 1117010366271782998) (lf 30239321546759) (lf 30239321546759)) (node (lf 117661570228418) (lf 8043699252721969889338) (lf 117661570228418) (lf 117661570228418)) (node (lf 1925323) (lf 639585917232857096) (lf 1925323) (lf 1925323))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 738675004639838234) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 1080943083862753296) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 52232104534031) (lf 1098966828892192776) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135043461982863572) (lf 74772294025224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 47832447049751) (lf 1080953531236483100) (lf 1062939679261081636) (lf 47832447049751)) (node (lf 8120639543) (lf 8043564128240474112028) (lf 8120639543) (lf 8120639543)) (node (lf 134154915848388) (lf 10805198868) (lf 134154915848388) (lf 134154915848388)) (node (lf 1056893) (lf 9224254819355742208012) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 981891933230809140) (lf 129755928952906) (lf 33537051025421)) (node (lf 12819325111) (lf 7600977379558972555294) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 13556596769) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 891790797048430606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083657170950) (lf 3473751) (lf 693636811490279446) (lf 9740205152083657170950)) (node (lf 31338833158153) (lf 7379382255796850196496) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564270277) (lf 981896877409255500) (lf 14564270277) (lf 14564270277)) (node (lf 139104127393965) (lf 1062924286098046984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113811198713999) (lf 810737552788455440) (lf 111061009776666) (lf 113811198713999)) (node (lf 16174686383) (lf 8043492068447412797464) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 10805673996) (lf 14966972615) (lf 14966972615)) (node (lf 13872528070710125068344) (lf 1125974681821265928) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 963857191877664914) (lf 981874339568369694) (lf 1125990074984054820) (lf 963857191877664914)) (node (lf 16711622809) (lf 8855274910680699322396) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 1157554856673509398) (lf 1777753) (lf 1777753)) (node (lf 3449251) (lf 909805195020632078) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 100066497904694) (lf 108857154650162) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 819747499614322728) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 108862456250418) (lf 14967070935) (lf 14967070935)) (node (lf 3391789) (lf 10334978068) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13624254603) (lf 3309933) (lf 10066739222) (lf 13624254603)) (node (lf 12416524425) (lf 8043483056850111528976) (lf 12416524425) (lf 12416524425)) (node (lf 129206375243915) (lf 9298276025712291807322) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200706608) (lf 7305604282303086018568) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 82209907429036952849072136) (lf 783715955561054232) (lf 891797394118197274) (lf 82209907429036952849072136)) (node (lf 64325524299827) (lf 1080947481909264408) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 738678859104550926) (lf 14027448525) (lf 14027448525)) (node (lf 139105067229403) (lf 909804095509004300) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 972865490711134344) (lf 1116985077504344104) (lf 9002893904764476096550) (lf 972865490711134344)) (node (lf 137451705688218) (lf 9150566931048665137180) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885013) (lf 11007172644) (lf 16711885013) (lf 16711885013)) (node (lf 3408145) (lf 6125057700878335901710) (lf 3408145) (lf 3408145))) (node (node (lf 122606218043535) (lf 1080973872671359048) (lf 9224263857341322543172) (lf 122606218043535)) (node (lf 9445588753034933305504) (lf 981879285223211052) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 909835987185123398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506487) (lf 1098968476816801812) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 873787397950750852) (lf 3211591) (lf 108856349179924) (lf 873787397950750852)) (node (lf 160531650773029) (lf 963886881576763476) (lf 1126029657402867794) (lf 160531650773029)) (node (lf 47834058006599) (lf 9298122882434240004148) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081577) (lf 6124949611188743929864) (lf 16712081577) (lf 16712081577))) (node (node (lf 95118293082253) (lf 3506553) (lf 7453376400973216923670) (lf 95118293082253)) (node (lf 1062952877965025420) (lf 7822230214356251344912) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871693) (lf 9127075848) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675407239156768820) (lf 9224119709167897591816) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1243039678521868309) (lf 783715955829489692) (lf 11006263332) (lf 1243039678521868309)) (node (lf 101717107859607) (lf 8043537106642709839900) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 91270269943828) (lf 46734814781461) (lf 46734814781461)) (node (lf 139105067180221) (lf 111060070252556) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120407194820747) (lf 954870335063883822) (lf 108864805060676) (lf 120407194820747)) (node (lf 16980091053) (lf 819742002056183838) (lf 16980091053) (lf 16980091053)) (node (lf 138003407790235) (lf 1157559255793827878) (lf 138003407790235) (lf 138003407790235)) (node (lf 3195163) (lf 111060204470286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 111056177938452) (lf 4765048839)) (node (lf 3691307015) (lf 119857707204698) (lf 3691307015) (lf 3691307015)) (node (lf 40136939708425) (lf 8043735281518988918842) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 9002650693891923230728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43432789811215) (lf 3383707) (lf 738675006787321882) (lf 43432789811215)) (node (lf 3288719377) (lf 6346382606463792283672) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 88520081440780) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982617780) (lf 7305793433487435923464) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10256777044239291965446) (lf 756694358199435294) (lf 882795692421578788) (lf 10256777044239291965446)) (node (lf 3825541145) (lf 7822230220953321111580) (lf 3825541145) (lf 3825541145)) (node (lf 52232641470487) (lf 141303619682324) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105593) (lf 9224263826554996965388) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280084) (lf 1135006073083625524) (lf 16375513170) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 918821193858514974) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 671777) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 1098956382189273102) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187370117) (lf 3440987) (lf 90170020102166) (lf 110511187370117)) (node (lf 92919941079177) (lf 5829873768000938803216) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 1117004866230616140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1135037413930401964) (lf 6124994647185017716744) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 783713206245908618) (lf 918823943845543952) (lf 137449289236506) (lf 783713206245908618)) (node (lf 11879653521) (lf 6862999526919656341528) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 891801246301208588) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114393) (lf 639588114242846732) (lf 16712114393) (lf 16712114393))) (node (node (lf 1253401) (lf 89620801896478) (lf 11140481062) (lf 1253401)) (node (lf 34638576115739) (lf 7822320292945868685340) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401625) (lf 10805788698) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 1125977980355641358) (lf 3383707) (lf 3383707))) (node (node (lf 52228882882575) (lf 954865386523361338) (lf 1062960569982206002) (lf 52228882882575)) (node (lf 1564833) (lf 1134999473530830888) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 141303082745906) (lf 14967038111) (lf 14967038111)) (node (lf 3211569) (lf 84667898478612) (lf 3211569) (lf 3211569)))) (node (node (node (lf 909811796654784651) (lf 3408241) (lf 10067001366) (lf 909811796654784651)) (node (lf 33538124849165) (lf 6862900443329807499280) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634004080183119200394) (lf 1135043453995942008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974509) (lf 6125057697579801018376) (lf 1974509) (lf 1974509))) (node (node (lf 114910844559503) (lf 878304192119652376) (lf 909811792627712026) (lf 114910844559503)) (node (lf 33538661720085) (lf 6346391615862070296604) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 10805690382) (lf 14027432137) (lf 14027432137)) (node (lf 1135045111048913114) (lf 1125976880844013580) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 1269787) (lf 810742501865848876) (lf 9002902911963730853926) (lf 1269787)) (node (lf 4094124061) (lf 1134992876461064220) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 909817295487451172) (lf 16711884953) (lf 16711884953)) (node (lf 3522833) (lf 7453223274187839537166) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 954875282128011340) (lf 1062957271447388228) (lf 8191210140627843104910)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 1826977) (lf 1157554859894734918) (lf 1826977) (lf 1826977)) (node (lf 3506491) (lf 882796790993436692) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 11074117765) (lf 3490121) (lf 134148203626516) (lf 11074117765)) (node (lf 95119098552453) (lf 1080980471888609364) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839118407) (lf 8043618185729653817398) (lf 5839118407) (lf 5839118407)) (node (lf 16644964520) (lf 7453115184498247565320) (lf 16644964520) (lf 16644964520))) (node (node (lf 112710479093893) (lf 3244411) (lf 8707773012386257649686) (lf 112710479093893)) (node (lf 1360121175480778766) (lf 8043618164838932889616) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 1062963875027697860) (lf 141296371384328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136905641320629) (lf 111059801817096) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 17044108140551) (lf 878304192388087836) (lf 11006525476) (lf 17044108140551)) (node (lf 12819292327) (lf 7822194192156302082076) (lf 12819292327) (lf 12819292327)) (node (lf 64327135043605) (lf 10804936724) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606910140) (lf 137448349712396) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 8043618172539944263826) (lf 837768497676632116) (lf 134153572876356) (lf 8043618172539944263826)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967331803290) (lf 13153894433) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326235) (lf 137448483930126) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852209159) (lf 3227987) (lf 129749620506644) (lf 40133852209159)) (node (lf 95668787273890) (lf 1135043456478969976) (lf 95668787273890) (lf 95668787273890)) (node (lf 13490512069) (lf 981886981804605498) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441600868396) (lf 738665108095533064) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 9961593097067841052678) (lf 3506559) (lf 7453232287984164061210) (lf 9961593097067841052678)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1157507577001721868) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309215415) (lf 7453376393276635529224) (lf 16309215415) (lf 16309215415))) (node (node (lf 100615985504407) (lf 837759151492251678) (lf 8707755005684329529380) (lf 100615985504407)) (node (lf 12416639145) (lf 7379517370382741323804) (lf 12416639145) (lf 12416639145)) (node (lf 14564384967) (lf 10066599958) (lf 14564384967) (lf 14564384967)) (node (lf 3195139) (lf 9224434963340837355532) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 837769597188259894) (lf 137455329034356) (lf 87971467575436)) (node (lf 516145) (lf 8855419026968287068190) (lf 516145) (lf 516145)) (node (lf 6376087583) (lf 17248911468) (lf 6376087583) (lf 6376087583)) (node (lf 3326245) (lf 882787994900283412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261243017) (lf 3408225) (lf 738672807764066326) (lf 110512261243017)) (node (lf 12416524455) (lf 6641530507245635469328) (lf 12416524455) (lf 12416524455)) (node (lf 181424653697099) (lf 9298140914424935563348) (lf 181424653697099) (lf 181424653697099)) (node (lf 16174932143) (lf 7453160220494521352200) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837191354310794) (lf 981874338628845584) (lf 84667898675226) (lf 927837191354310794)) (node (lf 32439284441139) (lf 7379517368183718068248) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965263) (lf 1062938032141598732) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 7305550241306580729868) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 819747502097350696) (lf 11140743206) (lf 84626873552489231146975240)) (node (lf 11585104751533025091610) (lf 8043699236229295472668) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 88521021472794) (lf 8120901705) (lf 8120901705)) (node (lf 3326217) (lf 7305586271203111387150) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550765582) (lf 1116994973108994106) (lf 134148203888690) (lf 86441664369572614550765582)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1157533969039278148) (lf 778321) (lf 778321)) (node (lf 3277107) (lf 747687700647411732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 42334217707533) (lf 3506545) (lf 882787994900512790) (lf 42334217707533)) (node (lf 11068532865974057410572) (lf 8043492064049366286352) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551710789) (lf 141303082745889) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974449) (lf 7305649318299359805448) (lf 1974449) (lf 1974449))) (node (node (lf 6493974569610265067656) (lf 954852741401444376) (lf 9003074042152501477402) (lf 6493974569610265067656)) (node (lf 134702591025317) (lf 7379409283991684235292) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 909815644944941070) (lf 14027399313) (lf 14027399313)) (node (lf 9298289549712696230074) (lf 90169349013516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 927836092177694764) (lf 9224281855247157641254) (lf 50031738740763)) (node (lf 8389107765) (lf 6862963501421172195358) (lf 8389107765) (lf 8389107765)) (node (lf 51133398212635) (lf 11140382753) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326229) (lf 9224110705267177717774) (lf 3326229) (lf 3326229))) (node (node (lf 270365) (lf 1117004868713644108) (lf 9002920943954426413126) (lf 270365)) (node (lf 178125984563269) (lf 981880384734838830) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105553) (lf 111061479604298) (lf 2105553) (lf 2105553)) (node (lf 3440961) (lf 1062940778772611092) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1335429) (lf 3178821) (lf 13288128532) (lf 1335429)) (node (lf 1319065) (lf 981897979403911246) (lf 9224434995226674561094) (lf 1319065)) (node (lf 117111478853765) (lf 8043618184630142189620) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 134151224066130) (lf 1925283) (lf 1925283))) (node (node (lf 1207006484530167821) (lf 3342709) (lf 1098960780235522070) (lf 1207006484530167821)) (node (lf 103915460010125) (lf 7527046280379342618640) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 725157614459142152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056435) (lf 9224110701968642834440) (lf 2056435) (lf 2056435))) (node (node (lf 10403111059) (lf 1116982327987077144) (lf 7231871364596804927524) (lf 10403111059)) (node (lf 134152768102564) (lf 8043492070646436053020) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823237144659) (lf 1157554856136638478) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727329366077) (lf 7305658327697637818380) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102815008792731) (lf 1116987276527599660) (lf 13153894450) (lf 102815008792731)) (node (lf 12685107373) (lf 8043564129339985739806) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694859) (lf 891803990382395425) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326231) (lf 7453232281387094294542) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 1062957271447273492) (lf 2617319431)) (node (lf 810742502000967812) (lf 116559172321364) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 963883583378350274) (lf 1116992771602710582) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16846266603) (lf 6051171642093026263048) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 9224434968838395494422) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 7896125277042280857616) (lf 12819226791) (lf 12819226791)) (node (lf 44535523139599) (lf 88519813513224) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028021) (lf 882780298319118344) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 963859940924637212) (lf 891802890870865956) (lf 47832447000599)) (node (lf 3825655861) (lf 7379481341585722294300) (lf 3825655861) (lf 3825655861)) (node (lf 14497259716) (lf 111055640731668) (lf 14497259716) (lf 14497259716)) (node (lf 1720445434923302974) (lf 7305793435686459179020) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 15944730714125) (lf 954870335466537012) (lf 134153707094086) (lf 15944730714125)) (node (lf 4228243487) (lf 9297996769550045495326) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 13288874054) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 882783597793673230) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061028098951421958) (lf 3539285) (lf 1126034055449444372) (lf 9740061028098951421958)) (node (lf 31338833174565) (lf 5829855753602429288464) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502125705) (lf 9298113888429124780108) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091597) (lf 891787497707831304) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113809185431691) (lf 756694357259911184) (lf 10335174682) (lf 113809185431691)) (node (lf 11879702701) (lf 6862900447727854010392) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 747686058225090572) (lf 14966972619) (lf 14966972619)) (node (lf 16242098358) (lf 909801897023062024) (lf 16242098358) (lf 16242098358))) (node (node (lf 118209782145171) (lf 954852741804097566) (lf 9224281854147646013476) (lf 118209782145171)) (node (lf 16711622837) (lf 7600896313666168111132) (lf 16711622837) (lf 16711622837)) (node (lf 14967038103) (lf 88520753037334) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 78068681179150) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 981884785264377910) (lf 1098986069003108402) (lf 17044242358287)) (node (lf 466993) (lf 1134993975972691998) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 16778535034) (lf 6375989279) (lf 6375989279)) (node (lf 3506473) (lf 1125982378402168852) (lf 3506473) (lf 3506473)))) (node (node (node (lf 900812294652559497) (lf 3539297) (lf 747680007018823702) (lf 900812294652559497)) (node (lf 12416524453) (lf 7600761199080276983824) (lf 12416524453) (lf 12416524453)) (node (lf 113813212455051) (lf 1135024762298269782) (lf 113813212455051) (lf 113813212455051)) (node (lf 16107815086) (lf 6125012661583527231496) (lf 16107815086) (lf 16107815086))) (node (node (lf 82208726765350394861289480) (lf 734173610880778264) (lf 882790194863439898) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 7822338305145354944536) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 141296773791758) (lf 7583965257) (lf 7583965257)) (node (lf 1702429936701104218) (lf 9395404812) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 119307280507017) (lf 954870334661230632) (lf 91264968441894) (lf 119307280507017)) (node (lf 1126004373065261210) (lf 9298113862040845713436) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885015) (lf 747687708901818404) (lf 16711885015) (lf 16711885015)) (node (lf 3211535) (lf 7453178238191565750286) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076303) (lf 954873083104755784) (lf 891820483862380612) (lf 122606218076303)) (node (lf 1450145) (lf 9298113870836938735660) (lf 1450145) (lf 1450145)) (node (lf 1056857) (lf 1098986072023400516) (lf 1056857) (lf 1056857)) (node (lf 3359031) (lf 909817289648668692) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597579) (lf 3293509) (lf 16375513108) (lf 1597579)) (node (lf 1351717) (lf 1135020366734786638) (lf 1126010965704982602) (lf 1351717)) (node (lf 954873085387358340) (lf 918833288486420532) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 133056612024482) (lf 1126029660020228204) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 112710479093899) (lf 3424633) (lf 882787995840184342) (lf 112710479093899)) (node (lf 846773498580074636) (lf 774698309201002512) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306155323595) (lf 1157509775756574728) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528305913909) (lf 747672310437429256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 34638307680295) (lf 711654511487467548) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369429) (lf 141297310679060) (lf 48933972369429) (lf 48933972369429)) (node (lf 114852675792886373586534460) (lf 9395650572) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102814874558603) (lf 837765199141748782) (lf 15838576690) (lf 102814874558603)) (node (lf 12685058205) (lf 8043591150937750011934) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357961242) (lf 91270270304294) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3473689) (lf 9529868302) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 1062958370958917652) (lf 4764852231)) (node (lf 3691323431) (lf 1135024764781297750) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 918836587021303866) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 7231763262812585050120) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 3506557) (lf 7231862351899992031258) (lf 1171471)) (node (lf 1450033) (lf 1116971880881782800) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 1157559253780561928) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982863540) (lf 1062924286098292744) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 47832446984199) (lf 1116982328255512604) (lf 1125990074983792676) (lf 47832446984199)) (node (lf 3825639465) (lf 783712105525526556) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 17247649812) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 7453376395475658784780) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 1080962877555081268) (lf 134153975529546) (lf 51129237069837)) (node (lf 12819325103) (lf 7822338308443889827870) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 13557309514) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 909805195557945358) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92918464454789) (lf 3490135) (lf 8707556839604143472662) (lf 92918464454789)) (node (lf 10920724715757726105608) (lf 7526956208386795044880) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 9298239989218691383372) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399416012) (lf 1098953083653881864) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113810124955787) (lf 819744752043212816) (lf 10335436826) (lf 113810124955787)) (node (lf 11879686313) (lf 7379454317788934766616) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 17248124940) (lf 122609439662223) (lf 122609439662223)) (node (lf 1693423836756377656) (lf 9003074032256896827400) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 963870386017198226) (lf 981891931754414110) (lf 9003074047650059616292) (lf 963870386017198226)) (node (lf 9150418326558640242840) (lf 9150422815860589019164) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 1157559254720086038) (lf 5973401685) (lf 5973401685)) (node (lf 3482023) (lf 78070828662798) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 107214598553654) (lf 1098987168514752562) (lf 52228882915343)) (node (lf 1564861) (lf 8043618178033072422952) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 141300532297778) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 84665750994964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10403045515) (lf 3342701) (lf 107762206408726) (lf 10403045515)) (node (lf 6789194545579406164104) (lf 9150287701274697891856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314800843) (lf 1135026961321525338) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132188794928) (lf 693629114908885000) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 810737553325326360) (lf 8707755000186771390490) (lf 82209907429036952849055752)) (node (lf 29140480991253) (lf 1116976278928293912) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 747686058359308302) (lf 14027448521) (lf 14027448521)) (node (lf 139105067032763) (lf 76971317035020) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972878685320454294) (lf 1134999476013858856) (lf 7453376409769309945894) (lf 972878685320454294)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 17248321572) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 90169483231246) (lf 3440913) (lf 3440913))) (node (node (lf 7010483411371519295630) (lf 1117002669690388552) (lf 909834882371895364) (lf 7010483411371519295630)) (node (lf 1614019) (lf 1080958477025542188) (lf 1614019) (lf 1614019)) (node (lf 1827033) (lf 909835985037639750) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 1125990074983677972) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 9463472261) (lf 3342663) (lf 111055640870932) (lf 9463472261)) (node (lf 160532187643941) (lf 981901277938794580) (lf 1126034055449444434) (lf 160532187643941)) (node (lf 5302198343) (lf 9298140896832749518900) (lf 5302198343) (lf 5302198343)) (node (lf 16174882985) (lf 76974940848136) (lf 16174882985) (lf 16174882985))) (node (node (lf 112710479126669) (lf 3539321) (lf 891795195094941718) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 8855247882485865283600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323589) (lf 10805641224) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675405039931916340) (lf 9127215112) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1243039680132481045) (lf 810737553593761820) (lf 107763145932836) (lf 1243039680132481045)) (node (lf 12416639143) (lf 6862963500321660567580) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158293) (lf 141298384551956) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664527037) (lf 9395912716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073901723) (lf 981880387217866798) (lf 111063828348996) (lf 120409073901723)) (node (lf 16980091037) (lf 7379535385880762466334) (lf 16980091037) (lf 16980091037)) (node (lf 137453853434058) (lf 409633) (lf 137453853434058) (lf 137453853434058)) (node (lf 3244315) (lf 9530130446) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3457359) (lf 1062960569982205972) (lf 1122313)) (node (lf 10846928735012546469894) (lf 1135039058432458864) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12101460473106039095304) (lf 8855419042361449857082) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129722466349) (lf 9224011622776840503304) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43433863553039) (lf 3408255) (lf 9002749782979330211866) (lf 43433863553039)) (node (lf 7583703087) (lf 6641530511643681980440) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 76974471151628) (lf 14027448523) (lf 14027448523)) (node (lf 16712098007) (lf 7453367386077380771848) (lf 16712098007) (lf 16712098007))) (node (node (lf 87421443301523) (lf 774708756708950046) (lf 9002893903664964468772) (lf 87421443301523)) (node (lf 8120639529) (lf 8043591149838238384156) (lf 8120639529) (lf 8120639529)) (node (lf 47834326425623) (lf 137449758998548) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105585) (lf 909804096046317580) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736280076) (lf 1135014320561684532) (lf 16778215506) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 8043708244528061857822) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1318994) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 738672804676943892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92919001391241) (lf 3211615) (lf 738672805616582678) (lf 92919001391241)) (node (lf 11342766245) (lf 6198808649475800924176) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1135019264740130892) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 82472499068936) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927828394321764490) (lf 927831143100301328) (lf 882790193923768346) (lf 927828394321764490)) (node (lf 16174686377) (lf 7379508360984463310872) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 909815644810723340) (lf 1712209) (lf 1712209)) (node (lf 2040025) (lf 78074720927756) (lf 2040025) (lf 2040025))) (node (node (lf 13745439023113) (lf 774711505823563816) (lf 107763280150566) (lf 13745439023113)) (node (lf 67624193450035) (lf 8043681221830785957916) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 17248239642) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 5682272792713718054926) (lf 3178761) (lf 3178761))) (node (node (lf 86441664234464075638292494) (lf 963872585778118714) (lf 1098989367538040882) (lf 86441664234464075638292494)) (node (lf 2105535) (lf 7527055302971760164908) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 141303619682354) (lf 14966972575) (lf 14966972575)) (node (lf 3162419) (lf 1062934181702746132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1155085) (lf 3441009) (lf 129752439291926) (lf 1155085)) (node (lf 59927477723173) (lf 7379409277394614468624) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634058123378647646346) (lf 88519813898248) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177937) (lf 90169080578056) (lf 16175177937) (lf 16175177937))) (node (node (lf 97316510998665) (lf 900809545872900120) (lf 8707773014585280905242) (lf 97316510998665)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 17248141326) (lf 16174948557) (lf 16174948557)) (node (lf 1135045111048913082) (lf 675616913275142156) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 32437673631771) (lf 819749701120606252) (lf 9224263840848648126502) (lf 32437673631771)) (node (lf 8389107771) (lf 6862945487022662680606) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 90170758676516) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178773) (lf 738668409717555214) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843072142) (lf 954875284275494988) (lf 1126007667170099268) (lf 8191210140627843072142)) (node (lf 46734412161093) (lf 8043618181331607306286) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777873) (lf 1098987171535028294) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 891803990382395412) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13221601413) (lf 3539273) (lf 137447141163028) (lf 13221601413)) (node (lf 99517145063557) (lf 1117009266760155220) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834057990151) (lf 900819989488533558) (lf 47834057990151) (lf 47834057990151)) (node (lf 16107765928) (lf 9224002615577585745928) (lf 16107765928) (lf 16107765928))) (node (node (lf 112711552835717) (lf 3277179) (lf 9002920917566147346454) (lf 112711552835717)) (node (lf 97318524477583) (lf 837748703984304144) (lf 97318524477583) (lf 97318524477583)) (node (lf 936861435992506508) (lf 882794046778015752) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664576213) (lf 9127477256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 129753378816036) (lf 30238650343447)) (node (lf 12819292311) (lf 8043555121041219354652) (lf 12819292311) (lf 12819292311)) (node (lf 102762089264516544363790356) (lf 17247387668) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153060609204256956) (lf 891789696731332620) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8043618172539944263818) (lf 900818892459933748) (lf 137452107808836) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 7896044219945569435678) (lf 8523341883) (lf 8523341883)) (node (lf 137453651968154) (lf 13154656324) (lf 137453651968154) (lf 137453651968154)) (node (lf 3375389) (lf 909805195020877838) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 134148203888660) (lf 22541666230281)) (node (lf 100066833784994) (lf 136350381621368) (lf 100066833784994) (lf 100066833784994)) (node (lf 110514274869385) (lf 1080966173606936634) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329504812) (lf 747672307484491784) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 747682206042079258) (lf 9961593105863934074886)) (node (lf 3288670225) (lf 7895909108658213191704) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 725164211797442572) (lf 14027448463) (lf 14027448463)) (node (lf 16644980950) (lf 891787498513547272) (lf 16644980950) (lf 16644980950))) (node (node (lf 118208171548823) (lf 878304192522305566) (lf 9002902910864219226148) (lf 118208171548823)) (node (lf 12416639129) (lf 8043600157037493141532) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 10805755926) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 675618010907705358) (lf 3227907) (lf 3227907))) (node (node (lf 103364831715482) (lf 900819991971561526) (lf 891820483057057842) (lf 103364831715482)) (node (lf 516129) (lf 9150566932148176764958) (lf 516129) (lf 516129)) (node (lf 6376054863) (lf 16375513121) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 909809593067159572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756688309946753156) (lf 3440993) (lf 8707601875600417259542) (lf 756688309946753156)) (node (lf 11342766217) (lf 6715317483540607893520) (lf 11342766217) (lf 11342766217)) (node (lf 181425459003467) (lf 981901275455766612) (lf 181425459003467) (lf 181425459003467)) (node (lf 15772278959) (lf 675614716399370248) (lf 15772278959) (lf 15772278959))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1062934181702942746) (lf 1187857)) (node (lf 1378133375436881971) (lf 819738703521300504) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 1157554856002420748) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979483) (lf 7453124193896525578252) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210772) (lf 837761900606865448) (lf 129753513033766) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 9298077833243826683932) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 141297579606042) (lf 5973286937) (lf 5973286937)) (node (lf 3178765) (lf 7453160223793056235534) (lf 3178765) (lf 3178765))) (node (node (lf 87421577519247) (lf 1135009371618508858) (lf 137447141425202) (lf 87421577519247)) (node (lf 2105533) (lf 837764097147093036) (lf 2105533) (lf 2105533)) (node (lf 778273) (lf 909834887673495620) (lf 778273) (lf 778273)) (node (lf 3309875) (lf 11006148628) (lf 3309875) (lf 3309875)))) (node (node (node (lf 42334217805837) (lf 3539313) (lf 891795194289471510) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 7527028265980833103888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 42336231399437) (lf 134151224172660) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177937) (lf 7453223270889304653832) (lf 16175177937) (lf 16175177937))) (node (node (lf 7674566190327676371080) (lf 963859940656201752) (lf 9224434971037418749978) (lf 7674566190327676371080)) (node (lf 134702859460773) (lf 7526983236581629083676) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 78070828769294) (lf 16174948497) (lf 16174948497)) (node (lf 1130536563082215610) (lf 738667310205927436) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1270064574955225115) (lf 954857689941966892) (lf 1062940778772971558) (lf 1270064574955225115)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 11141390374) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 91268994875406) (lf 3162391) (lf 3162391))) (node (node (lf 270361) (lf 1135019267223158860) (lf 9224281872839343685702) (lf 270361)) (node (lf 178126521434181) (lf 1080959576537169966) (lf 178126521434181) (lf 178126521434181)) (node (lf 1712289) (lf 1157554860163170378) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 1098969576328445972) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p36853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c525cac73318520e0c2d98737184a13ac16182010e6a309c39483eb17294c663998c29070616cc39b8c2509d60b0c1008735184e1ca41f5868b0ab22e56368888d111e1d2c3a687a10ede217c0db80eb0bda05d40e780af031e2e5256fc737184a1ccc614863517b64c8c6fa80370e6a309c39485f907d60f941ef83f50806308c34585590b561b44446874b108a14840b98adf021a4c62992c737184a1ccc6148633183e337c03d92fd16814c8603980149beb17e49918df52642149a991c735184e17e41f583e506724cb498ac17315bd37d639a8c27184615643998c290d161cdc6128df50c66308431a8bdb183e1ca41f483df0da2223c3a6876f26464c346578a9b05861ad498a829904361872991c735184e308c2ac873318521a2c39486d1111e1d343b78737184a37d43198c210c6a2f6c60f85fd26464c5422784a2a62b01dc04c8a9b04024c526facc1f0e6a309c39b8c250e6630a43948cab26464c9443b874d111e4cb46fa8c230d1615643684df58e6a309c60f8cab265a112439b8c2526464c9443b874d0f8637d4995856115be01745e6861104a14cb619b8339179a017456f532b983e32ac2278737184a4c8c99288770e9a223c39a8c270e5217e4994c6d1264f1a2429653258e6e3094394866ca6470b041618bcd00b62a6a990cc1f0e6e30943998c2908063084319844f19554c7e161931589d603ba60fc6250e6a309c39b87330bf2193c98a85590aba308c60f931d8806149a98dc2c309d619ca98bc37d0e1d4c5639b87330c4a193c32883eb07be4c5498b9319968202840e153178c621cd46138737184a1ccc61487290bf20fac1f285b307061c3c98988a7078e0cdc19c874b179a2b7c43a81730ce601742738c1ea62b1cd46138733185217e4344868b0a52308a989c3830b664c46368870f111a4c3e45488a6a61b17f41f583e901320412985c7350e6e1872984c3f910221d2410c53078f76203e42c880ea60b1d4c3c9530382f64c063718d64a5ff49a444652fd87d60f7c0e152fb8c561bea97cc7370e66189432752f78a1620fe000883f10e21d0297ac7bf0eaf22643ab52f385ee0862978c5870a114bbe167821b04dd2c86977837706e62c82977cb1707022d42976c72f0aa616dc2f652eb879a1b3c95c87fca58317cc960528189de005494083ef08a9063e1eb85f303e9062e0c7818b00294ba603580a6a5cf0e3c971c205037d4ace2f692b30a411c8e2f692e30e454b962f6926d25c722cc42d52e1871e08140c681bea5bf4a9c39352dd840a0e241d683eca5b70ecc3ec521b87c20f4490d52d98d0a183a96bc06b0029067e2b58528833b067c005819ca5870fbc27785cf25861804231856b08214b562f985f507d94b4e201849ea4e31a1c93852d188c61352967c7fb07994b0e27792c30c014b36007807308561352965c3ef081d4a9e95383cca59317c42f783ef07e21152963c20b041a09ba962c6830d814b0e21d84d4a58313543168662a57f01ac05152bd8d0e1afa577c72b0e5e2bba95dc75310cd1f6611c83228f031f643c052b98e9a223a95bc5ed0f4222a442e5289a51206c295ac8a90f994ace42e92b191522112431c75110c617b2957c38125554ab62f784d4a55716bc31c827f09161f44418c86510614aa61e6926d254f1fe4459c8b511654a962318598a547226c3c052a184de09061068240a53f45342c49146a53b14240c1929b907a1e5e4448796a533189c32a482390461e0294bc6270ca53316167838d0436330e6628cc307d94a56167838d04360a3a949c20702e217e41f6529183720bec3d187e591221f92947c6870c1d4a3610d838d060505ae103816a83df080c0f7528b8c4e183a944c7a7079a4a1e3a88800a50b366c6cc83ec9b0735fc6c183eca5070eb41b1528187e2005293fc50b24b349643c04171840e05c293ec3ef00291d9e3b388239136208a93dc50924f3117c93bc825107949ae1c1926aa4eb22243b447f1916a1fc2939c3f1098611e2938c62b0c1d109e1f88426a4df18ac33047278e561714393526d8e561c9a935c72d0b660f340dc87fb24d322a43d052678e6219c4932c3cd10f221ec3ff463d8e5a1cc431e5263907a2276444889c885b003c2164849916a2122930c3f108592106284874590821a643a2888490d32264434478590e21e1292fc5f30326166a920c017094537ce03492408e8700043a287429b9f18ac39b87350e6617cc34386f50dee198435f86c10af20d442cc852f061a130c6e792450c2237ca6e7c6111b9d497644d8766a46b48d4230473f8e7e000292dc01b0029496644d883a904b222441247bd900e22643eb47498e921ef292bc3f3003e124c20852558e6e1ccc1f483df00da007c249864f052202aa929d22b10714896000922504311dde44c8776a4a3069c0c0524f85c649369218508a4972164420524990e220fa923c43d0c35491628582e52487210442c87de8fb3226c3ec5241803e005291fc1a7023148f60878d34a4771f5c3dac8990f6948e617882e28ebf22643af47dd90e21f7291bc45f246b0004412923391121cfa918d22d07f920a642c8828a45f11f422f522d904248ae44c8806a45301a407880d8a44f085c00092258f6a226439c522384f21204910c1a7010d487e0348014902b226c40a521d81e2128290dc20d0559) (ReplayFast.packedGroup 6 0x6dc38581790dba166c63540898e6e1ccc1f583e907ae01a40358cf1055a063c5ff8bc501662ab4045808905f2195c6078dbc96731ccc39b8c730e6a31c42fc83eb07ca0f7c08383050a5206fc60c8c6116721a3469a4a0387ca0f7c501830507ca0f5c3418323183d280e39b87350e66306499787330e6e31cc39a8c710d1a280a9aec3e507be0c2a685c7370e6a0fa41f2801d002e09bc30e4c5598c2315460c4cf18e661cdc63985f307be0f5c034806b00da33c46e783690b3a342c61f86e318d54d6e3448304a5831cdc2fe92c10ccd4d5e0ff816301de225e3c688910edd1fbe2c68c6a8f3f4d543cf8735027604e436247e3912e0c4c3a987ee8f3f4d5c9aa811b00ee1cdc51c8a3b07d60f7c1eb801500d201ac03687e3031e2dcc5e2935b26be273c0a08c650b864d743cf5363855a198a3cfc7330e6e31cc1c185b303fa1ca41ef83d7036e1e7c3d387550ea21ea445781d90e160e7436e936186d230fa9afc7330e6e31cc1c185b303fa1ca42f983a326be06dc3cf87a70eaa1d443d488af03b21c2c2de86dd0b3a31aa9afc73707be0f5c9aec17706c630fa3f3c8b50fcd4d6e39b873318e61cd463883e507be4d66344868d060a30629abc5f907d60f9400b81728fc70fac1ef87e2a6ab0fac1f285f902dd4d4e95b81b6a6a322549a7c8650f214d3665784351bd14d2e3128650a69301c400a53478e6e0aa43315345828205c298bc3830371375e34693169407375c6ca83e507ae353c1918a02a6834d0442d53438bda1dc63c6889110bd1d3e3a78770a68322d43d44195832a005299fc6250cc54cf60b1932503714cee12a8224a6731cd439986830d7e1b04357852f061a0b9c99bc507266b490c170532d80d6063a993c73507ca0f5c19186830a921afa6bcc7350e66182c3574c0f8e6e1ccc6078d7918e54a4698383fe844b082c112523d8a961afa6bcc63717e531f639b873307d20f7c1478656981f1cdc6074c5186724c4a612c7370e6a188a607c6330c722fba5f2c7370e6a17f42fc84550c350be617c92f90e6e31443998c57181e18d46128be498ab1a3491e4c4d86421b12617cb6107f9303e97c8dd505f235e46178c0f05de34c2617c3e507be0c02611c44f08192ed62008b61a60e085a575c7370e6a097c30e4a038622273a456c7530ee91f361f482f925f21ccc62b873718a20f7c14c8be50c6a36f217cd30b0e6a1cdc17c861a8f971cd439985f90e9b149c35a42f9984601dc107873318ae1cdc628874d006e016c5558201058613ac077876d0e961f3417c8c0f04362f9431a838104fd0be63a6805d15d6016c555873518aa1ccc62b868d05f11d3639a8c550e66315c1f283df0e9a1a243468305181d1d36611801d00ee083c39a8c550e66315c2fe85f907d60fa41f2874d1556040c03487cb16c202ac2d983830436303c19988ad02164cb2456c1fd25211f2e2fe83e907d6040c0578c2300ee083c97c873318ae1cdc62887290bf20f941ef809517ca0af431a838118fa32ac13f87cb0f9e1d543a787a9115a05cc69881bf0e1e2bac0ab81750bb235340eb81df17691d36611801d07d60f7c06f874d043602b405387e380d606fa3a6c5f907d60f94607932d05f31cd462a83330e66315c1be873718a20b0c1008c23003a083c39483eb07be158499a810b16c206fc03593370e961f8c45382f914060f343fe874d111e1b32501c73318ae1ca45018bb5030e06246178c4d06ae16943854a03940628041ce9326a66f1cd462a83330e66315c1be873718a20b0c1008a0314021ca43fd83cd031600546178185073a2ed299ac73518aa1584199873318ae0df439b8c5109d60b0c1008c2300ee083c39485f307d60f5c17d87e30e961db43c587fb01d6057c1e680af0236074c0fb8bb4a66717f41f583e900b60412611c7350e6e0fac1ef81c316c2308c30e532d82e62baa611d32d181e4be43998c570e6e31442fe83eb07d2086c10f826917ca04146118aaaa6631cdc39a82570c394cb697c873518aa1ccc62b82e70d1a4cb4706932f8d061aba996c3df25f20fa439b8c510e66315c31a829517c94cae1fe930704294c9e0c58c2ea64b1e84454878aa6471d3c43c531d81120052613c3e907be309c1109319802e0a62613c3e907be0054612821b00c6022414a4c2587d20f7c1484c23834a09c431a8079015a337a610c7370e6a187402e861a983f1cd43604c039126206e43d881a9673043c0868b3895bf2b7c21c4bdb841e0c2a56fc3f50a591f263a987c8939f1cdc39a89cf0c352a6e39b87350c35273e60f8735184e1cdc61287331852273c56f8c210c662a6c611868b1c1a2f346f28e050a2a34c25e6c7350e660f941ef86b5082200841804a9ba62a0fd439b8c2515be30842718733185218cc2d78735184e1ca41f283df153601dc245882d105e1d2c3a78875115a19cc1e282bd05821c3c5ed8bcd0d121a346018df584360c2a54dcadf184237d401b85fd07d60fa4082932515354c562fc8526a61b041c00a4adf95be307c9868e0d262a1cd439986830d594c562fc931ca61b1cd46138733185217e4344868b18462e56201852c968301b400a4adf9bea00dc60f8737184a1ccc61485fd0bf218d49918bdb261a2a6c56f84a300ee02845a0931918464c549938b94a62b37d401b8735184e17e41f583e50ac2)) (q (ReplayFast.packedGroup 6 0x18bc34386f48edb1ccc39b8c7307be0f5c36e86e326c10656071811b0e6e17e41f583e50fde1cdc1eb85f301c6046c1f581f3178a1ccc090811f18ca273c0ca859b0c5e1af437b4195832a1db259cc0e302364d52422c76d0fdf05bc576476d8e6e0f5c2f980e302360fac0f98bc5147228ec090811f18ca03944e741378e6e006c20284091886318409b876c832b0f7c1eb862f06d1039635e860e81c71ccc39b8c73070616cc39a8c710e520f941ef80e30e96229c07281950c62375c3878c190d120c2a0cac089199e065439b808907be0fa4072829917de09e46b741958e6e0394071874b114e1ccc63983830b661cd463887291bae1c3c60c868926b9039607292f90e6e1ccc639873518e20e0c071874b114e16cc39480e50c621c3c3458c610d1206542fc8b9481cb0654072801901c61d2c42287330e6e31cc2d9808914721cd463885fd07d20f7c3f784a307ea100c630868b0ab214840868aed00ba0a5411147ef85f22ce417c808907d20f7c3f78cde9673022439b83e907be01fc14a8bee8ff71e443a888950da11fbe14a8c0e8f5718c42fe83e907be01cc14a84a1181e0be23cfc06f26190656072826918490396071874b0f421ccc39b8c730b6607f4044873518e217f41f583e9020a2ab43cf86890d1a30640ca931700f22fbc10d8c250e6e038c3a5855301ca31820cac7370aa631842fe83e907d602240828aad105a1ccc63985b30bf20f940ca81730a5a2bb41fa840305f201ec27287ab09151e7e39b80e30e96154c63088a70f421ccc63983830b661ca438786310f3e03940ca47ab981e321410d803f17a5065639b83eb07ca17e40b98aed021630642fe83e9011204145568c43184a065410d807917dd1e7e39b85fd07d20fac0448105155a1ccc63985b303fa4c5c03d87cd0946100c621876d8e6e17f41f483eb0112041455685f907ca05cc645804115d9154e39b85fd07d20fac0448105155a229c42287a10e6631cc1c185b303fa1cd463887290d1615643878631026e4c5c290807b07ea128c3e641378e6e17e41f583e5021a04da0cac7370bfa0fa41f58089020a2ab42fc83e5190a010409bc17315d9039699887370bfa0fa41f58089020a2ab4071874b105a1e843998c73070616cc0fe85f3262a0fd420182f900f613940db8cc9090a05d46e7845719c616743f740e38e661cdc639838303fa022439a8c710e5217f42fc83eb07d21e2c44680e3183203945768561067205840af8037021a04146308aad007e01045e98c43026e083c10d8bef00f24ca415d83f508060be427292aa826f1ca41f283df032903962fc83eb07ca05bc04487350e6e17f41f583e901ca2ab4082805700b2188a072c7350e6e31c40728c6501c630643cf8553066e04dc5e945538e6e038c60c80e518ca22342a94195832a0c2a2a9c3e50e6a1cdc63885530e520f7c18281958d121b3209bc3eb07ca17e40b980370e6a1cdc638855310ba1db43998c730b6607f451c8a3b0e5201740298c4309d217b497680ed0b8631ac0578bc5026e06540c740e58e6e1fec3998c73070607f439a8c710e5204fc0a08bc5139e0cb41d183cd0e6e038c60c87350bf20fac1f2817301ca1e7c55680570c451e7e0448737057e0aec5e9929517dd039639b805900ba2ab415f8bd281c71fec3d5878b0e661cdc639838303fa022439a8c710e5217f41f583e906660614576879f0bb6154c2ae8c6518864d5409f8141178a273c1d183cd03ba02bc0808aad01ca1cdc2fc83e5077a0afc0718bd303ba01745e2813f02e1039639b873518e21e7c2ae8c430aa631942ed878b030a2bb419987fb0f561ccc639838303fa02243948cbd027e05045e289cf07460f340ee82bf01ca2f4c02e8c848f3f1cdc39a8c7106661ccc639868d111a1d3639486d0830b0ccc0fe85610216057a044c7330e6e31cc39a8c7100ee1e7c57681ff0ac20ce40448c1917fe2ce45ff874d0e6e06145e2879f15da07fc51c8a3b07d60f7c0df817500d6062c9968015187e22940c6839d0eaa31ac3d485bd03b14cb6399873718e61cd4638808918321a341be874d147228ec394806b0316005461f818d18d61694371870a97ff1ccc39b8735011206145e2879f15da048408f8c65139e1af43578bfea60307fc2d9810b262d4bfe0bc93008f8b21ec3e252c583fe4cf2044c08907ca0f7c99883009bf31cd49624cf1820e4b5a62ac3cd02c21ff43c6c8910f191d3639b879f15da0f941ef801d003e1d320c2cc55030a022439b879f15da28e451d85f307d60f941ef83d7064207dc67880151be600743a6c3010e99342e9a68df88e9b1cd439985f90e9a2ffa678c73707ae17cc1f58c5501120c840f981750e6a31c43cf8aed067215840ff80770e6631cc394814516e62ffc2d983830d1206dc97f86cc98ab1cdc3cf8aed0e6a1b043418bff8e661cdc639873518e217e41f283df060a14a462a4b3996e616cc0859317264a057a501c7fd079906161f58069265905161f583df030a06fa044c737147228ec39a8d0b1406022400a8b39178a050c0a286c496731cdc5018d0b147628e404480150f3e2bb459c86890e6a31c419c85610e522ffc60fc74b111a1b425ffc7330e6e31cc1ef8a031a1628ec51c8089002a041c1f581bf16e60e0c2d9879f15da2ce434481ff00ee1ca42f987a1114e) (q (ReplayFast.packedGroup 6 0x34bc37dc6832672143435646f9861a37e2379c1ff067215843fd815e8d4716cc1c1870f036a12be457847390ca1e9a15bc6830c1d088621f80648383088401087ca81a303441ef83d706c5063e0c78b7116a605f4587418f90a22ea40bc8c3c826f0fc430740d18be603442cd80d10e6617cc34286f70c5e1662068c0d10e661a1437c40d187be0fac0e083f10bfa0fa41eb80d1026e30f44f082b70202063c54f8ba902f23304675807900f6038405a80b30fde1f346478c330f420a541478645055a006499d84c30d461bca15bc137187a0f7c1f581c101a201d415b8d6508e6356c2c38d5e88e70fc439a87330bfa131423984790c0618a421486ad06d3100c25142b7815e1ccc62083830b6630f4344841301121ca415b8e0b0e1616242c188a51c061d5426288331866137425742b78b16336c0d38d2e826f355c6e483591b3503463998b7516e22d4c3718dc880eb1a241f583e907be1bec0e0807500e20adc14a880707be0f5c1b180710e9604dc0578733019e03443d0836916ea2c3c5b88b530dc605f46b241378e6604da3a5c5f30b310da61ef83d706c618c41b481fd0e661ca46208c3d175216cc1c1870f0b7a0e9c0bc88b103b61c263a987b286d321446ab42b780ea01c405783df07d61bec0e080030d120fc439b87350e6617f42f983d70eda180c356874b0c62195c31392d30b3a0da4214842b018e033c06887a10e121fbc66787350e661ca42fc83eb07ca0adc0b98079155e2ac45518a530aba31423f7c73317e62e0c5f692ff17bd0ade0fe8089056e1cd439987290bf20fac1f2803700c205bc0a089cf0fde13ac03c80ed17e62fc43b98383250e2f4a3f7c7350e661ca45578ab115460cb42ae93128e9701c41f885fd07d60fa425082f90e96303c08280c71bfe337c214847f087e37923b6c07107be0fac0e085fd08da12843a580c70f5511b639b87330ca101d61ef83eb0df607042fe83e902021fbc03a874b08ce11b43d5474b8e6e1ccc17c8657181e1db2384c0890e661ca45ba8a7116462c8427582c30c6a1c24453874b10ea19ca384c73316ea1ca42f9870f0e12169436e859d16e121460bd81771785201e1f887370e6a1874214843d100d21161ac9244900f17f424f880704361f2a403c3e907be31f414c47ef8df61cdc39983e907be01d414a86290c9e119c3d547a18f422cba3d5c7370cc11e863998c0117fa4c0c5fd46fb8bfa0fac1f483df0f5601bc08081c30df60be497c876d87d20f7c66f82950e9b1cec538807f151d1cee03d807d16451bee03985fd00061cdc39a86f325a6186a379c5fd093e038e1f8843d081d022639b83eb07be022407181c316e5065621f8060826f189c37d40e381121cdc2fe83eb07d20f941ef83d701c6046c0ca810525262ab4576813705f201ec6428157197111be32b8c0f19bd04de39a873718e20fa41eb83df07ca038c08d819525262bb42fe83eb0112041455681370e6631cc23786f30d161a346308c1925a6310c6128041190a01e46fa8bee8de717f40448137094218c439a873718e20fa41eb83df07ca038c08d819525262bb419c85610e6631cc394931288df17f40448137094218c439a873718e20fa41eb83df07ca038c08d819525262bb419c85610e6631cc1c185b30e521a249884195826e1ccc39b8c73070616cc044873518e21ca42fe8b3915da158419c846f0d1206543e6873b094106560fe87330e6e31cc2d98383032a1bcc0db808907d20f7c03f8bef052a1cdc3998c730b660e0c59c8aed0e6a31c42b0833908de1a24394873b8c624c42237c7330e6e31cc2d98383006e065459c8aed0e6a31c42b0833908de042c60c83e507be0c12379c737006e2ce4576873318e616cc1c181950e6a31c42b0833908de042c60c83e507be4d6c3d0874b111a1cdc59c8aed0e6a31c42b083390e9911be0fe873a832b04dc071811b0e6e17e42f983eb07ca0f5c0ba81f3178a05dc0bc8c3f18d616743798844826f038c08d87330e6e31cc1c185b30e6a31c42fc83eb07ca06540ba8137006e11bc63087ef0ab207f419c810d0e77058c99281b488df04dc0ca87370eda31ac03980e30bf211bc2938737147228ec92d446f8b2a046c39b8a39147617e42f983eb07ca001492f816f0a4e2f14576811f0242273c632854b0d7a183c21f8469081904de0ca87370eda31ac2ca807301c6046c0448a39147617f41f583e907ca0f7c1eb810525262ab4576813724be2f1408f8121139e319435e860f0c5211bc234829518b2035c17c8c0f0aa702d468341378e6e154c09b8c608aa71cd439b8c7107d20f5c1ef83e501c6046c9498aed067215843998c730e521a2c60f8552826f1cdc0ca8073147228ec00a850d0e6e0fa41eb83df07ca038c08d929315da17f41f58089020a2ab43b68851188601046428ca900f614243e68839026e1cec6508807080132f62fc85f30852152a428c5f9080e149a3b6c7370eda16dc63280e3023617e42f985b918b20f5c1f585bd178a07dc262854a8edb1ccc39b8c730eda30fc37188508edb1db45ffc3df07ae0d925e9c32d07420f32351c6a30c1d21460ca817508ae1ccc39b8c73070616cc39a8c710e520f941ef859110a21d5445293590e151db62bc873317a50656071811b0e6e1ccc2f983eb07ae07cc5e2819518d605e43b68d6517a7) (ReplayFast.packedGroup 6 0xfac1f285f902e62bc4028873518ea02240208409195e0af4645408f8e660fac1f285f902e62bc4107805107be070c0478b75021a042c6318c1b0a5a061403c8bf304364c2a0c2c3f50e661cd463a808907ca0f5c6428409007e31145ea8403198a11ba046c0510e660fac2fe85f907d20f941ef818502062ac4046817303862bc45ba808f021607061828c1a811f32e464580e119cd02360c287331482290c1f585f307ae02345e381f703ea023c678409b892601b4052408d8e6602345ba80770bfa0fa41f5818502062ac439a8c75011217e42f983e502e62bc4047809b07ea10246228465007e2f540e08ce71a4a02cc05a8c0118b6184426a865f1a2e4cc492a4465830a1ccc2fe83e907d6040c558808d16ea026c2fc80890e6a31d403b83e502e62bc41fa8409188a023c39b8c8b03821872204c56109d60b0c100804101de10e43ba809d900a207a04dc73307d60f942fc817315e201442fe84550a5a31146318041021a322a047c0510e6617f42fc801f003a11541108d0b188902363998a411486023c04e8bc7011a026c00a409d8e66290452183eb0be60f5c0fb81f519e2026e00f809d013610245f9408f8e66119462285fd07d20fac0c281031562001402887331482290c1f585f90be60f941ef8173037e2bc4678818d008214a42a58c6f1952318c2818c66811b1ccc2fe83e907d606140818ab101121cdc2f9806d011a023c26a8bf30cae315c62d86370aa511960c285f90bfa115400f84050e660fa41f581031562290452185f307ca0f7c1eb8173191606fc578803f19e22f540fb8d0f25822f1c08f87d918511016028873307d617e41f283df02e62bc40cf830518c6043c60d41c180a21ccc1f283df16ea04340858c631836100c185821b01590616399873518ea2a6c0e08a9b080a113c0c2873308da21e443d88930e6a31d4394846517aa01741348af10ac20884368446d81121ca4338446584864c2a204c73318ae0144044873704e218dc32b8e0d1bca0af46984407821a16b49624185806e0144399873518ea02241f585fd0bf20fa42f285e309d6138c5588c570202016c02c8099012e01dc5ea8af117e62dd419b837f258a04340c2440581121ccc16082c317aa016c55842bd80a21ccc2fc83f50a3a0612110c0510e661cd463a85f907ca0f7c185852d18361a3c63141858a5a318a03ac87d00ab21943b94053858613ac07540518d121ccc39a8c750e6e1ca41f583df00ea014454d805303862dd402a8af106721584368888f11221dbc43b8185266618720c2c1fd006e0224399872907d20f7c558805f058613ac98d8269030a03ba02acc2100e9014e03a873300a63084578405380ee01d401b86890e661cd463a80890e5207fc19c85610da2223c448876f00a64c7c55840538e6a01d454d873700b61872028c075006e1a24399873518ea290452180890e6e1ca41f583df000a006c00b87cb03862dd40fe8051188a188c273855d00a6013c5788ab106720b0c368888f11221dbc43b80ef263601e43188c2717e5014639983df07d6005c0e18b7503fa006401b86890e6a31d4044872907d201540288af115620ce42b082c309d61b4444788910ede21dc077931b030b01e4318829917e501d634487330e6a31d439483eb0bfa17e41f283df02e62bc454d822102361bcc0c287cb08aa01d415e801d06010af63998af11482290c1f585f907be33c40df8b75021a149c63141858e661cd463a83eb07ca17e40b98af10ac20ce434487290da22254432879103fe088408d81611536223c448885f111a22a44168a430bfa0fa41ef83f5057a10142018c57080e070c0828b751562061401f807b18362f5494a846e880f022427187331482290c39483eb0be60f7c03b8cf1037e2dd42d885ed090a115c2cc8c6f0afe16146af44058e66290c54d82bd0e521a241f583e50bf205cc578873518ea088408d86f307be318c208810d16ea06fc0e1808f020e102215ec405080e2f32110ca9b0e661cd463a868907d60f942fc817315e20ce439485610da2223c448887708ca10f49858221084a316c04484dd0f961ccc39483e507be0c0410d8bf3057a19c2232c5f90be6152c110c7350d061afa0e0c33706722f5402e8af081a316cc98b84af0e1d01d60e080d100ea0fc439b87330bfa0fac1f483df03861194083822105f2195c237874d020a11b437c801488db006c236422188120882237c7370e6611bc17c44098e6a1ccc1f283df0df20054204802106021ad237cc3e507be082c1808d7888cb17f40e0873b07e21be44e782210d064c9c106860f0e6a1afc39986ad080632f4232862509411cee1f583e50bf205bc1ef81c30e6e1ccc2fe83e905f2195c6078d311a9a337c39d846d0e960414655815714a51d2e1f8801b087e1032236cc0f1c0a34c42fc85271bca14545b4807f17d108862fe849f094618a423641c187d60f941f8807501a20f7c1f4828f0bf2082c0e08015020e05bc0e187530e962b0c0fe873315e216cc1c18175052a18c434487290e1e22bc3a887a7036e17f41108683006e183c082864514a601ec17c475381a201d41f883df07d20a3c10581c1002a041c39a87331a861bec6a4474b82aa1d2c0ab822187be0fa414781c10e6a1ccc2fc86830d5e1ab494a850d0a4e0884654933919391d2e39a87331a3e)))) (q (q (ReplayFast.packedGroup 6 0x4b2a600c43d08512ff6124821497e7006c9654bf18f620f325f7d2b911712fb640287d497d310f42154be58af2142a5f1c42f155d2f7e1788ffe97ab0fbc3074bd388fa2abc5e6d22d08b92f1e17882e0978b48ac0004b83848608fa5bac0230e8d2dce0ab802516e304cc3c2874096d3008c3a14b538e861f7c1704b398e8e20ac22e4b2f83be0352591d32309090d861af8360961f1a14578c62b0dfd2bb617982e086c30d841f6488d911a4c3c3854aeb85c21a5c561c7ef0fad2ac63f082e0955f11f41fe408581c20212556c47d0a2a1002551c30d04812a7e4258a9188c214bc547c4a524c129c62c4842908561294297846124ee212a42fc58910bd294e214883d148712944128460947700943a149cfa4961eea45ac2a9047922a62688428914f0bbc444489f8a2e0bcc99b489b885e226625284289123145442e488f8046038439f8761010922261708883a4760862440c06b003e49f243dc3ef25b121e631583f110ad21de289850690e3218c45e486b8e0219ac31d486780421042426c3f104162132432c4a508b92186010822690bf49e4425485d8a0e216e929840090b31a44171485784164b62429c3f119e12146240845c909f1f84415484d803a33c2425c5890a1520de33793230fa902762af809c906707f4944465f89d2197a046c1ff011903460fe80d0905f0cf496d44078ab6101a351c1fd0d4520b603792cc903f07f493546718ab619c2379c72f0de508862d4822088db1cb4236481d8e5e375a40cc1fd262d1f6619e87d88d9f1cbc36746cb8e5e1b2a0dbc1fd036d06d60fe81b4836307f40d841b383fa06ca0dcc1fd03711c9639587248e431cac39040e78402039a074c20101d11b3639786cc81df080407740eb840203aa336c7310cd9058e0ff816282bf07fc0af415d83fe05720b0c1ff02c11c2e396870a8e1f1cb4387470d8e5a1c32337c7310cdd201e432884e8fef219440e47b190ca1ec23a3c7f70e8d1f863fb87e08f3b1fdc3ce47878fee1e1a3bec7f70ef91d963fb87648ebb1fdc3ae479b90b21e6a3bdc8590ef51d8e42c8762900b21ec41b480390f620ba3e9c87b0fa51f3e43d87ce9003224442547ff912220623f4c8910fd11ff645488528fe722a43f947fb90e2220a3ccc8710f311de643887788ff32224435476191121d822e5c89b0b950b1644d82c48eb3226c3ac47ef913222022f6c8670bd91f5643085ec8f9b217c2f647cb90ba17b23e1c85b0bd9172e42b85ca879b20041e647398ffe0f32162c7d50589000639c80008e8f1d1c00044e787de37ca0ebc1fb03ad07660fd81d883b707ec0ed40ed840203b20eec1fb03b90b0627382c08aa7173c2a9457f8e6615fa32bc2090cad026e00f809a8113081c044440f8042103a0c5c37d0315014e10080528f671cc498d47a986864bba3d3c34325190416104810481ff082407f40fd841203f2081c209020510361f7840c8203082408041bd840a06f223ac3f308e907de10181f683e7080c0f9441187de1042205c3ef081510ae1f8842a88530fc4214447187e611c223cc3f308f105ce103817282db081c0b6416f840e05ba11ec20d047911de1f984768e3f1ccc38f423f841a08fa11dc20d0475088e1058222844f082c11341f1840607c20fac20303e91c76399871c8e371ccc38d47198e661c622f2c2090bc911961f784648f4309441e687fd0f2722443e14791879a17b495d88028eeb1fe41e64773879a2014401477183be035a3b6c4d124c11da603480f1014d1b4603786d08eab2bac5f247538d820c8491e47418e8200023a8c0e1017d1cf639e80008e970bc4109473b906e21ec426472990e2227a37cc58d08c11b460ef80dc80a31b9437180508d6b2a4455280b914f119ce6258c490c6a2f8a061c1c70056030c00092330ed119c60fe810d066a058a04ec163086e02743c9465f80820aec03c935685831cc416086728caf0b4408045e589fe0b64081457f872e1c722a9c4ed25a1138e27a8600890b1cc433841c3840a070a237c2d1052911b61c1870c88cb006c61144098aca174c2778600880b189433443eb8c261854031422187ee138424541c18bda4d040ee41bf840201ec2d881b8831b07f41bf80790371062e39685ab0d221c3a0a2c2f105ee4052046c3390ac217b43b8815e811315a40b7405188ca08840468069015e1ccc5208a4301120fac1ef8051006e03c400a8ab10382080416184eb01da2dd43b581bf031605140c688b502ea31045e38c6f0f520e742de81da80a301441f283df0e6617e4202852d18c61cd463a84090e660fac1f285f902e62bc402884050a5a318c1108a4114860f7c6578d35021a055c5ba8d4f19e206fa110c405002e007411044658e664bf45ba81c1880a014439985f907ca0f7c2968c6308ca04440e04405880a119602887330e6a31d41f283df1a6a11b423244059536113c202446d80a217e4294408f8e6e1cd4923408d811e023454d8449087a0886028873307d617e41f283df061605cc110852d18362bc469a810f18c50af619b8252811f023439987350e6e0fac2fe83e9011e2ac408184490c35023e046808f0892023c00c80df030b09a4031408f811a0144399873518ea17e41f283df011e01dc0c28c45057a34d421e852d08cb318c204c68f03810af63998077030a101462241858e66) (ReplayFast.packedGroup 6 0xf5e02892dc86db0144300436b80a20fb2184c36b079e0db2183c30907b20c1a047c749042901460288c171b55014602883e907ca0f7c1eb84130c22360c343875280a3023c39b87351b922fec30192db0f561294265873300a236ac67b802f1b721d54285883b0c36205421784228eab2fec6dc8603011e4b6c6d587370cc64bf42978537189a3502399c7551b7a023c5fd86030e6e198c97e8dc90e660fa41f283df07ae4cc463686831b860c0c1b292850e060bc46044c6d811e2fec30187370cc64bf49988d6e98d34cb45e04b5182f22d425fdc08f07e61cdc31686630c1e083497e4bf997f22fec36f8bf698bf100462ec80f1109314e9258884989f273c2844c4b8fc20b8a5b0cb6107fd305e047862d25b52ffe249846497d717241d5872297030eac3924b7d8a262172449c30d0a5e227a37dc8b30e4919ce5ae8bb302ee30b2047d33725f2023a2fecaf5170205ec5be408f811e37222fcc6070c161bd40cb86f68be703c403042f98e9e1e920acc1590f21023e2fc82f91b661bec23e85fd0eaa4cdc047849d0dba1ccc2f98597189e36e22fcd337011e368a17cc5f907d24cdc6d986fb08fa17f43aa808f093a0be436f86dd0be60f7c14885970ce51ea62528dd68bf32ffc99886fb0bfa1d5499b808f093a1cdc39a861b0892187436e8db30e6617e42f988931bd21c0c2cb85251bc6161c6258c6918da317431b868f17d61ea460b48939b664cdc04787370e6a186c30e8243085e17f43aa849d0df64cc45ff86dd0e6617cc23e8c53112636543818597189e3642629c5fd0eaa4cdc047849d0e6e1cd430d84490dba36cc39985f3195e1c0c2cb8ca9189f161c625489388fa2abc013880910161d64412804d0096497c39b87350e66313c62983390ac213ac16186cf090a4c8c4494bffa66e4cc49938df88df71d547028bff0df637525ffcdb30eaa38142c386dd0be6165c99b808f1bca1ccc2fc8e0d0a4a144c62f8c5d0dc22ffc61a46fb8e6a1ccc37d5339834a1ddc08c4d7388c212946b99260a66f4cdc2fe85f32672135499d93470c061d4a99dc3e907ca0f7c1eb8d82a6730fa41f283df07ae360c39b87350c3a199c3d582390c061b02626c73518994cde3088daaa6670c44170532f901e0ffa3b8c06f0ee14cb661d817716dd19ce39b87330ce51da600b8768a6531624284531fa5721f3298dc51307fd4c5e3ee82e08ea71cd42fc85f30ea521162c58844a62b01c406e4b9f973e2e440938ac697531b7c5d4531380da124c23a53118522028a97cc68707e218ac97c930d841a183a97cc7370c56198439b83e907ae134431593629537006454d527d838606626eec1fd06fe01fc9a94d8583b21c242f64d738a5e142a54dc25504451d563aa842f15351d5639b873307d20f7c3aa808f0c4a1944327849b051e4cc46d583e907ca0f7c1eb92929ad30bdc10b47558e6e1cd439985fd0bf2187430d824324fa1d5422a82690c4a4be4328847b04e236149958d690c2235ca6c2c7551bba18446c2527da5f211ec6d187350e6e187493e933104861ccc986827126954c369958d6ea4fb49f439b83e907ae0ab431284d10cc14c2e312860ea60748ac1ff52ffa51a19ba97ec73707d20f5c15684cb0cc14bbe106928ea5db0bc499a52db8e6e130c33052d38a261412968c47f1121050e0a181f2a59b082c30744dd89ba4b0698787ca80eb1ecc03a8052a577143443352ab8b0e142a953c4630b2d493692682e0a52b161c62c52938c22360a946d32311754a2612a823c90af189c42b52878c5201b424a8474a4fb1cdc99f526b8c5211d292fc2f90dbe117a92dc2010faa1f343a7878d01da0f1c0b1525580421032923c3b703e948f602e834902e548ce217861e9c17037406b8e03859604126ffd24b0a1537ce01380311cb52a8e14d8aa29baf209422e4dcf885e10aa3b2c7651055366e98792ce98870c346214d79861a08fa6b2c257047d357e05b80ec9ab70ec41b14d57870a0d8a6a7c02b113535363a0879902fd35261c682c707d9336e66d8cd907d9350e6af8d5d07d934d631582a70cc534c634286ab0df9316e289869887f30fe4405882508ba129462d92609a5f00049158c849a4b15bc0b74d1f89e210a268bc0270e8d343e95387249a17209422f4d078a5e4982675c66505b20362673c5151fed338e7fb8cdf978a2ab2667c26719930bf41124cc589f2195a660c42f18ad0fe61fc842f0856316e2978c5a997b09a4224861e9973141c655c42f194314bc2154c9d84ae08f2647c47b0821226621e889897e7113c5f94c8b88be20849158400990b11f42004c7d804a226e39f8c57104a226a3dec7bd05c531d617280ad8fba1d02054c0ad000602a2639c6ff0dea0e2c38f4c718b421002311c65d0c4531ae63580a498df12ec220842897c712945f1842898d70e4c1484c67978a1002632c02b0e8d318e407882907fa226e44d845c98c348ac1fe4c5b8a0e20f441c88252456117444d83f898b349e42854c57978a0ff2628c62b25b13126012873e862b097418a823e988b00943a04c4385ce0b82620c42f081530fe23092770a1130f6315887a98670a84614c2590479309e0cd82050c01309628b8506984749dc2304c218036018a60fc83f0a0d306e286850898331d944084c0fa4c210ac252842f2462117221fc01b087e)) (q (ReplayFast.packedGroup 6 0x29de1808b8a8f831b4c31042378006001401d801d002e0b7c01f821f07c608141ee823719351efe10482050e8e000462b88110f6a11ec1ff80a9021e09c410c42df843e0f8c101820507ce081c97a8acf15fa2c4c13782df0472052c59e811f191a00e400042df840a080c57e821f07c608241ee80d5164e02cc67c823786020bbc599421f87c60824101820507ce081c6488157007e34ec0a5821f15fa2c4c137823901aa08dc593421f840e080c64881571a76052c01f83e304120f9c085821f17922e2c137823901aa2fd411bc0b319d9087e1f183dd060100ee54983e30412080c10283dd07ce0f54669803b046e29dc57e8ac916f232d408592f51716087c6614237996a001401d8237023a32ec10282090f7e298c66882070406052c18682df05ca1f7c4078a9319a604341ff47bf800a081c101803b046e047465d814b0006082405880391966320406b80d500ce08e4663861109a2335216fca9319a608146058cb526fe2d5428a8cd8846f00ec5498cd307c6082410283dd07ce0f5465a82371816298c9bd8ac91902006456e8000846f32d401d8a9319a60824102823714c62e0c0868cd105be4cbc3ef4237996a00ec5498cd307c60f741f383d517a22b245698cc70f824de49bd830d190208dc00c87bf15bb2b3c6614ad380762b2465a8a9319a60f8c10483dd07ce0f541038ad3190236cc0338cc325ea4dd411c937895a732d401d937b170602b416f8cd0959f48ac3da83ff021e085a16fc10b05bd2b261048207048600fc0338c80807708241018205040e293455d8ac90f822e0c5e88add15a608e40338acf190200ec1908cbb16e214bc2158cd50a6e3362409d3031025302e0028003040608141a88177033232fa5c1c7c1000a080c103830d029632ec97e8b8318154bf610182070252048c5644c0b800a081c101830d029632ec60587c11526334c9c08255043e320465a8157009a2b5c3ac811125f94e061038a9319a60f8c1ee83e707aa330c65a92f526fe2b940889226a5eb04340858b609817080c1038b79023e2b3a3e0c7c119692f46001820904064bd23e0c2070f822a4c66985fb17a218843698c0aa6ff17ec2934bd18f820824103806719022a4c2fd810d26fe00fc2938bd0a6ff17ec10485271541302e2968ce10a3a2b923e0ccc7000a080c1038cb50f820c340a58cbb062233423e0c2430006082410182071816293456487c125eb0a6c05980d519651f065498cd307c60f741f383d525ea320400c8cc30f8208dc308803119aa32ec9bec54908551f063e087bf101e1ed41ff8111042d4bd6013804d25ea08da605c2431526334c2fd83e307ba0f9c1ea810d02162d84661821f0a4e302a9bdc0371526334c1f18209040a0f9c1038a63157600e401f8b1326ea0a6c9bc830d047209bc663821f046e32d459987c1021e4cba9bcc207040a2aec1018afd000a052c59e811f19754dd6102820315fa0824531800326e92a4e002800307c60824101820507ce081c010801b003e32d46408a9314c62bf455d8157007e32ec589814b04de08e49bac0d526f62c9a549c01b003e3204549824326e92a4e00d801f190232d4010800500060f8c104820307ba0f9c103937902ae042c65d814b06022a4c5c58bc904de08e406a8bf526f702cc6595379803e00849bc53778eb21cf29bac01f00424dd49bb9379996a0f541f383e307ba330c103830119a20bbc56b5377996a0f8c10483dd021600fc1808a92a6eb32d41f183dd040e2b3c085830117914dce1a1833b047d00f63bd880f0e86045c01e83fea6e300741458226a6df162c285469d889210a214bc61d068e1a74182429385260f6c14b536d805e12ac59c536b80ca017c2b284fd06d94da616184eb0909225e19c856102c2225c076536787e20fcc27784d485130ce436642878b161422141c28905060daa140c281050e0daa9b2c50726c7494c1ff443b887610aa9b0c071098a11d29afc62f251d4d7631684cb08e90c6e18d8240a6b714dc28353598efa20429aac255003232741128a9b26a708fc1d9833b00a14d362898daaa6974bec37f86850e3d4d1e2e6836d0aca158c20753418042104423b92550ad6173c277836ca67f10a49308e058b9a381299ec47f07f94cee2ea9246a66f1c0c34c53318b0e30fa993d2c10e154bf640483fea5f31df408c52dd8032095496152db85520902935d26b00954b0e111838d04494ad62a4814ea50b0e14113526b8eba204292fc157009937e62c38df89c1b097c11e4e058aca0fa26fcc46124ee142a6f4c38903224b8a6f2c4491cf1378e1da81491baf17540fb4dd58bae19a26e4c2cf070e0daa6e1c51d07fd36f621286be9b731df44214db38412081c00c825500bd36ae6ca84009b4711ec2004d95a4a614226c8c6511adf0e4438d4d498baa07c26a0c4ed19ef158c657c5d306d932a623e845c98db01a407880170ed20294626c39325c5309e33080cd0cc5305e038862f08ed302635c928a97f70e6c19392ce84fb4ad413e40db81b603642ea8149076a01bc0f947ab892249aa3aac3950c9a1c723a9c575069a05ca39bc57502dd1cd638e862b25b21c7a399c17308ca14b2300c54924c1138e33a8660881319d4329425d84ba0c5c11f405180a235221f6c051184d0d86028836087d3014427143e580a210221efc0512585) (q (ReplayFast.packedGroup 6 0x2d2c1018ba103f21a2435486a7186a4cb42d6855b264d2b76101820511171cac0c74793877649045c3888b040e2b8c1028b4b04122a741018ba117f207e41ee83e7079a4b3c5018055269e2dec987879318562edc5e7803f0ce230d456e871f265a184c2d9846d04a630dc10784eb0c6a03bc5ee807705312ede1dd9241170e222c5db524184062e841028bbf8756063a5c3c20507762d2c1018ba107ba0dec1c18c07170e4cb25dbc20715c608145a58209153a07e41e68b7b0c3230aa5bdd34f00aa157c5b74add8d121a9499685b30e15222e1048a9d057e0b0c5e78615186d0eee5fc8209040607e4102931f111605dc1ba8a7d0776176c2f3855f0ac22eac5df83fb031e147c4238773057e0b0c5bd86171779211e10183350c322dea28fc8bf0e490fee1018205108d0eee101888b02ee2fe410283bb16f60fec0c742df866a0afc01f83cd05be015456e43fba63e0cd4104820302ee29f415f803f06ea07e4395839f05be1dcc1e681a7117e015407785dd0e490eee101888b02ee082453e931f17f207e410283dd0a3e0fec1dd832b06720cc45c98bbf171e18545de84eb031e1aec5dd85c10e4a22f4431938f170f1a9c38f43fb840608141fd8847873e063a1fdc88b02ee147c104820314fa2fe40fc820507ba0fec15a82c3170e2ef432d86170cba2eac5db818f269613a42e2871d0e4a4e3c43843fb911605dc28f8209040629f41ba931f03f2280c1e6878d00aa2dbc5d583fb0c322efa1fdc88b02ee080c1fd8b8f263e082453e81f90a3e0dd4501878d079a01545b78bab0c2e2ef42398773108e22c41ee92410e3e1a243558bb90b5a06fa1fdc1f9111605dc28f837514061e3498f810b07f6058a0dfc10d02c606fc290803918ad4906445837502ee2fe41018205271e2f04236870b0d1a18d43448b8f0f4e17f25b7c04109d22db60b18add834e03ba28fc2030e621cbc5de8615177d0fee101888b02ee25344a783dd07f61cb439a8bc087f7222c1018177263e082453e80390e8e204442180411756042c4a6894f06ea2fe42fd81f9040a17fc3b98a03079a211c3c6847302be06fc339851f17720fec2018deb093a18bc96c85248a3f06fc10482030bfe16b40c681b900ee223c25184a119ca0fd40388add0a3e348c29b850a85bf00fc15f82df02c5222e102888b16de08141ee871d0e3e24ac4948c509117080c1028b07073a4c7c9208b6d067215841028bf904061b3c44588b30e42063a920c701263e4bec5fc8e0f040a08245368203273a2dac31986350ce62c7c9208cb1008200fc5ab86191629490610485ff040e4c6430c844f2482017a98cc20907ba0f9c103806700c209a498c539d840a082453682070c2a184c58a939b80ce00fc65853998f9a14e64008538a72f08241018a7505862e8a9cac203040a2e940bc8b4e96a3080c1028b509573080c1028207157205e4563539380a6069c0af539196da05dc5df538f82ee16cc5e0531f840608141038acd02ee2b0292dc72f0672158498f86ce97f30f7436e871d0412080c0fc8205040e063c395938b27122e8454e8c3b16962b8c2e485b3271e0b0c15f82b5186e2f3c5fc86150c2e197461c8c2b1862158402084e9016a1f5492d874f034e03a29c7c20516960f7436e871d187616cc1c18203174217241d5872b03f24aa41018ba10b92081c5718209153a1cac0fc833506722f3c61c8615186e13ac30c8485185621f42af8862a71b1d3c39c538b8406081437286e118d14e2610182050dbe2d465a88ba6a70f124c00f931308ee4d841ef840ca623097c11f80650c420cfc39b513787ce0f74102820926213fb62149261085e14bc9b24fe39fc63fb428a9136979b11f45e68aac9fc7144c28b8fe2a70b112453853838b9a152a9c0c79702fd4dfe1a2856f02e54dee0a485d503e5028605081c2a6f30b4408245238a460db29bac49108ed4cbe19092daa60710ac2779260a5fb0e54163828ea5a71a1c31386fe9027204c211529388ee13b423c52638e821de43ee8d45823234ee0bd82e299b320ac2304cd3852625ea668c3ff198720349248c9e99771ab41a386b298e718bc6394c9f8a2a142264dc62d08f1103e1f7840e99231de43dc4c8d802e487a640c5871817142493186e897eb1eac2e7847697a310f430f4b8b841208141ee85ff07ce12740548b8b05212f2600280a497170824102801d01492e0e10182070a9205325bcc35105c52d56289936325a52716106811b0a6e0c8c2a5894b11fe047c4e24b3d8a2a36aa593c70310812c4e104820301ad2b96104820315bb131406b4ad7885e0182569c7030a3a0bdc34c4abb84924caa441c88305c500ee21a803a95431b4c3574a93904a116a53bc3e307ba0f9c1ea92931b4d298e6d38435192d29361f183dd07ce0f5466d851519a500ee1048205040e2a4c01d8a63149a346c086937f15411efe121862085bf1e34501421f8b920eac0ed403b8076346a073c3830e1500ee01d8a9301ce007410f423787ba0f541b2421f840e081455d83e307ba4dfc572811106022b5a073c03b002e007454980050006087c0738c9f0072055c6a2823705de372a11bc2070406052c1868b531b95039e00180050076007400b821f05be08dc08587bf040600ec00e83e307ba039c0588a7681cf00fc15f833501ce1dbc3c9823104a1) (ReplayFast.packedGroup 6 0x2f3c61b861516761a346fa8c068f4b06e45b78209153a080c5d081a9011a30dc3258c2d09ca01ec3d2874f01d602cc05a8bb68f4b082454e81a903722dbc0468c370c9630b403d820715c60f8c1ee87a526020c14603408d8b661cb41048a9d040e2b8c1018ba115ee06a431881f9040a02342758b3b24821ecc43e887f264601545d38bcf0c3230ac0c7855f0b921f520dcc21304122a741038ae3035219243268c37185a01ec2d88c1d0f4a06e4618810b180d30c61f183dd060930761048a9d09d60b0c0d4863117f34c8c337421395ee082454e820715c606a41e2837f035a0dec1c18bdd180e30ec3248c3717f200fc1098bcf0d121e9a5fcc209153a13ac0d4863117ef03bc02a887d0cdd084e5ee81a90c86301c1048a9d040e2b8c4ec89db007e00e45e7874304361eec109860f0d4235ea5edc205041229b45a58af703520aec1618b1f0c922daa34fc207040a2b0434f86a116ca2cdc0878d1c921f080c57b81a9121e2ef40bc8bc3927e24f45c84bbd921e06a4102891d923624745c8490f83522bdc101820502f605f4486890f17212ea610281a9125624a45c84b6b840608145b5817717792e9e01f833501de06b43b94b918c4a0ada59dcaf7167630e25b7caf7040608146344b6d873e1c925a3d23f0eee000259dc203040a4e42592caf70406081460e8b9102f22cea3a2c2f10e8a141a591c06d08ed2be633a861a95ef080c102819d1aa92bce31286750cc512be16184eb24ca12ba56ec675035122362658c9a895f0b0c33741b7895e06da41bc2c309d620da43ac62900da125423b41a9840608140ce81a91aa920662ff83f307de12723e6c209040e09a402f42f985f203ba3e3c26904451cd6369861a87771b4c30e43698672158497541d183a21b8c3708bc283a32ea45d041bf80d22c4a0d4c209040608145fc81a9037e05f40bd8a5503a22c2416184eb06d2063c1cf879286d306a415ec203040a12120e8c1a90406081424281a9037e05f40bd83bb06d2080c102890f121a074458683770b4a1cb41048a55040e2acc5fc81f910c61f3445787c70ffe1c2c15e8afd008210e41fa87351616185403392fb19611cd63448203040a17ec345852d16050af63448203040a243c48681d1161a082452a820715660f8c1ee86130c2e2c2c579868d007e0afc15e8bdb15f10eee1018207040a2acc2af856115fa184c5854369837e080c0d4817d02f60814487890d03a22c341bb872d041229541038ab317f207e42ee84df09d22c0457e865d0c26063c57b8b0b073e0ad419c8d0e837f06a45fc8209040607e410283dd15720eec49f8afb14ea24f456e81bf272a0ce41b485dd09d6137c5d18b9b0cba1cd40c78b8516a20ea415a83831a1d0da60d48ab9037e4e542b0833915ba080c10283bb15f6169c1048a7517f207e40c785bb10c617b445e88ad260a0da439283bd16de20645cb803f0c2e2dda40cd305115a2db21b4c3bb272e080c5d181a9157206fc9ca85610672081457d85a7127a082453a893f17f207449b48b5110fa21d41c18055261e223423686890d161a343198635173a2e245cc88190bf906fe56e8203077606a41028b2306d206fc242c5bb031d0da610183bb03522ae42ad855f173a2e5c1b48613272e080c5d18b23041229d430c8b77007e03bc02a848486d3080c1048a75040a2bec2ff807700f60da45cc4b238406082453a870789d613a45d18613172d06fe0d48203040a0eec57d85a7041229d455c81f910c61f2c2f688af0f8e49a495888ad260a06fc5d186150c262ddc5cb82bf066a2dba0dfc1a9040608141dd8afb0b4e082453a8ab917f20f742ff866b058606fc344871f16a211b43198635173217f43838b9d10322e24198930116de01dc1b48b969033080c1048a7507c60f7440c807701de00fc185821b16ed20661ee85ff07ce0a64251821b0806187a383c203041229d41028afb07ba0f9c086869110322e2403b8299041e086c5bb803f066a094a0dfc203041229d41028afb07ba039c5d3871f0d4a1a9c5ce8b8906620dec5b781be8777082410281a902f229843838b4d09d60b0c101818f077616f45fc87938e4a2c8c45d4707840608140c7872b077608240d4817914c2247448d85bd15722fe410381d10e4a2d4497d88b9117a22fc2d28e0f25721c1c9ca86150c264e6c58847078412081453081f90672158436688630e0e137c3b98b47056a1974592448590fa12121ddc20504062efa0d4c203040a0eec5d08bbf040a0eec5a582031742276c4ec81a9186e074499683830b66081c57187931872158419c8add04122a745fc81f9031e172439288bd117e218c3b984df056a2ede618865d17ed2e1e2e48b80911b223436641d187ba1cd20d4c20707762b8c3c98c390ac20ce456e82051696082454e8203174207e41ee83e7058613ac920805306f60dfc0d481ad180e2f749ab803f179e086c148405383a213ac1618791079a06ac0d78055269e014c0e3815e83a30b0c0e8408d8586158419c8383011a07460e881cf03960f3402a934f272502361c185b309d60b0c2b083390f2217b40e681c9115a014c0d3808c8f272b741dd820715c608145a58209153a080c5d08bf903f20f745c38793066a0cc45e78c070c2a30dc0c784eb0b922edc38f8619265a30ac2d9855f17d52ede1038ae3040a))))) (q (q (q (ReplayFast.packedGroup 6 0x8145a5820914da0b0c5b58213057e2c5415a8b2d078e080c583820715820f542b0827d02c2046c08f87d9167d09f6029808d17b62dbc102820914da0aec58f81a915ee2d2c1618b6b0c962d742d783c50c621e2c98783c90e19073e0e381cf26860582109c205041229b415f8b15040e2b04020861716ad0236101820500a62c1c1038ac1041229b45a5892912562bdc0d483e307ba023413e81c7079a0f0c1b9835306e22c7c59b864304262cec2b082df02c200fc58a821b06161a7c30742df840a014c13e8203160e2d2c57b818f05be073c1ce86fb0f110f36101820515ee014c046827d160e063c39582df039e071c5a5839d040e2b040fc83cd08e62cec1fd8d0e88e7158419c8c54879b0b7c102805304062c1c1048a6d04fa2bdc0e78b4b073a081c56081f9007e010458a8b570c322cec39783390eea22cc1e642df80a602341ee82de84fb023402983dd04fa0b7e36e8ba90e3509f610280531696081c560820914da09f401f8039162a1d0c3dd82df06e60dc458f8215166e086c6b642df840e08140298ac1011a0824536827d007e2c540208b570c322cec19c872f1696080c583839d03f2280c95c82df25a606a216fc207040a014c5608b1516ae186459d83390ac20f7438d86890d9909f6102820900a629b413e80ed0ed622cc02a8b4b04062c1c1ce820715822bdc16f8b3b112e072c1e6c725031d0b7e046820500a62d2c1018b07073a07e41fd8473079a0dc416f4473840a2bdc101888a87f7081c102805315820cc416fc213166d023613e820500a62d2c57b8203160e0e741048a6d16de02342ec85af0b5619cc5b282df031e4bec1fd847301da1bec3b54473840e0814560820914da010401c8b5718ae100c6f543fb80a608141018b07041229b405a8b6301662cb457b818f011a0b7c13e8b4b035218c432e8b8725fe2daa16fcb6f040a014c494892b03521c1431282b71b810236102805316962dbc1018af7011a0b7a1e4c203040a2bdc5b78053011a2d2a16fc20500a62d2c1bb8203160e0e7457b81a90c621c3445288b3031e1724392427d840a014c5a58203160e0e741038ac1041229b457b81a90c6207e42f485e309ca13ac3398b6b0c96191c5b78b2104fa1c344588773066a0ce458a827f8c2a2cea13ecaf704060814046c6e1031d014e57b805304fa09fc1fd808c84ff08241018af700a605dc53e81a9040a1cc43968b6b1782191c3248bb3015201ec63c427d8412080c57b805302ee29f41618b6b0352081415d85fd0c922dbc97d81d11b8d02361018af700a605dc1ba931f03f208141ee808d0bb6156c2b0855f17722cec5d58847031e1dcc28f86dd27161a9438d408d84062bdc0298177263e06a43188205011a0cac19c833117262cec5c7818f04262dbc9c7938b08da22bc13e85c10d762eea13ec20904062bdc029817714fa07e443184eb15ba2daa109c1a907ba1a9c0dcd2d30e350236104820315ee014c0bb8a7d06ea4c7c0d4863103f2081439c8773259e0f343e78803264622c49348b7b011a0b7c0dc8791271e16c43398647095e2daa0dccaf700a605dc1018375035218c42ec866f16d606e45b781d10e1906e6104820315ee014c0bb8a7d06ea4c7c0d48631040a192432385fd176601e413f818d25ea122a046c20904062bdc029817714fa0dd40d48631040a1394275867316d6192c2fe807904f9014e0d4805313b2276c5c84053840e2b8c1e48b3b0ac21cbc046821304122a741018ba115ee07e410281b9186e2efc02941b984062e8457b8205177e0f2459d872f011a11cc1098209153a06a431881f9040a06e43b987a511622f7403c8ce10152191c5b785b30e1d06e61038ae307922cec2b0872f08e6084c1048a9d04062e8457b81a90c6207e410282bb17ba06e43258b6f185a063c2d9870f09ca172496043c9811a11cc1098209153a081c5718af7035218c40fc9241079231fc2578c370c2a184c5e78067007e32b21e4c9d913b62e440d4408d88e6084c1048a9d040e2b8c1018ba115ee06a431881f9040a0f2419c83311676301c0c785c9011a1a9c3548b6f186a16cc2ad810d0e1e0344457807900f6218c5ee867309d6192c61b408d840e2b8c19c8b3b06562c9419a8bcf078e27644ed81a907ba18546048c370e3602345b74473840e2b8c4ec89db03520f7434487d118761c6c239832b06722c946048b3a88e71a241038ae30bf611cc0868529186911ce1048a9d174e2f7415d821315ee07e43d185e70bc20634239924107991e8e3448209153a2e9c5ee820715c62bdc2fd8203040a197c61587a30b6216b43398b9518691e8e1048a9d040e2b8c5d38bdd0cbe30ac03c82bb0426080c5d08af703f2063496287a308e600fc3c68bcf02be18640e48b3b0e5e0f323e8cbb716761a2c61a868d180e081c57183391592082454e8ba717ba01e415d868904262bdc0d486310bf60f8c1ee830b0a5a083c201827f18562dec3e84bb784122a745d38bdd0576023461b872d0426081c5718af703f2490430a8613179e30ac19a8b7b07992b261048a9d174e2f7415d808d186e01e41038ae3040a30b40548bb7167618543098ac9179d2ede1048a9d09ca2e9c5ee807905761a242fd83e307ba1a343458c07186a0c2c296820f07ea4aba5d3c68904122a741f183dd03722dbc3d282bf0586) (ReplayFast.packedGroup 6 0x4df241bc4490855207623e803111351ffe2c492368fef373c1ff47d980621d1a3e8c031015a1f323e7c22f05c11f3617893328f4b1fec3dc47a38b0e1e46642847d1a16202a3c6c0ad24711e2636b86be8edf1f7c2bc880f1b4611da3b5c52f25791cde29b88448e67166c01c472385e21c3e1ac858b249d1c362b484268e0f19f415646fb8bde166a372c47508f211ec2bc8daa8d47130c34e469f8e8e210c14345fd8af217f2339c4c30ce311d4337d33f08f1197e2618fec8c8700cc29b8c1e8bfb11ec23b45f384e202aa2f6c47b198117a641f85088bcf104c4e244af840212ba1b4c1ff06d1178e2b787328bc307ec5f545db8b6237721f6c06b07d902760ff809c82bb0e6c0ae45bd80321f322d2c1ff24b5147e036938689cb0dc45fd448b87de4d1a242d34108e911ce2af865e81a30e0c06841cf89da073a236c49117e90fee1058cd2879b005c2f943c98e5a1a8a029c56100a5039e2d980e6878f18a49ba43c58c4a138a1e1c6870d8d0dde2d9846c86170ed49bd40a18726028216fc07115c90af66d99354856b0d3439b42898ae648f213fc34902dd09f6279810084a70e5438e421387e24c320e8c6750c39073e277840c839b0f4c1f0832283730c8412041a9858e0ab20c7c01d0516088a0aec371064e1ce2046c2c9076608e4156406787c20f6c180405386721b3a01cc203040a2bdc0c7806715ee014c01c817b0406081c102817d15660ce42b0820914aa1cbc0d4863103f21b942dd839f011a2c342d283770e1a22bc45888630ee6139427582bb15fe2c2432585fc811b00e41cf80530b761b940338af702f6080c103820502fa2acc19c820914aa1cbc0d481f9011a168c57f86470c9a2c242fe82c306e6343a046c1a915ee014c01c817b02fa02341cf85bb0dca019c1018207040a2acc2b0872f03f21c8a046c2050412080c52a84e509d62bfc3238b088073014c57b808d02f2080c0d48bc3007103b62b08288811b08140d4891d007308140298af702ba05e455c81b90b4616842bd8b49007206a457b805302ba05e4102820914c202345a684eb0586019c55c83390ac218c407681c702c22fe43c74039840a2d141048a61008200e45a18c5708063782076c209040a298427582c301da015443e87b283730824102805315ee05740bc8a61011a2d342de80671572158439781a90c6207e441b408d840a014c57b815d02f216f40338ab90ac21cbc0d4820303f2073c0e68b11011a17b443188ad115e094c58b81d1168a191c0dc821316a1094e0e782050c620f8c1ee864916a220746fa8b3083a308241028a61057601f407780410c2e2d0a0dcc1cf0c620814325864716421c345a8408d80a62bdc0ae8179040a0824530806715720ce439781a9040613945a2864b162e0aec0c783ab011a06e20e6c1a915ee014c0bc81cf0412081453085bd00ce2ae419c85610e5e080c0fc81cd09ca2d143238b5103a2084e36f818e83a305e4102820914c207e455c85bd039e07342728b450c8e2d443258b21007e0afc31881b90e1a0724455878d02c1073e10285a50b462d443238b44839b00fc15f81cf0bda22b407641b984120814530863103f2178c2728b450c96191c5908b510ee622c4386415d8406082453a8af7035208140dc9397057617f43258b9909ca05720dcc0530406081457d85a7041229d40338af715720ce439781a90c6207e40c7808d02ba139427584df17322e8c5cd864b0c8e19742fe8b51170a0dfc38683a91b35057657b8053040608140c7808d0b762bec2d380671572158439781a90c6207e41ee8863115e11b40dc8b50811b0f7436e871b2711019e0298af7035218c4104820303f20814103806702f2169c0bd8a75158e2e9404686190c2a2e5c3838ba30abe1cc43d9887d090a218a046c05315ee019c0bc820302f62ddc4878af700a6019c0bd8207040605e4563820914ea00fc15f8ba5127e24f40d48631040a1c1c04680ef00f201ec2fe8b990c9a19143078b510d721adc34381d1173e05446a8408d8406082453a85fb0e0e081c563803f057e1dbc02a878d0ffe21f4338866f173a2e8c3098b970abe2b7a033c05315ee06a43188209040a084c5de808d04fa2ae4530815d00ce13ac2748b4d0c262d0a033c209040a2984588803f057e019c076415d841208145308b11007e0afc19a820315f60f8c31881f907ba071c0e68675169a1cc43d984af10fa21fc9a787c902ba094c10782f506162cc2033c209040a2984588803f057e080c57d85bd0bf607e4103876f00aa22b43ff887d0cde2d343098067168631dc2af84390bda0fd42d0852d169109f60298af70352080c102817d04fa09fc33a8b0884ff080c1028af700a605f41048a55035218c43d988731166063c3728b6c811b2bdc0298213035218c4046861904fe082410181f9040a2ae45308afb169a2d0c2de8731058613ac3d9855f008221f402a87f710c603b421c85a30b4202c4633427f80a62bdc0d486310412080c0fc8205040e05f452a8ab316122bf439882c309d61ecc2af804110fa4c8c02a87f701da10dc21c802f0e8e204413e87d50b4631c213ec053057a2bda109c203040a4e540be8b0a811b08140468615169d02360298af7040608140be86151615014e57b8209040a014c5a58a6d011a0afc1618b1516d609fc029808d15ee)) (q (ReplayFast.packedGroup 6 0x4f249be52538a16494c1fe53cb86a20b929d3c00b274d4f2611f828902a14f1e0168746a78b145499953c386222d4a9e0c31118e91ef628e82f30f7a32129dfc50d07fd300e3678c03086d126624c836ca76f0bdc28e8b9aa45b055c9db8c44973711fc5cd4b9d995248b46424443973a110c1b653bd8e921f8456153bb8a3a402a9dcc157022d4ede3bc8116a76b11ec1fe53b38e8630b29d8c52f275f130c93044bd899e12f41b653ad8a86133c93052738af249ca9d5c3fd085e22a29d4c5691739353e23e8d4ea74f363c33953a5885e29c2097c12f05c131c663882e4a74737bc61653a187a60a42091c2f30245308e611923a953f162454f539f8b121d1c54fc84310562a7a9cec5892737308c64f4123822e048c1705397834a04629cac36d2727150c2669260a723165423b538f8a264cfa9c5d1cb2713145406d53878a2a4cfa043c279010d4d5628a9354a6f7210c63385fd193d021e24181a7010e10029bac27125e54da6005866ea6c311f41fc4c6188fa3182212c425106d4d6619787a0a6ab319499940db89a23fb202dc76d09a20aa496d88b501b6016c214534b830604b417253478f32060a749ca71004a11247494c61953a29c4410842f18c12c1e448840110221df43f08b06a6870ecc156529d838e4a7256ccad91cf94d0608d931e8cdf0b7c337533f8e8e4cce421881116d537be28a8b6c8bb7229c6f785daa65b002c407924b265310042fe8508a63f05d4084531980161db415492db09a20c2c06e531786b246a289bc0050016130c33984750bfe44dc251530d8a5e4bda980c48326014c16222853d08554c0613c888ea5ff14f4223466fa6c2131433752f58bee1274636522f8b1248ba975c5170a114b8623e8b96a5ab11f491e4cd989562ff466c50dba102041c86d50d7876207ca83ed07d020e435a6e1c5131b852df629b8b7ca15f42d4083905c962f17dc58b5059a0b2041c85752d3a0b6041c85952cf820e423a962c61120c94b0663f8fba997332e47dc52af8a6e212a87ad0f5020e426a93cc1fd03fe044a932c05324c74d440b0525ba572014a920d24b14f93f4e28a86429f7f3f4c0838fbea47b162493c923b8a264ca25cdcb9b247d4786408882b08fa117420b83fca1f3097c45a4c19820e42fa043cc19010d428e851810721f13f567e081071fa9415e2eb81f29f8709e49124fb785c20c448ae4e0f890609e40434df585ee47826f5c51326b5378617b8b469bbb421c08390e09b9f120c6334dc78a2a370e4878d7988361d1a210c7770fad106e210841b26c9342e16a827c964b14545924cd38a2a144c8214cc1a4760b8a65cc1071f9532c61778ef290ff145c9ad47c985e229f2128c2510f9221fa657c2f105de403a648d15f04f23c1263fc1071f9931e628a890e98ef497405e4c71830631a63cd87de98ab15ac2b783cc989b0bc40178c3b8e8629f261cc59508f130de177821698630cec1804c2d85de29f2615c02f0e85307629b8c0980664bda603c0f100bd301607880a297fb00bc3a34bfb8e06316a5fcc51318cd2fd628a8c6697d7097c5de4be59f6e041c7e44bdd9f8a041c7ec4b258a26403a203cb2521590dd61ba84069117222c2114bdb8a824af25e7cfd7020e3f0a5e1c155022d2c96083905681bf00a4592404b800a002c1248bfd01be012a530c51314c12f06030805f085e090c9954b3b967618fa5dfc53725ed2ef6190823e977714541778bb497530bdc28b8ba897730bcc08b4bb78016118c0c980d697671f844514bab8e8e498c4218508939f273c6b44ba9822e32446b44ba7886a370a5d2c0330a6e22b2536c4350a2629b25d1c4350a2a29b653683fe973b03c40028b9c974316242f44b9f88461d1c40b4b9d879a09fe13f806297374d642004b9982d6017a5cbc51d18cd2e56165836a81bf09c406f80a69727144c28a9030971f11ec6d54b898a2e190a0b5c16b02de15cc0314b858ac6149a5bdd2e301452dde1b592d50bf6152a5b7c5cf0b39290e5219260884b1a7412f823d047e1aec2124b6d901e492c5b5ccb907fd2d8e297883696bb11f444d4b5785a60b640534b5188f22d3e2e6859a969b001422480649697081410480a2969331745694b4580661d0a5a1c38506052cfe2c4927a964f161c5934b3b8ff21eda3e7c7e10f9d2cde21a8b6096634b840554b2d8c223dca056c0ad05c52c9621a8c56964300cc23e87fe963f0a9c1204b17893a02aa58ac3ad06d52c4612f823e961b029462680a6888f111c2154b0b87124b8a584c479252632ba583c2e1024e045a57ec5f70a59096e12d823e95f720441ff4af7876e19a256acc051712048456a4ae5825a049c5624ae3814a0e4c05346238596040a212c4250c4508ee186823a95bf085c558d3170f710a365588810850b0a34142836a95bb1fec34b4ad982d6055c56c4ac98e921f8453a4ac78b1229c4284842f26c5280e642847d1022280c5da4ac385e229d2501c7e114052ae65618698953b162422f4a7d8f761f7c53aca03042d29b6406924926b5298617885070e8a20e43da922b043218e42004a03848635e417049c587361e8248ec25f00c9243e42188110a0e10641ff48b1886a0ffa457c6c90d2d22b63a38843109522962c48460912f0554026488b894a2f9423c487d90221fda439c7e10e8e08d41704847885e) (q (ReplayFast.packedGroup 6 0x46c22aac0e518ea2e742aa918c9833149c7d84ab1956230da2aacb9d23562e742aa8d4f08fa1f3c0728f0918320bbc3f08fb69e1311f407287cf05de2b2460cc81127563e5a5cec5550f9e4f149d484a51832134428a8b9d18ca3e7a60cc7cf0a2a039417793ff160e11ec241847d278a201e177800500161df43a487e10232086417081a504e20c440558f088aab15549ef47f59832419a2aac7cf0a2a15549b090da8aab03943e782ef0a2a104c9e2877d0e921f8408b821905c20b8c7b38277073611f49fd925306ba22442db87f50aaa201c29d53ff81ca4e8c3e7412b8256060a3e7c7cf20053d0626292608f9f1f3c8054dff8af237fa79fcf3f020e3d0298cc1071fb51f3e98c87cea7a3111436d861a98eb083c9e8487d80620c4463a47cf8022004c307868301ca21f4807851305e22984297842b085e0ffc5b087cf10214ff601685ec90fb0044009860f0d061a1c07293fd27f621f49ff851305e21c0c996888518b54ffe00880130c1e1a0c807487d9ff240e4289887ca7fb411c289887d200144de1fa863101ca083c89b53fb8b0e494a9fbc2e71f6121f607282f114c22b24297887ca7eb0b9c56453478056071c9a38740a6334c649f8c62d20114c6692985870c564042929c47d24a6129422d8821104e48ac92483fd1956142a929c42924c210bc2979252908f134445a86670c2e10a23decd670ce5039642387bd0cbe211c0729318a7a30fd431891378c5a44da072c0e5108d36f636986c081cb03946de4297a6a6095c1ee829704490396009801104ae08fc261862d01ca4982423d3f127ea211a71dce39020e38ea63ed065020e42ea423c7bd108e4fc49fb847d18fa4fec9e88cb8a7f71ef442393f118c24fde9fa915a9ecf41cc08390cc98fb18c4002800b07ea3d9c9fb8b8b08fa046c7b48c7d1c7d4fe618693caa7ef18c4002800b07ea2e2c7b38ff8a6ab36cc12a4f679ece4d52654c51519514d569aa93f58c624fce002800b07ea2e2a9aad3a909a24d547c353f18f7a4fc49f98fe718c22f929f9c7bd0a2a4d8488d53f19fbe1ef428a936127df4ea426893551ee94fae855810720a94f8e83181072171330e556858719854f863418fb0908f08a46de8846a5a7130c9694dbd801636f29eed26d275b0774384c709117d4ea628a8fec9ebf422408390e29b7b130c316867307aa0f9c16f82ad0cd12f36261862d24c2183c3438b50908f1ef46de88471ebe3efc23e8bcd020e180426893ef1e812f366de88470f7a2f347af8fbf08fa3da49f48e389ebf3d7c7b3c47d27a13d7e28a93c51fda3d7c08384d1278e3d9a7afc4d1278e3d7a423c7bd18c2211c8044fb18da61ac2423c5151fda1e440ba93c502124f1c9ed8fb1050e20e4915884707fd3ec62688fb0a74f08d43a34dbd8f7a00c45ae8dbca6e70b9c08b4dbda01236f48c5933f86224bfe9e287e115d936f628a8fed235e196600980110d06183c32c87350da636f2221d3ad25fe110a98cc45727c54b4e5a89260979b2f347ef51818d0643d636986be979b43d45e64ca985e62c1a5e6cca90f7a14548c08fed094a2f3496951818f7a00c466f911a995332a487ac00b0ce617b416f802d19d932a63de85150f223fb4268933f1ee91ef665487bd000a43d47fd8d2d26a543d63de8fe89ed309a454dc44915362d326aec58d08bd31d61ac8c748f7b002c9b98ca90f7a4f849d384c30ce6095c9308d47028f051c11f47bda6e632a431883f50f7a001400590af1716357408390668f7b05d40848005195218c4009801100160fd47b493a908fa4fac5c587bd230231448c183590b1a117c64588270f321f740c0811105c53da60ba8ca9228644346078b5d2632051c7bb823f0046097c7404ca99952002c26186730bda1a740138ca699534dcc9ee90f508fa4fbc65484d10d3a4fa47b453ef805a226a9eed3dd005a05d408493d50c0213447d753eb9ba24d4c8b35373a6e64fb49f553a78c5a4e9a9f6c00b0ce617b416f802b1a0117b600584c30c5a10a42f68474a7d700149f593a908fa18c4002800b07ea2e2c44d802b004a3e249f38e8ea7d700c49eecb5d23554f3e369822704a7094c3574d5d9aba4d4c85f53a99bfa4d4c8bc537382364f848a1847d11364f3c9ee802500b63a0296ec83708924ea2944c44926212a6e15a862084ab4b749448255153608fc11282c707664dcc1b553e9804e226a9f3c4d10d394d4e64e8257044a4d4c111533785e64cda9f2c18302520b92028d37300a12e2e12b8b8aa7c7002c68986731fcd4f860058d770ce5497e012925ea7bf433c08390749ed339bc0838e5e99533da40838f608ccf134415486669717089411192c3047e08f49b982c7052a0ecc5c5828097c72f8c65453a9a7520f329eed05d006244329e7d05d00563dda9e4d3c903724f3c30085d7248d19ce3168672981f11f460753db8022004c93853d588fa4f529ecc35922454f5e38086aea7ab05d460785490211425e84b810721d94f4e179913e8f2316243c853d18a2a0fe29e7c6012792034c0dc53cd8a921db299fc02d267d4be61219065169a092472b47bd85e6147423e87bd190a322c408817b25f106ae28e82f305c61f7c3eb877b101e00f43f7923f022e04641ff84010d2e06ac2af84e12799197e28a865ea79b0ce40b0848710061e3a9e4c3210a92) (ReplayFast.packedGroup 6 0x161c3fa85fd00563a0c02d8f78986b4f6c02584b518b634dc61a8cd10236004c0088b911ed23a3499f8eca99a3004c0088b9102363da46684d399b72141a61ac04b186a12d269bc29718b5343664e82570cb60eea14bc01300224c2c0028675052d334e656935299a314549e286710efa1f843a381231da5316e25a804b27e6316a63fc42105c1316e07293a918934f143a384d116d530fe0728e911da23b240188a42986b1454002815718223114121877926e60892608c025188a000492487570a0e32ac92f4bcf88fe226a25ac4b520152f36002935296d700c40158f8a90e700c49e0473386b246ea2f6c02518921d0497b87970fba4d2a260c5890bf912d6399804b096a17b49b484c08bdb17b400880130c1e1a0c08d800516d600c443986710a26393c9448ffe8ce330fc7f644e389a2138a25ad3050096004400987330c1e1a0c0128bcd00161d1c99985131a6612d43384bcd8096009439985ed0022004c307868316d7290c3a390390a264cca2f6d3050022004c30786830d0e046c69b90470a263fb425a903b26660fe43a3847f0056009477a8f5525ba3942260c00b0bd912d625a84c106d92a4623f83f88bdb17b4339802b19c9290e2c387f58e8e1fd2439ce49084a3fe23fad2f710562a42399c62501ca40322fec02525ee31242978a428357144c5b5404b8e6617f49be86011a72041c02581ab002600443fa860f0d0e1a0c43984c307ea14ac61a4afb8a3a4832439c42f2306410490b82ef0a3a2d8412484491d991fd639985fd0c02129402581ab01ca4f6c3fa8d0d06b2402c17782e30fbe20a437c862524151fd631292148e6717f49be842f1a72041c02581ab01ca004c0088fd50fea0bbc43982b721f614745b08249089239ba2fed075009706ac00980110e66183c3438683179e012c300937d1a7217f43918be5201d17f62178f670bfa4da457d93c5278e3e722fec20f060e0fd429581750b3e31fc1778515278a30443be87e11a89012e5e781750022004c399860f0d0606ac00585fd18b62f34391909f14e210bc2248e63004e4fa4000847b08fe1d5c3da804b1df5316e00880130e66183c343907a8bfb2f3c00880130e66183c3418687035617f439190789093212429d47238a261c8a2fec00b20d642a428982f11592210c408923b0a1210042fe90a0979f004400987330c1e1a0c34381ab179e041c9be8d39085e316c66992c119a2434a669c42f2202144c1788b61049211247394c5b9f96430c66890c4979f2f3c11492c105de14549e2877d0e92045c61b815525f12f7617793c50e921f8461b82e1045a1d1a5e7ccd3179e352c7dc8bdd0a260bc49968ac90fbe221442182e318b61b8c2844cd3979e334c6a5c2ef278a2b248324cd39f723efc5ee85870a260bc49208508979f41ac9d18fc68e6706ac5e786010c5a399c3994be585de14543874bcf81ca189483b47338c4a03945e782ef278a1d243f08ac9186e0b841179069020e43020d5c0e507ea004c0088be5020e1ccc669860f0d0e1a0c29590cf236e0d6461a8457201606ac8da4c358b3e0d64184900b235646d42c6851d1869343631491b299a703943998625236521ce31290a28e672f949be842f0c02129439980130022398430786870d06130c4394afba08e3d5428993c715f5334628a82f3278a0ffc3f0880d05c649243fd8c9f0dc6316a439c3f50a56041c072859f19a221cc66983590b16343428a8c9f0e1e20f417382f30f2e209492886f91e724dc48a24d0d8b160d6468690390a260c2461a4d0d9a1a403a669cc7f273a46c263fd03b1a1a411a439c10710e631fc71d90cc90e73f6c88082f310e64f12668ccd319a23cfc143870f107a20946a586f905e6484279fd2131a1a4862668d0f721fe33445e74e618c5a2f949ed937d0c02041c7308e678c4a0394252900d273a46b2730c625085e039487f8bcf21ee38ee28a8cd18b0e33426a5d0450df240da5f2cbe520e9351e00980110d0e4a2a5f2d31f17c932e60138ba098474e946864be5a7b61ccc00980111972183c3418be50cbe4da49fe8f3e97cb351c5f293c520aa3da468b8e5697cb2f947df8bdd1ed2161c2898c231c75351e8318f691f8e399468b93c499734f6c39980130022180c98580e50016417c8538d4b179e3da47308cb90ce6427265cc5150b0e308e2848d1710851cce9ed87331a8e32e48ae860101ca130c25280130022399c30786831845399e25286031846399c28a939d22fa0d642c5870f0da6302c17393d69ccf004c008930b1ff932e66a3860126fa1294083873327b61fd465c90c50892399c86d90bd098a3d8c0119386a1b7161c9cd4d478e664192686c51326c648ea399cd39263e34321b3c3d507ba0d9c3994d39820e4f22686c0051a1a42bc6a393529a1b4f6c69c865f1a1934e669c92529aa3354489b4d0d9a1a436a929c00526a6415289bc00526a6418a86dc00526a62f9269cc3d507ba081410185f51a720d942cb819c9ecf12942618c229e1316248be4c23984614549ce917d22f631d6179870e984740047fc8fff0b16308a61fc587094a30fa59dc2491ce5155659d821481cb44dc2aa80e5231515569ea855497c713449e38f9e973b0c8408440e5a26e03923e7c81110562f8a072c0e50aaa1f3c0ba81090a92303c1778013002246ac28a870f24e2)))) (q (q (ReplayFast.packedGroup 6 0x93c09d903306220bac3419208824b04ec12790330a2a0bbc1749177185a1dec92581170a0e04943a1424f849e121c162813b00aa371c86c810720fd14ce0fe81ff0229121e243824f00aa001429a8487049e0b1402a853318f114d69f58535020e35543089353217514d6308844388864192299c61100b631f2243c24f00aa04ec20dd0cb020e41c2127c2c50a2a190c12742a58ac61b0a120c31d054a0902127c24f058a145409d841b0f46398220dc6252349093e16285150c86093c09d9188849f0b14127841b0a2a2e8c29b889126b620e43bb87b524560ffc21784870236004c00880050a6614d415b858126aa334a2c0d3111d0914d60098011056e4582299c51526b620e491583ff0862210c3f087ef0eee20ec29b82f305d61a6434b82e3022e1b8c37087050b4a047c20b85ca890f11ec002800b05de30dc10c81170232090c138807f02aa069405580651c2d106e308824f858a015420d824f0836004c00882b70a2a04ec00283f50a56121c17982eb061a456411f825702360c1c12e825f15b1121e8ba8e3b227d093e28a813b05de2c1c2438ac9185a210c408824f0ef6327c28383ff0232045c2c385810a66138409385da890f04ec8ac441b862204ec009801105d60c4e15b91a685d71454179889f19522bb429a87df0fae1dec40787ef0232045c1ff86970b6213842d242e980620c446a242c580aa4b048018e630a6e0b14301800500160fd43088ff10c4a18b480690091716161c7ef829d0a161434592884327ea3ec2162c0552582398c80182e9002600440028fdf056e0b1480782eb1fe10ba602a92c11cc6004c008860f0d060b147f882e9201d0bae9aa8a6d192e4d4a174cdeb277a210a162c6111cc50a766ca8c8481d337ec5e64055853a180c02a80e90026004416291b10b12184466c91631f3a4c2c99791bb164241ea162c62d053b015407490110a2a0b1414e91b0858b0154808851501d2002c42d84cb1f3a00bc6d1429d88362e82127c8111086002c99440e980aa04ec8d4405581d20154640858b1cce400c8368c9f10862ff49978f8e81d30154640858b053a18447f94055a6820b14074822906b232042c58055049e0b14074801300223f7c68682b6849f4d0416280e904520d64640858b00aa32048078513049e0a1a162c0e90e462f9480782c50b160d645f286830022004c15b88a327e10b165f28723201e004c0088b9120190a7628a8c9f049f35e442140e99d1e3a34640934106b2162c7f880558a2a327c387883b107a20e442182e905d61e5c44e922b0fc22ff492886eb05ca0e941ac858b18161cb41ff84010626106c21a84310b5e1fb43f587e70fd22e8402a88310f8a1f4c45c80e9090e093c14e926d0c7218cc2ef82c50ee93a3e7468be51fe13a363088c809d0718a415b4e678b163072640cc811cc704ec8034e618c5a4682724c6830da61ab271dcdf726a5228e451850d0f21228e3698fb10d5a0b9c3808ac911461ba2640c13b190238ec28a91a10f22469271dc5150b16327c41c922b080211ec0ba800b0c5a38ea640c58b193e04ec41c922b0a2a1004724847b0c4a19d48c491a10c9e0d643808c809c9314542c58c9f107248ac200847b02ea002c3148e3b90b611dc716c5cf0b35379633a864e9bbb18b415b4dd384d2063a6dcc5892361368e5fe937a99a3162c8ff46fb8df6149a5f1c7110c9d2cc643a849505162cc49b84407a4b2141a09dc13b0096400c9d493c509a231947c742978b0e327a09dcdb90096374c14b93a9278a130c268840717c63e7c8b28747004604ec7554407a75212949ce93c50e924ea425285150c4a19d41fc8da308f6334432993751bb90a5e6e9804b052e101c5f1d3a9278a130c5f14407852e374c28a804b1c5a101c5d080271bca29c2716c04b1ba64ea49e284d1278e197c68b8e2c852f36e40259115052e45526e9c04b200536e602580e51b72002c6e9867323a936e6072901b08ae4ea425291d520364214083939d21bd368e9ce90db1ebd352e33a861e9a8b0bbc5a9413b800a04ec9444d379b461952223c53f088d199e33a866699a3004c0088c628277097c09d883698c7189c96c4c5ba6323f1a624c513277a4cca61ad29b24a1216e28a847508f211ec2bc885a969b1c44359485b90b6327a54dc02502ae04ca32fcf69106e09a409dc13b1699138e01387f4896b166401c44439a7e494a02dc2ef1591012e025805b27da12d432f805b8096046c25a805b09c6110c8a182ef186a45e418882e10fae1ed461b824304922a6c763444389c6016c02584b5186a44741778c4902361d0c6318a3b006200ac23f8e8f1b1e3c2c2218f8898931f7c7db4c198d06306261ac05b186a138c02584b5223a30b43a1802b0bfa3e5a61fc031278530d6072805b2365138e02d84e3100e45740258311096a046c0098011172246d45768f690fbe28ec74f480781ca46ca3c0c78105c1138e14b93f280b712d40258c3500b6138c9f7851505de4f14583877d0e9211ec08c821900fe201a608c2ef05c21f849e244e380b630d425a804b27464fba02dcc3527b612d4025805b1822189428a9387006200ac27186711f1930469d185fd0a2a4e1c01586711ef917f631284e280b7016c2fe80e5187e312434e45fd80b6009428a80e5148630448c2824922a1016e07293a322a2) (ReplayFast.packedGroup 6 0x3f423e6c2ef200d04ce30590f4813b1bec9b2885d0f0e1f84270813305c20cc4177809c8f2f01541f980150c0e1fac3cb87430fbe1d1c30387eb0c161e7688c91590f9a1bec61f91a70a1a4fda3cbc03122b11af628a8fd08cdf0fc490f42138d0a189c10945ed870e0d8a260c7110de912f621793b486ab18bc26186730cd20f541f382ac853b2e94019853725ee162c8d840e981d20a743698683168a190c3ef850d1f620b9c19bcb5505c10a760748b250c8504be1f9820d0c5e4b62095ccef0ce5048e036867281d303a4091820d02561a1c3378589023604bc19b829d06a70fc462843378da6009451d88ad17421f7c297850d0d86310c7d8429d86a60cdc760412f8b1211f4917829d0ffe209c28687dd24923ec442582e7025d0cde369825f047a08fc1dd825d061a0c741668337257a1c4c5bb4353841a1a1c94587110012392419b850d061a2c3c11f825f19464d4c73e40e9824604ac33780e90982083434383f1251610941a992d51d410d4e6308ece81d3048c095866f06aa0d4c07484bd25aa44fc15e8ec2897b44f415e8ec081d30d541068687251600240744355804a17b21a9c1230cde3a6c12f823f061a469c976923a866f39243f3850d05ce4932091c12b0cde048c1a98337260a2b1c2868e490e223184012803116d6364c74884bd0d390cde08d866f0256048c1a98025005600c4369833722123e14745826900320894664862105ce114c7fb816f0a2a2e6c02f80f11e0d0d4e369876b11590cde091812b0cde00c46738791161e45ca091c12b0cde0d4c0918c2307e21a1c35e8747105648bc89091b90253082c94541238b121e74289923b05e22e8441e88391086493c42087970eee1ed491587ef0fc20d5410b821908021a5c09182e1066e0ae423f8129103e05fa3ced39f0d7b00c474943538cde0d4c8d3851325aa48ec5d0883900620094915910922e63a2c200826908fe063c78343538b121af4289923b05e22e8441c924f187e00943da87ef06aa0d4c6c38d8b042e086434b833705721e8235ed175006217b65c98ba0825719bc09585ed14e22a7c2248747004a3a922f6c58906b22a7c3ce8b06825719bc2f686bd0b121f6409587e90a1a145445190328fd32ecc5d080250fd91f662c4851324762e8441e8843004a1e5c3f087e90fd91af62c487d90d7a144c91d8ba1107a210c01887970fc21fa48bb45ed8cde162459885ed025630b428688a3235130b65d991a88bdb1c8c8d4412ba4120d642f68ec304be08fc186884505ca1f7c3cd812b0e852cc659886bd0fb31a0c2c487d90a1a3ec41738c3f22ee228e1ac88a28fb32ecc3ec4b318a261c8c3eccba1006245da35ed20910fa45d2337c6bd0cde2cc41f88be50fb1302e63793948fb31f649e2900897fb09a400c822497cb083493847d98fb2456a5e6c00926a52cc635e866f23412c3e3138b3090b71b4c95e476f8dae4af2337c76f0c5e0fcc3438175251e084c42d866f0a1a2c3a337c62f0cde4ccc63287d91efd216e3178bcd001a082c261867310b6344a5e6c62f0cde00345e685150a2634cc3394bcda6661f846328bcd0f9a3dfa337c00d0cdd2f363ec91608edf18bc1f9817502361dbc36992d9001a4af458785632706152c2638c9a961f1a1c36986c1061a4af42978fb11c920b9c1c882e125062c3c6ff87de96631b4c34387110fce0b9c5aa8ad985c222243ef8271101e34da3b7c62f07e61a1c947820b001a469c28991a7223218bc178876f06a21bfc37b85790e0221023b7c2f1249e1dbc91c46fb9086204499446bd8d7a46c40ba83f30c5a1bec15b800d25a646a237dd1a90df6144c8de46fb82ea18b456c842d108631947ce442d8986142428385790a5e10b464d46bd86b2162c35e86fb16622ece369868306b20a1c42187e105ca2d5618686c0966314344514aa1838e253a37dc6fb16622a845a6c5150a2640e2550c359050e2a8442187e105ca0c3496d8f9496630d64598851322f60c4442282e50a5e1f7c41b8a3b1d952cc61ac858b050e2a8442187e105ca0c448bd8f8709a21db4214852f085e2d52590c42f26c91bee8fe85130e1e0bcc81546bd86b2162c0ba83f50d7a0fcc31682b70612276437d88a28d7b18b459084c31662084c21492610d7a08fc30b86609663130c34e81750c5a2b645988513169a0c448b04b4d8986341c4224b3186b20a1c550884324921f841728311188a38a2590cb9306b2162c143883d10861e5c583c7e127ca1d1a56cc071098a2d447a04aa186b2162c94e48a38d063ec472482e70e020b8c5d986e8906308343f8c3f326911fb68a082bd1d891fae038866e8fd30d649f247e78d062a823e9c71125311f166e390168bb700140058b308b9718448aa45a58c22440a2c0d241193d05460aa81508a6b0864162c7010589121e42188110a264ca2162c2710ca909563428b4c849f18bc9c8413b8c5e30e202ac013002249c402a412584da0d3a074cda72232095474d405580aa093c074813b024a121c9f180050c220b146a881071ac64d4a1aec7f106b9121e09d8055049e03a40928c5b0a2a3d7c308890f00b60b168358107218904968798107213103a6074824f027647447e9901e81d303a47e9824f202103a609d824f206614540098011024a4504074917700620b14307930b0c5a481c69791fe858b)) (q (ReplayFast.packedGroup 6 0x457419b85171fe10cde1068d7f0a020cdc0038a6122ae1fac2088e0522aa457429791610416440c30586070a0e1d1450b88430e021f8491c83510dc61bf48b147eb841a457453091570a0214bc19b850d0806141c3f588388fdf144c9b2450184160c1c10685011476455a280c20d22aa082c881916105e214048ae83071fe2145c4d247d786b2458a280c337080608348b0860b0fd61f5c28087ed861a1b1a3f5c50d041a082c881916122aa0bc430387b50fde086434c82710e0219548af8639060e2682280c20d22aa082c5e39102866f0834105910322c24554178860b000e1fac4cf87f91d120cdc2159159086a455c965850d0d8e1afc18686c915d50cde3f58501041a4554105910322c20bc46bf8007066e456421485d30f4a455c54f87ed13492a7e1068d7f0a020cdc8ac8cf708510cde106820b22061fe4744915522c20bc43f5899f000e10d419b91568ff31fac106850122aa082c881916105e235fc003800d0c0e29848ab840d0ff21e942e985d50b9a10a44d1847922b2456c2558f7f0cc2035c33a921c8ff3001c1068a6122ae4b2c28687eb0a02082c881916122aa0bc46bf8011085626a48ac88a322ba14dc83287f9061a0b843eb87b50fde1a5c3648621048630dc7f84a61841a1fac51dd1550416440c8b082f1147626941fa852a8be708642f98f049477083440f49c5868622be1a38620866f103423d83369147267c4d1841513511fe60a781530ade175c1b647a5a59619fe2b1836c8a6b001c106800d0c0e11ec206915708ea1fe2280c007041a0034303853508f614043d2861b081a13c433f915708ea457c3fcc47d22b51e96280820d22c2082c881915505e210bc27d844b0c3a455c12187ed16c1140629a847b041a082c881916122aa0bc400686070d92140427784fb089611d48ab915b08fa457c329864f04e21c0410c86958f4a1a52280c6d90a6a11ec003820d001a181c20691570ff211d48ad847d08fe457c782867f0ca6187c28082d101f24b1a3fcc20d0416440c003853508f610348ab86c922c2455417884f10c3e090c3f58217133e1ee41fb8adc8a6b08348b085350db2181c33d87f909da19823fcc20d22aa082c881916105e2181c4d089fb06060e341c8865312f627fc31a915e8a6b0834105910322aa0bc433d861b0c3a10bc2258243185e455a146c4411a3e186a13bc337041a35fc303820b0da609dc28693e10a6a0a341b684ef09f6114430e866506860b24137428d841a09dc28693e105ce1b4c19b842f22aa182c226856522ae1b0c1fe830d051914d6305820d0c0e1afc36085d30a8e0cec31d4277866e106429a82768c7719a41d983228a6b112c22786d3041a182c1058ff10a6a4f84724839106020cec3604535841a3a246bf860b0806148c4d0937f0d7e23e42a3815720c909de20c820d0da60cdc21784131afa36048aa820b2206182c8ab8401176a4c24405881104860ae43fc877d0fc218740e8866b0cf6457c31d82770e021ab42b58455006e3fc408b82e305c20cac4e24419841a4554105841722050cde10691550416440c19b841785de3fc219bc20d082e1b4c310824322aa082c881860b066d105e3e88535041a35fc8aa820b2206001c8b082f11146455c20687eb133e105c20c89a31a8226a23f5c20b060d1e9e0cc85d1034114d610691550416440c00392cb22ae14d43f587d122c2279c1788419134a1e9c451c401176a203412187fb115e18823d3c20d22c2001c965915722aa082c881847b0f4e457c530915c8f4f181c33a861f0f4e194a29ac20d000e4b2c8ab8d7f001a456421584290a5e174c8ae853522c2228c33984bb22b611f48af867527a20db2451c20d000e4b2c8ab915d085614bc4488ff08a6b08348aa820b22060bc4303851314c24ccc42e874522be1d2423d8534903f45843f6c51322b91fae106820b2206455430593e10da60b9c3108243066f085c3dc87dd066d1f4610680070a1a4b2c8ab915d0f7b14547f84797892610323a8c20d002910b628993ba862749d43a8409d8c2218b404e820b06220fcc216831305d6401a216c0310f2e144c41f842c8f2f00c4074809d0986082c1f9860f0f7a01cc3cb47bd8d06434a04ec6110c5a1f4404e80310f7a44623e8c62d013a1f44003803107e60c4c3dec0030f790276114861101391f669828c0a895f1cc425745e18e5617823cec20d056d1a8e1f9935e88db4b3c87340d18e5a0342127c62908d9065600d8194827701cc127412b80e604ea04ec09d004a1a8c095862d07e603a43de800d00e61d1c99985130f391ef6261879788f211d42bc847b0f2d1e7615b90b68d470274351812a8e1b15cc3864797a5ee315c297842f084d1a8e316831104922b7c17883f301d21a8c0068073056e434a351c31104922b7c1778d1b0ce504ae1f9805501d2027409580150c1618b40128a3b0e8e1f7c3ce412b80e6432a04ec09d00e603a486586a31cd1027604e812b0f7a4422095c09d0fb2446204ec79707e6015400a809d27621f641f98055002a181c095802b24e64bda3ecd3b10fb11fa61738c3e8fb300c443992f706a215e401c8672813b181c04e8f8500561d1c67386fa813b181c01887d1013a14bc3a386fb0a2a04cc818409d862200c40748055013a1454188803110e61cf497b8351254615e409a81c50346) (q (ReplayFast.packedGroup 6 0x8241018c4a94c7310c5e08a6298970aa406a4a638bfe0fd42fd84550c3e090c531932a8de30fb42fa8203040a16642cb86f103310fb62fd85f504060f742ff83d500720fb41b14c43841a0fc400a80550096374255dc5ff07ea115c24f809f093a192c322828b08f60f5455d81a90cca12946b683e307ce310c137845d104248ac91983fc957717fc1fa8457093e0244104820301ae11ec2ff83f508ae127424f828b013e09c42688d6d18860f8c1ee83e707aa325c6c18a631575310e1388bc0987309c46ba8bc11aea30e41068c4307e2005402a8dfc988b0d8c01c4c43994a0fd42fd85ff08aa37b421a932b0486187a5e0c209040e2f0261ccca51aea0f8c1f3826f1b1a48cc55d4c31a49620a46b947e38fc61b3a617c349011130b623f8c8a98471ddc9dc4c0b85aa041210dc21b0d652ece035806d0b3907c61da814f03e12e962e2872b05864aa23fec40d0a4d1e4e3c990eb19a247ea3c9c5eb240a163487645eb8b12161c87945df87e64c822c8c7cb09671ff42c843cb882a12ca1dfc5eb07960efc2ef8792972b4a343924b93841a0c8a47ac8f311ea00525bcc2cf051d25261d98b9491570b4414747e59292251c00a42fb91561f9417d493f927a24fc00a4b6b87120d8a32bc0950cad2d5627c80970941196e27f865a96630e3c1804b21805a1d0a58ad38110792c3e28692ca960f365c5878b071a320bbc5fe8d6a960f0c345838d96961f365c18682e7160f346463f927895d70e3c0e14add914e35aa563c33f158d2b6619d8b14959f145c63a431b854e0c6a563c56926892a7e69d850894c32984549ca930b12162c8f94a93a3ee16348f74a61a1d2439c2c390e4935f26bc85c90b50b0e42ca4d7d29f0b1a162c8a148a78042089242fc85f230642fc2c6917890bf217c2c585872179217e78490c4903f044406847eda4fe04d23e8c81f22d645b428b8ff48d57035482b80d88d530dc419787748cb70b6408045f38eae0924567804c8a6b0ecc166836a8897196c64e4419834a066220bc6530c9e0cde1ca871a84ef18ac37a40758c0e083419b84170af217cc28687ed0896455c03a86ab04ee129427684f10c9e457c25b915b190a11f4549880a84ef0cdc2f980750d561aa4106820b22061fb42fb85f11afe45543058a6104ee1b0c42f83e9061a3fc43e888a684ef08345639159066e17cc03a86ab0d52082c881844b22ae143420c91550c16181c53086c3061a2b648af853504ed01d6106844b0be6106454f8ac722b201d45c288a280eb083454f8ac722b210644d1844b22ae1fb42fb85f11afe003430383e909f613f423a89a1135e23348ad847d08fe12ac03a4ac7841a112c8ab87ed0be6143498184290a5e2c848ae4a9f8fda0cdc27784f10e6929862258b850be5112e19b87ed000e112c20684f70e691fb62f9850d0832105c2bc820d1afe45543058a3b22ba142442187e10fda0b8251dc5630b9a0db22f9c417041a35fc2f98a3b0b9a0db420b8579147614bc106915d0a1620e43da8419066e082c8818a61042e090c3e04a61882e15e451d852f041a4574285883924561ed420c8d7f0416440c0068607085e3814277844b09f611d48ab8a6122b62abc8af4a618432085c13882430ca6381430f4a3b8c1643d419b49f5861a4cd23f5c4ef0f7b13c430d43fb93fe0fec31a89fa8be70cdc305820b0be61ab4358839106020cec361860b066e17cc358820b0d5a0e441808565138917ce36a83368a0311fc22f4417841a3fc410691550416440c305860705de1fac8b184170ef61f7c5bc86fe882f0834105910322aa0bbc3de850d0232140466083370f7a0834105910322aa0bbc0d284170be61aac10c87d1841a082c8818007001a181c13880ab0caa32422f9c20d0fd6458c105910322aa0bbc51d800d0c0e105c23b915b066e182c00386af13421c448af84810be514060d287d100220834006835102f614023f5c20d001a181c20b847722b61f442c3915c8fa31ef4286820d22aa082c8818ff105de1fac8b1915d0a12493c41c93390fa11fae19b87bd041a082c88191551fe20bbc4d5850d0c0e34c41a8924f22b91ef651d820d001a181c20b847722b60cdc305800708221ab48ab915d0f7a11f48af871122c6161c3f547bd841a001c20b841122ae45743de89f494771b4c19b416982ce05a4519c621142f186c16b92c6882f0cdc305841721e91b9e2c386e690bf1abc361838f18611fe619186c68fd71ef450b47d1841a4554008800d06a20d64280c1a12175105e10691550416440c20b820d22aa14048ae852f066e0044003800d0c0e1f448ab92cb1fe21434283883910861ddc3f0811905c606941a881a121760d640bd91631a6226aa3e8c20d08f614048ae852f0fa22172371c6a90c411406297847b041a1404286840322ae100440692490a0e4572280c20d001a181c6bf83e508f2456c297833722aa182c8ae85010d661bd417391630b0e142c51a8a3310861b846254501841a00343038d7f07ca11e48ad84f50aca0db42ea852f08f60044380850122c6161c285885f107a42ec44e81a306a21ba2280c20d22aa00343038d7f07ca11e48ad84f50aca0db42ea852f08f60cdc10591030c16004438886ff09420d4442f90bb0336025c7f880d705de3dfc171936d0fba1d048ac802b0a8a419219bc20d22c2) (ReplayFast.packedGroup 6 0x11ac0e587d31b81072e6d78dbb170600ac66f8a8918ae1294255842f085237c20e4c209040e2b4403c8a4e82b30824101820502b22bfc03c8a7882b30824101820500fe01f452a408f811e2dfc5d9846b0a5a1f4c2358b8300021d7c3a3882b040607e4102820718f636bc68d8dbb08fe069c6e78b1915fe020c55e85190a36117415d827b0396072426f81588a5b11ac5bf808f0c8a17ec2968209040a34a47008a81034e147458e8a688c8b1d1c415817507ba0f545998500896b2e5c703429988fe319a047cb83006235fc0478bc11706009464b80030412081c25a408f970600ac012803300622ecc6778cfb190e33f46d98ced0532023c68282131a1219146728cb28c8b002c0018644811f2e0c0158025190e081c104800300be090c0188cef1b6633b40198cfb19fa023c5bf4299970600ac0188cef004a321c6d98ced006633ec5d983dd07ce081c5458cb308fe339c10982991a0a09e4568811d14e5339e6d98ced1a1233969db8ce4811f09e404787ce99c300940158c8697c32bd46594b7f841208145658ccc96b316349a34af580e24d72539c209040608145bf8af500f629ca552c209040a2a945f0807916b1334e1028207156a01ec5684cd1970600c40198d88988b00ac0e38d4c98871d1c2434c39894a48d2189c3130e7d2ece5d98c391b3d2a9e5538dca988314346204bd780222c025d6c017175a2a2a5e4c00d000e2d2a004c00f00122d2a580c203040a01cc580819a963b01f458e4bad843a2d2a5c6c01d01212e0e0588d3e96cb10bc2074b3788d64afa59ac84300521d1a594c2ef1aed2c0e9bb8046954f01546e84a8b8412081400b80a49033006c227881894d71d043cc925094b729ac545807f154d1ad61048203040a296c35a8b0317ae01e45944b03816602dc5d64b018b2a2eca01dc5fb0bfe104c01d4091841208145a58091014902c60588d988077115401d4ae188f6315a322c209040a02a4052806d0c892b6e177923e959711ac0544ab787ba0f54039836295630bbc5584a9589221032449c249244d21ee2898b368cb30d9c351846681c74bdc3a185790fbe4f2c01c40b181c6041c05840e386ce038c058c203040e052c19080b10c2235fa071c011160102c6058887b01c6196430040e390f6041c6db8055002202c40718dd890f72e0c6d340e390f60d9a058cdb70bf614a40588d231706001402a80e31a4102c6058810711260bcc5c18df69127041c6db82090406081410388931bee052c0a6830d0a5e0b843ef924b0a0e142c28a85791bce066c0ca8bc9195a2da46844893820e080c103814b11260532058c3dd07c60c142fd85291b6e08241018ab71ab235841798517152a2e341ee83d508ce0d8c16f803919d215e405885e8956f17ec2948db704060f741ea8207156e0bcc6fb8adb02160444565817706c62b8256dc2f305de35ec2fd852907ba0f5456d8b03166715e46224b03840a080c581820914d217d45b285090b32210c16f87470162342256dc5fb0a5214546f3843d081d2ade1ee83e3060a17ec2948209040a081c59a85150a2e379c6fb8195195a2b6c55b8a5d008210f45994adb8bea08241018205040e04340d38ac519c205e404d859915b52cd61018205166a2e340bc8177249d2f2616f806f08cd2ece1b38203040a0f741ea8c6106ca01cc0cc487b90f618bc23343678bea0d9a5c5c43d26f92c063518bc894ef29dc105846b0bf60f8c101820507ba3184938800907de004c113852708ce066c0cc83050dde3922544c48116712a067008d29172e377a53bc20b001e49c46304a5b8412080c53b8a8914b601fc53980b91501296e1048203040a296c05c8a549513080c102807d016a01ec57a4a7794ce01ec5804a6784120814544807f14cd11ae2358a7717162f046548bb29717310c2fa85ff09aa29dc235820b19522ecc630927124de00241f7867517153326343812899531a1c6304c9d994a055c6944c8b88b24bda5d9c00f04162eca63ac1d105292ece307800f0bea0f741f38c750c560a545d98236990300e4595c57925ed2c061018205165602cc5804a77988629da63ac6252599310e1f88c610c561a1c6214c618bea0f741ea83650b2e00e262dc2090406134406b44678bea0f741ea846698874b342354bc98bea0f741ea810708cd11ae1ee83e7051e11ac3228209040a002c5e4464588d60f9c1ee828f0412081432280a500d60fb62fa859907d91916003800907ce0f7414780030c8a0a4256bc26f0c3d223e00380090c1d1916378930a8b7b17d42ce8236896b097c02f446b843a0f9c1ee828f0522126c6cf446786c612d213bc68704ed08761fa8203040a0f742ff83d50122127c10e846308ce00e461c8a62843b16f4048827108f60824101821d0016035c67a8ccd111e325a10ec46b07ce0f74048828f043a16f42ff83f5093e0fcc14a864b0c8a17ec966861f0c3a115435b926088d717fc1fa8091093e0fcc1f383dd051e082c1ea80150bbe11ac6224a6383360d8a2dec09107ce0f742de828e903308241038060813f2b5c62b409194c602441458819013e310a11bc2370071310e1058015187301546db4abb87ba0f54234862f06ca00e2531c091013e298c23d83dd07ce0a4424a864b1871298e1fa827108f617fc22b849d093e0a2c325809f01222aec5318d6c9783)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152c2bc812701520a5414787ab094a04740ca8bb1160a01ec53d411d801249542178209040e04740ca815914a106565c185371b6d05661028207157e01ec574411d970604845cf40a980122e0c0ac811d01c20d9c09084650c8900ee5c185f5041207e410285ff07ce0f5423584d502b20b7c35a81d503a602d415680a9023e0474654803b032a2a1c52c8a8509b216c435d8a8d0e9a1cbc2b088710e4d065608e8159170602a408f820903f208140ca8a6515320dfc11c86bb14fe2aa4555833505721cbc96f419587c608240fc820507ba01fc52f82390d76295c537874d06020cd415c872f0e4e297445f83790ee504765c1815901520484104820514b5038e09a8469001208241038413032a049c2de8db7199a15e409d846b02b22e0c64b80e10152048408f80e28153082410381c9023a02a22dec13519e904ee10e813b046d11a60048b830412081c019865887db2e0c0128031001208241038cd1032a324a09ac21d00de080c102813503360044233823686cf072403e8cd285bf08145528a6700fa01ec58d41358bea2bd42bc8127082608740378bc1016217ec1f183d518c2152c19183c2825b2e0c6968157194d049e09a82df06ce1d1c6e6884300120b7c1b38d23024e04b417382ef1ae211ac430412d85be04d41b3812d1a4637c428b8df717061a0c1f1820307ba081c5a98ae500760c02096c2df06ce0fb2093c2df06ce37c4284850d05be04d41b38b831be2049c00483ef07c6080c1ee82071a46145c6fb85bd16a630fc0968ae51b122b34180879d08d2219a2dec2df06ce08746f885171bee1a0c004850d024e081410382e702220bbc3598ac11ae21654430875510cd049e16f813506ce2e0c0938dcd1be21d1c5a988430a12043c69143ed8a1237c21b3c0090a5e2fa209ac21d001208241038135032a16f41f642df85be04d416f92f71be10b7e1b3800904120b7c103819507da4bdc6db4667a5ee374232cc02b07da065467d4645a5ee329a1b3c3671b4e36bc1038009041206541f68747105611842528c0100110d9e10e800917060824101820700de19146d38195193a035c25283668c8b08740378b830c8a2f046688d8916e20c446e64645843a16f60378c5a826b002440c81348a5b006c3f8451b8956117225ac4c31801119e004845587de49c21b3cb83192e009491a4355892218a4327427b8b0e117a10ec46701620f8c1ea821d06460d9c00483ef01620f8c1ee83e707aa49c41e1800d16ee0b7c1aa421d841a196209acb8300660094651408f904604d201dc00904160fbc307862d14ed0026047803b17ae002204fc6750ca1023e04f80091576023a04fc21d1706002404f8d9f00aa37c40198d2d07e6023c23d82b7096908760048b010075072e68a879d1a65027e004803b00e6023c1018205013e066c2318429085e002416f808f0406081401d80730336118c34e83ed15c2367a04fcd9f00962a9a01dc09f0076002404783dd07aa0d8c21484630071027e004808f00760b7c6cf847b085e11241f68c5681233284098403b8012023c6cf821d08f62e0c2ff8091094601dc0368bad1696027c019803b18ce322428a8ca6813f367c047847b1706348c651802518ce14546f840919b4e027c04841bf80321f1a04fc08f170600cc6cf847b0412081c32c8007013d02462ff85fb08aa0f8c1f38659258e352a004cd9f012209ec2ff808f093e11ec5c180090a3a2e5c200802507da202c65287a9037d0026004808f1b3e024423d8d111a5248f46964091812200262ff808f093e01ac24e81cb0de2367c10e800917924c2a048c5ff011e127424f85bd0c4e367c10e80091792024496c85ff011e127c13d8d9f00ee11ec5c18e01195a009401d889b1bed02462ff808f093e16f413d8d9f08f6024403483ed0a3638046b087ff1c0d146e2ff808f093a189c6cf821d093e00245e492d887db33845c1427b8bfe023c24f8d9f175a01ac00583ec839708241028005166d047603f8a4881530824102820703922ad403e8a44811f367c5d98b8307ba0f54047813b015204740e58363007215e462281a7170634740748d2c83972ecc047813b1706047401583e307ba0f9c1ea8d430e8e210c0e58d110a2a141a0e5cb830a5e14dc9d78d58823b2ecc047813b17060f8c1ee83e707aa047467482df182e35642bc8c1d1a8504760478b83039601c408e8d008397023c0e58af51a01072e0478bb30c5e11d4261808f1706072c29b8af519f5072e0478bb30c5e11dc2bc8b831812369a08ec0e919f102a65d9808f01522f845c183e307ba0f9c1ea8c65108604742bc8cdb193e32d208ec62f00722adc23b40a9811e2ecc3178209040a0f741f380a900da2c8c0488b8d000e0a445d9808f0c5e0fcc30786ed1bc9023e1048205011e072c08e8acb197d04760e585fb0bea0f8c1048203040a0f742ff83e707aa11ac0548cd7196a336c2938a4d00aa047466e827b0e8e210c4088c790a12141c1ff8cd50af214bc217819b105a109a13dc209040a02a45c18031006600ac6638cd50cce32ca08ecb830406081c23e8cdf15ce04745d741cb839611fc6d741cb811e2e0c0e5846b0392056408e8121023e1d1c4158d5500de09ec071c0e31b3109ee58984a508ba37f20acc15914e50726102820703922af20e5cd1b17062ecc67a802b172e) (ReplayFast.packedGroup 6 0x14bc0a944e58846140c230437185de477428a91c686b70dc416e84e50fe60d6a1b0c38506c12c062e784ed02690bee348818b02220bea3a8c5d307b9073e00d883717e61a742b185d3039e04d2152c56d0549108630891a4824f124c57a40c585c210849dc408b847a0fbc227801b17e61194093806309f21d44062808b16012d2e1e783db05590396072866e966f119c42f4b338042218411182e704864ee492f850d16c92cae0d1819b0712070a311c0cd0c452ca6164826f07a20ab258ec0651a4a103a58dc6d906321b0a58cc7bb042d2aee0cd8abb03412c4e2ca8c7287970b5c19e812c85f3063403c82f882530a54094828e858318ac331425189b60f2a021c2c100860942584c5c901724f72367c5bb074a1c945f786ce960b0e8c2e381dc96030b2c0804aff85de0bcc85b4af18c9e4bf43294ae986b21e32573c56502692b961c5812c95c313a42af80410662042c9ab4ad98026175c2e9814c9443187c30d82c9069604b24d9c9b3134e1a3451049b38d221a2c4d94ad58aae0fdc9594ad1889a4b2a2f1c6a50bc52b36002840c959717049724ac18dae04d255fc4150a7515662ac8332957b140c2db93988383171c0e04171869a15d40b84abb876207da071c4f901c51da600b80690ed20e4c05243cb8b7e0f2a55bd119234a09e47894ab58ad204d2555c385075e04b2004c021047a08fc453822307660022554c7ab078e04e454a4aa78c5a072e24981ca954b182c3634a998ae213bc09a4a73950204d24b9c97314e6230252eca5d11e12a362a19260843f22f43d8821e951719ec30f4a898c0e19ec3324a878c0e19ec3304a8589de2a06278861e94ff13fc3304a7b8c0e198253cc6130cc129de020896094e7010c47b4a6f86b23a92534c96512c210544b44973807e011446941b186f606c22adc55b0abe279a1bac95b133e245c4d2804506e925664ac821112e5299e48f8927082a248a532c10f0216249252fc5d30cd12976474822b11d90dd6477837513391c260ec87090e491a3e2e185c914610cce34783330d99296e105830094b300440068309075e147a52bc6070cd12956383866094a3111409a4a4f8c2201d2526c2c90559292e21584290ba612ec09a4a49a522086251dc4ed014d2796088810f11c9278e27980a4932f28f4511868f136925260088007001a27640bc893e923b15cc1a48a16911b0b3c96341f183e207d2438c38b06c920b6896914f05e63faa3a6c20b0e99208e7f19135229614747f447d9800e00341058293070e1f6240cc51720051f6605282d105211f4e8c3919f06b24322216c42d2332145c80247c7964a46723d4cfd905de43823d2d03905de475a3c9c20b070e0a3a3aac64b052519261ca820b0c921d3616982908e731ce41778df48e73406c17890428de3407c17890468963136422c84b08ddb11249be46c5870e068235ad343132d19fe6dc91b68ce743342c390ce8ccf471423f91d48cb3082c598464590061ce22ffc6110f2517ee4ef89dd0d16275202ec05d258d17d603c807b12f5179e303820b0526193c169828e80cf082c03345bd8762355a29ac3db07c20c1224cc49924c1148e0ef814c8a3f066c1c483648933173c981813489170c842a4842b047e18643624485872e4b8a235c4691cf23a141798e3c88d311a475882f71c8511a617882ef1c9d119e3438af087db174c20684ed07b90fa61f88017041606fc134865f263a0f9e224806287cb12ac6fc43e389de13ec937405193c627943074009801201421efc00912910f7600487a487ab002433f436d801214d21b5c00916110d9e0048a3a86c3002456c42df80121f62142c00917990a0e0048498850300249a941238012048a127c0090ce508de0048284843b002429142098012147a103c009050108160048282840700249b541f9801238120eac0091b91074e004848a8397002424241c980120d820cac00907d1056600483e4827300241ef413580120db2096c00906d504ae289927a824f2c4448e8139067e349208ec0711119038e04c93788153008411192550c96187a04dc071049d00ee00b92d68073053419f8172801308740048205041200e404d806b003e11ac0514039843a00e4004803b0bfe01cc250800d07de1894654860e807300ec2ff80390942038c1a880a90c4e00241f78b831b3221cc9778d7e81c7049c5c18db70a6e00cc64040a998c200e65c18127006602a41a880390af2038c6db40a9970602a408e8d8f10e6374208ec127170600cc2fd85f507c6080c1ea82070a6e179c233811c81630fbc3ce40a9824e02a4058800907de0f741ea812b06c902c610e8b83024e00cc666803b0412080c1028207007206642bc8bb701c63404653812d01c2292a054c0b10bea104c2fd854b170600cc1f1820307ba0f541038db3060204d411b83650af22b5407180a9165234b209ac00907de04ae31792ee824f0824101812707da312c2344127824e00ec2ff812b026a128209dc62725dd04d610e8203040a15e43a187df001206741a883ef17063184313846b1b3221cc17182e710c204d41779239039504d600483ef25de359a095c1270af208dc6d3821d098604aa08ecb2b046d038e5df8b8281532e0c6e885370ccd00ee09a8cf5199a038c09a8469043a002405885fb0bea0824101820507ba0f9c01d80730276)) (q (ReplayFast.packedGroup 6 0x251c2f08a268267001c217840d257a1b64303860b0dee1bd436383ad0bce00445c9814d0aea1b7409986a7025a0d841b789310c2a19ec26281350b6a14944a483d70aea149427085b10ea600dc58384391036123439587d4891b082c4b88a27131612344dc49498aae15445094931841a0b0493782ad0b9e22de25f81348d4f19f430f82c90581179e2f683870322179c11b87d881cf28044ff83ab170e22dc45e930f0f62039c0ec892102ea2daa219c42f0856082c2198551156e260a2d8c5af0b6224c2262c9431402258c4d0897b03f61a3c1d5832f057213120bdc94902f605dc4a640d183fa034451189f1141e27fc3538a40922b0ebc37b485795ba3e2212ac5d10762065c0fa421b8e221a14356821b04aa2c0c1c6834710ad1e0e49989150f06248a24fc5f7093d1c862e493ad0e411b6e2e48532843719d4342871116060fbc1f986270c9e1b6c10d818f0c3e13d424f46db8e221a1435686db1606095438886270c9e2c5414183c50b9e051a58ac627071a0a3c16386629613173409a4b038c4e1c4404f4add9ec63e047ac80e91f052b562e792a4959715d415a81530ba204d242bc85706012ae6029856126a2057a435ce4910d61cd240bcab905c513963a3881710561394487431d863a0c5c0964ac7802e19ba54ac491152a15ac208443f887e0bcc1788ee2958b2a6421542878b1630d41434ab3989e4bca2edc06d003a082c2ed8014954f11f409546ab80d203c43554a8f974e4c1c6b44a4785a60eea054c269089e02a2522c0290e85024621e809092b31c44328408584f212040424937876e375a453d14b05e644aa433c8671f8a424428a90a490cf219c7e0851d211d226645c88010a75219e28b85131f790df61be8be706f2304a1bec38106fa2f62431c5ef254d0f263488111079116ae43188670b5616b45af486790c62d6c2d98c4690c716a42d785b116cd21861af86f690b30fc41f980cb09a92116064933a900717fc42f47f78402218a3f8c5cf0cd10c0e1c883028f8f191c24e47958f0626323c2c959042224dc4c5897d0f070e9c584475b821604344d246a789b61cac2e28220807f0acc01f8d5e8a6713842d48ad4898b1cac68742218b52155c3ea8803044110b621687c72369130680c901d0a26404a25ccfe9207e0bc480c448d8422208a21fcf0119623c9221dc72b1595109e377871c86070d1c3538302881f15942b38af8880f17c42fb854a85f313dc09a423f8c2201d43074209891a04d20dec02d1c5505fe36987350c420b5c13741478d0a189c26041319cae00ac715409b813601c410e84b90f55038e23e923108bd033e15d82f881831c0492487dd0c561a1c13b86f70af20d4442c8508812310ac1f68428800736d40018da5148a34643fb8d9d012202046b540bd85ce229a048c091047e07fc0fe830d1b2e0bbc63f81128123090c0ff80031b4a1fdc6ce82010116325401480470eb61de493c82ef1b2d02060108280809301b455340038fee367421e80031a7a07fc10081fb010232540128049085610a429784a502621e0c3bf92750eae011c121823f047a2b1c14d86230182291c0698cf2809335f40018d3d0102325401287f71b3a07fc10081fb0092103c6b58249008e1d6c3c280908093020464a80031a7a3284286802503fe07ec02440818fee073c6ce4049880e04c2001c7f71b3a073c6cb8d190fee36740ff81fd04023254001875b0ef249e429982e705de14346b588a7081e219c43082890142038a001c0031a321fdc6ce81ff040210f405e80470486020402487791afa49e412482e715b902f600181071aa6008c679842b085214bc26280bd1b5902060018243009235f401387408093051c21540038fee36745f487f71b3a073c297843b0fee36740bf81490102354c05e8dad019e0124001824e819f07fc0fe860711ca08240de408182fe052468c8c9503be33cc040843f192a008c0ff8201019e1cf46658759109a011c1248d6a82ff3464297843b0fee36741f781ff03fa07ec55988e702960c340bf84271102332c0678cf30f3e00846b58d9705de2cc4562442783f607fc4738d191aa6365c3fb8d9d113e21146df8c3d1b8905fe0ff81fb06760cf45628d97114e0bbc6b54049992a1fdc6ce83ef002a012429780bd1b5a1fc467980cf00da332a067cc950fee36740fd889916c902f60fe81fb0b122c5442540498fee36741f7801502a602f4665804919e6033c930404983fe08040fd802316ca1cf42528759084e10bc02440bd83fa08040fd806900da33cc6d680230b1205fc3ca925d151e02f221fc7f71b3a0fbc0ff820100ea35f43cf823f19e6090c0118b0288771fdc6ce843f0a92054c583833f087605ca21fc7f7087e3672040c7f71b3a006c010801f192a35ac6658023010110fe09f8be881031fdc6ce81ff03fa080439e873f00021d643b08777010249e429982110a1a011c21f8c948c4713cc3114a458c2235f23fbcd190fee3694522877d18f11fde5d98d190a2a29143bc880d0fed2ece2978d190a2a34e4522c5150a65038e0718a44976318ac9378669059a4d0a5d7c5cd0b392eb6105927096830fcc5a0426384c6088a5c6c26302592e0e2c5858d23552dfe8d291a12346432c8d392d523292dde2fb92ac8117097c0454b718ba2166a5b2c02301c231dc39e47f3838a) (q (ReplayFast.packedGroup 6 0x1bf610081ff11811bbe38988608d4f003430382a319d516862d08abc8cdb1a3c3ad88ee80bb19b402e860b041a181c2e886a70dea0ec41c5836303c61fe2354c973118e29dc47443c991de23f447283c9121118d648288eb0c6a24222ecc5d912c51a9e30586070ba21bfa347c9e514ca23f2336c6d92579195636c86208c7315ac31046378c6e13c454346378bce01722fac60b0c0e075416786f7072a04b2275c20b079e4e8203fc4eb00fe25ea0c3c60b0c0e06240c386fe8bcf083430386630cc212fc1db84ef055a0b2430f45e386722ae22f0cf0d0c223cca2eec91312ea042c47545d992d618dc4ab407f89d601fc48944eb8bb201e427545d9918601f449045c5919e0b7446845258c16181c0c4852489d701fc46a4433886613aa03fc5f500fe23222e1c8c9008223aa2c7c20d04160b5402b826e8a73182c58d4525830e1bf2275c9850c66262224cc2c7059e2a14544435b87360d6a24bc30f2719123625885a317d903d625f800d0c0e036427f8664816f12fc00682a301ea036205ac0b5127202dc46240b5817202d44654439801a035427980dc8807181c27684f10c9d0efe16582ac873b247431043858c4213ec30e435d86ba1dd217dc2fb05de0bc481842fba7a63f920fec4970819065621585710931039e324866281a30bbc805405d8c160044003800d0dba1b1c95e86d900ba0344073894b12aa17043958195128e153c0fe86ef127e0e7c39288bd0dae173c58081351286135c27985a90fee23120fec54f12aa170430586070dba1bfc4a6838b075a0d8c2d08503172605d42c7811b0a7221520cac05d257a1a94088c56d0a51039e068805d257a1b6430586c700221b7407383b31726046c0a6857503fa065408885cf160204d425b82fb144e16640ba843885f700440a686d90bc5044630586c7257a1b6402e80d101ce00441d98b93029a15d40fe81950236181c36e86ff07160d8c0ba8439022107f61d98b930236182c30386dd09ae04d42e786ff07160d8c1ef836d02ea10e451c84eb11c5065630586c7257a1b6407383b31726046c0fd805d0c0e1b740ca86ff07160d8c1b68175087228c451a8a390a9e16843988abc832b004430592bd0d8e1b6407383b3172605342ba811b0d1e07ec068805d0dba1bbc2e78b01026a13c425b859902ea10e42468a3113c228e42d4854f073a1cc46c240e781a24af402e86d90c161b1c0088607032a0f3c1ed838b17261bfc0a685cf0aea039c09a419580ba4af416086d302ef19d438f4111944e1a9429440d1a57a017436c860b0d8e181c06886ff071619a41b6926e81a3182c363860701a20ecc33440d180ba1bbc10592bd06061b6430586c7041a1b745c9811b01a204443478177070a00341058a11137224cc4b8839724de19241b6899901ba1e1405c8f6e82ef044402e92bd0c161b1c36e819512660e5c0bb41958d1e182c36386d91726046c1d58b81117622f499187b103ba02bc0468783072e04b41e582af05aa1b4c38f86310cda237c05a8a0a8223082c95e805d06061b6430586c70022001c00686dd127e252c4aa890d12760e7c2e083970e4a04b44598111126a05de1e5926e82230abc395839f0d5208041df88c505b22542068c0110c161b1c95e86d91726053408d805d0dde1b74068820d001a1d4c02c811081a30344518895513c228444f985c3073a05dc20a855103b214ec40087ac81a30bec0fe80d113a206544a041fd9296275c0cac177087103460088007001a1544068893f128a0e7c20a88990e4903462a88439170205dc45c89d310022afa02ed2bd0db2182c36380110c0e1b7437b86f5075a2e4c08d814d0aea0344580805d06c2065417d840303fa27c45178953141e154420a88991701100e486892705f6299c48f8b810aa222621b0c19116d50bee2ec82fa83fb0174303860b0dea4af400886c70db21bdc1d68b93029a15d40688b010dba16cc0ca81fd05f717742e085c506c227a20fed2bd0c0e182c37b86f50d8e0eb400886d9172605342ba80d1160206542d981fd00ba1cac08d820d0dba0bec1c2c3ab170222f43d881dd015e2ec217dc94b128a16c44a041959602184c937405d8c0e182c37a92bd00221b1c36c86f7075a2e4c0a6857501a22c0408d8a3112aa290450885c303f61cb40ca83630bda0f6c1b783850712262c4dc89330b6616c44f9805d12e20cbc10885e105f6289c20190f50a49178631a8613147116c62a8841509b613120cac72d160228442c98191032a04d449989f309ae16cc2a88415098b21243e1448d9286280421cc68f07561c22219c6370c7228da1c0c20b0e7220b21b0ca05128a28442a885e082670f6c073c67b1261034636e92bd0c0e182c37b86c7075a1b645c9811b0dea179c09980e70022053487a80d08223035c5d840d18db2181c30586f70dea179c2ba852907020d841ed89310cf6184c09a89e712f227c44cf85cf0712247c088807f0c721a4406843618db204b433e83608703082c5a143618aea1b641b1812d0b260d8409a861f08a21d4a073c6d90c16181c1058051128625ec4ff868f0702039c3448619168613121b0c26b0ea504ce003842f081a181c95e86d90c161bdc37a86c7075a179c32a8011172605342ba800d0dba04cc36986a7025a0f5c1b0893106de02ac30a8433098a13841fb85b10a4a) (ReplayFast.packedGroup 6 0x6ce3c5934f24d222540d98917125e0ccc49241f58c1601743b781b58ace1b020aec607108a19a2073c15f030e0954021805d0baa182c003800d0c0e13cc0fe815d108a07d41e786f725c62b5407380aa82bb001c02e85d50086057c27981fd02b21d4409a8187001a181c2ca818916ee14fc0ae89370cc619243e380aa830f057c021805d0baa0abc2798159026a159c0c382dd0bca186a0c3c18703690b76003805d0baa010c0af82af09e607f407b82dd026a15a410185670ac606d43058011001a2aec0d0853f0716072426a834310ea1ac438f42dd8bf206d20fec1350ad207f215dc4c10a2e14748e142af8086057c303860b0dfe0ec40db8a5683fb040407f82d5040506de10683be836b057c02e85d50c16181c0fa83b10dfd065e207871e831b082c7ef842d195e26920afc0430196032452b40438ede182c360805d008604fc15a415d8bf201742ea860b0c0e435c37b407b938a28ca021c043030e010c24280430a4a182c3038b0b0ded010e3c2800700c201742ea800d0416010c05280a300f60b4c32584f7052204d41ec85670c6d01ee03d80eb859e187a067c4ed0cc90116305820b0d5a0c1a021c0430f0a001c03080eb041601141818620808b011402185bd0c16181c37b407b800e033a033c20d0416019a021c04300f6001c3c280cf80c20834105861b00cf1b6456b4043800e1e1402e85d50086158c09a84f70ff9010e033827100ba1754305866d00861ac4773856705f201fa021c04300ce09c43b78785019e0cac003866d200601ec030860b041a181c105815d079e0f441d8826f0dee1c7c323807f087e0dd20aec66d00ce09c402e85d502ba04d427b807f1dcd0576022805d0baa07cc08d806704e2010c3b78785019e159c29f87bf0cda0cac2ad815f0f1649a4138818d000e400c9658061041a082c23986f31c7e3f747fb8ff51ff60bc443d407b808a1e1402e85d5001a0f4c0fa807b05ae0b3406c84f101df04d405bc5670c4101ee022805d0baa0f4c0fa87850c36159c05b813480f3001c0308a3280cf1e1403c8067059e0b4c30f407980861e14003806112f2244c2e1807901d6082c1838e41021a1b8c4bf40798bba3902033c60d0c16181c105829302521e4c38a86f6808701143c2800700c21bf43b7805d0baa1834305820d04161b7447888f71182239403c88eb052618c403388ef064e0dec02181290f260f6438a88f304de24241cd88e90e5a0ddc15f8d9a80870abc16782c705a623a452e80431209019e105838d00ce0a3a03cc8f7118213a4472800700c21bf403c807b01d623a44b9832901dd03ae106820b0686019c137407b9182239403c82bb11ee13a400380610dfa23bc1bf897311d201ec96383d107b21b640fa8d5b120e02bc479872f01d61d3c0ae407b87b6356c47982dd1e1d01163c2800700c21dbc02e85d5041a082c0ba807b0db2159c09a8197008a23c446088e511de0c9c1bd81b504e20aec03c837f12e623a430a826f059224141ed88ed0e620e8441984af0cda18d435281fc836b01143c2807b032e082c47582930bf21c440da40458f0a01ec0cb805d0ede01142fc86d3036b1b640038061036a1924446861e836b001c030820b12f225d42e1846a832f082c18185f8808b17542b3813509ae1b6400380610dfa01144cf899b122e2334384832b00f203be64180ee808b1b640ba800700c201140cb891f00f2234a0cbc5d50ace04d4138807f09da13dc1bc833109ae1bf41c1855f032e010403c8e9700ea248c496830f174a24ca0cbc37902ea230c46f88d702161cc480185c5032e23742d385b9256e06d2022c3790662001c030820d04160d6c1c1837f008a010446388c304de042c15781b686ff082c74b8e1305de38421adc379066208344df891f11a6042c15d81b7996e400c772830f106501ee0ba8785000e01843b7860d0c16083436e87ad0f8601ec50b82d707b20d0c09481b706b627bc47b89bf123e234c4cf80790216400c2398ee486b71dbc3c286dd02ea1eb43e1807b000e018450b83430c16183416b83d9025206dc1ad890711c224bc3aa89b105762b821adc76f0f0a001c03086dd02ea1eb43e1807b142e0c941a1860b0c1a0b5c1ec8129036e0e0c37e872f0aba0dfc24b88c111de0aec1ad88f3032e2404367890a892f010446188cd0216400c03a84738622178a1c1c8f1119e24644cd810b08e50dfe03a8e970aba1cbc37e837f1182239427480ee86ff0c4493241b7800e0184106820b12ee261c4bc85dd12ea23ac2e18e3d1c7e390c17883110de501ee00380610dfa082c4b6895d12c223a446389110e5e0ce402084e901de255c03d829281df08341bf82bb00f203bc70a84971c3101ee31886490c9625bc4b185af07060ddc03d81b68f871e143df475584162384497807b00f227f43aa89868f5b1e1430d468f83521992336c68f0cda245a3c2c05d0baa1e0a3b7c05d0baa1dbc3c1c56507c604d23b7c05d029208341da8323067a1d6e35d862083fb001c57e81fd0e3d0bee3038af703e5051617d91cf028a449a2d6c20b060e23fc48388ef11ee242447d868d082a0bec8e7418d943e24bc47089870b5a0632384c037008a01044ad88cd05aa4b1a365c6cb0672498a31bc88d0c41017602e86370ede04d2067c91912ee26fc4e088cf09d204342d68041019d)))) (q (q (ReplayFast.packedGroup 6 0x161c91a4525953e0462291c30d16a513ae28b80c489bf11ec59f43fd88fa32141fe84b38a1a10bc43544b180860fc463144af8bae07c21adc67d0c39099e1ad82671719050e1da814289332e543d94239859208e413742cb858e0b2c5bd449780362c72246c687162511ce2a785a0831b14ac0c642bb8d120aea231c3ab0e4110fe01385f2816f143405b403f89be00fa21cc5171565109e1f98ddc83bb0eac0ee43c187e6176a1dfc86316010ec62eb8858874713dc3e343a1820e148a1c1c01f0f2d0dfe1c5842686c31b4c34186ad07224f821adc2ff0e2e1f9a1a7c1070299087e14982cf18d507fe002809083b7101c1b341978d8e1b0420385d5030f159c09a417780160aa406e41478902161c91b40f3876e0ecc0a540b58cba186a03cc07911ce23dc47e8aef12161b6c47c406786560ce44e4405d8c224652021c05d0086019c2b3860b0ac61ac435687130aca082c4e28300808702d433d80b5008602bc02e8607026a03cc52f8133841a05da05ad26f026602d402e40438266017402180b582b2174c539404380ce010c02e820d001a181c0c3819709ee04d458480f3016a297c1b58147075e2d5416681290559065e0c3813300ba181c157813509ea187a0c3c133008601740068607030e04a40cb82af01f6187a0cbc00d0086061c06e82ab02521a9c02e86dd09fe04d42da85cd01e60d841b1812d02ea1b641ad418780ba08343038a87026a03cc1578a5f02ef0ebc383415d84f23e62099c05d0266174c09a84f102b21cd403341338086017400686070dba19a433082c90c2a2a1c09a85b50b9a03cc1b080b5064e0ebc1b1812d015e04a40ba826d03b6302c04b821e821f25d4475810f12fd01e60fd81ff11cd019e03c818700ce010c02e8607032e04cc1a7815d02ee0aba0c3c3cf030d065e02e819700f2182c30386f51bd21bda05bc0b7132e1a2c4d8407980ba010c0338079016a0d3c2b3860b06ee0174021806700f202d41a7856706ea0eb45ed8b9286f7118c24e4377867a1b021a7c00d0c0e04d41a7837b064f0834193434f897e29fc0944327875e293205ac05d0c0e174c1b0834f064d01e602e81330aca15a42b386070c161bfc008800d00860664079806700f201742b285690ace17dc03380b5000e00343038bdb06ea20bc2cc833d0cd2132c23192c7015607f403041338c0e182c37f80f3026a0ddc1e78132831b082c183818d200501e61f082d500f10dc6396872f1479019e105830700cd0d6e0ed821f9286280410f8b8680cf0174033815906b605741b083c50e3d076e1bf837103b61ebc3d88805117a1c9450884b114690dfe4a2894d0b4612c422c84b310690dc60fd83c107560e8c5088a3f146a273426c848d067e1584485435b80ba1e0c03340b78d22265a033c06707b62a2c30f86790e3e057409a80b700b9019e02e80670ad20d6c1b0837086b7017403385690c0e1954096837f026a174c1ad437f8c0e0ddc1d7837b8cc60de6278866886ef02d430586070dee1c7c33b866109da194a1bac60b0d810c9e021805d002200342e6832686b703cc1a7c3af0cd1019e033835b069e04b402e8361016e0dc6545813486c305741c580f2830f0e5c0c3434f8db20d3a033c361000e0194033861c86c30f3c1ad805d0c161b042b3867b1a9604d438f815c86b71d6c02e43338a7a292a193ca6301e507762e481dc85f30bdc1b842d192fe264c4a389c111fa287c1bc82b107461cbc1b442838022052c49d899b134a23bc08f886684ab018c10184f3156903ee2b284fd026903ce02e860b0c0e173437f40b580ba181c07d80b502b2159427e813504aa057205ac0b501f603cc07c805d0c0e0a0c30d8567026a0abe2e98660850702d407d80f300ba03e4324815d026a159c310826d081e13ac2fa40f381e6223416e83d90db22be43a640f3816a03ec1578623050603cc02e861f0c4219242b3815d02690abe07d82d100860174006843901ba174c157813485a30b4430385e5020613cc33242dd911a1b6430d42af8ace0aba07dc05d01f615942b380070ad20184157c1f50c410a0e305820d0c0e06a448a82558c9219820fac5650ace2234207861b07b21d3207dc27100ba082c07d87010c920e5416082c705220f1438881591496187c30d82430d92095403a8611231207d48d34255949e082c88c41f585e21a543a5412981ae134c45b40fb816a001c006820b02ba04d407d84f716ae02941c98677052103ee0ae8135016a010c106800d0c0e03ec275812909da035c34741878c16181c37a83610ded04a6006820b016a057407d8007014a0e4c1488499026903ee30382830c9d02d6021860b041a0034303820b052602d4325864d02ba04a407d81350806035c33289150351057e29e813482bb017430586070b9a1bd2094c20b052602d4326860b0c0e0b443c986f681f7082c14980b50c9604a402e40b584160a4c33a820b052601743038af101f6174c33240b3816a251446b80b3132103ee02e80fb026a04a62b385650c3503ee10582930c161834303864f072a126409440e7927a2344059898e8087039c021815f01f6196c93740fb81ce061c021805d0baa001c00681f5026a13e407d80ab0312057207dc0e7008601740ae804301ce01742ea81f5026a13f421480fb0ede182c2a581e10bf20e5436086d90259) (ReplayFast.packedGroup 6 0x4840bd85f1248e0104239814c8083010403a44738022052c35d87ea808302e4090817b097613bc279809d032a010c18487ad00820c443cb89bc82f7048405c865d02f605642e983338e1604d20bdc0b902420274305801102f6175c0a687ad0d8d05ee23980b88243027405c801102f604841998431895e0532199c5d309461352090c17b017204840ac85d306661352090c0b9013a05ec21887bf0ce62404515812108e6175c4a644b593ae048449f44738c1613540af8ac50d7d10c605c87bf00860c243d987e313b10106003806100860c24008800d0f66395c47a89d1008223420bdc0b909e2181c331409d813a02e40bd84b70bb601d42b4857308560db630890ca82f702e402186b502f605f6527853482f7133425d8430813b065405c8043061201d404e87bf06da12d44ec835923623e748db802d08e610c42eb817b12524b9c0ec817c88e7010c18489d9000e13bc27689eb081a27e43e983f7174110c609a84d50ad215cc215409d80ea065405c8043000e003430384410f8e11dc23d843106b246dc23981350ad215bc2b9842b259614d43e9809d01be1ecc0b38a6e88e7131c05c4431817211043e38043061227642ed800300ea06540218309000e15a42b785730aea10ac4eb89d5259627444ee850323321cbc8d1843110e611ca220c043001a181c2f8859b252505f64ce893b02fa26aa1b6c19500860c2410593d92246446c2c689d883b30bbc80840b981721104021859f03b105e61778fcc817305e402180b90a6a11040ca836d0a8b3d9427bc4ab21990db60218359236212ac7ce40b986da110493085d50a8a02e21b6c44102f21e140ca804306da13dc1ac91b11f3a12ac98b870d18de04d227bc36d088205e40218075219e19cc7b290cd005a12ac29a930d24c10db602184410b3a07663398a0682f3181c3348607001a05e423c84750f0a19840ec84f70cf9076630581d882f3182c0bc87af14ae07661b686c682f31e14403856900860c244ec89d300220034003867f127e171c4f08a570756486c93688bd0f6205bc08d820d16960eac021830903b205e43fb4807802219fc05c8153100b0db452b467f80860c24402867e8f0b181c3c28801900219a2402c0430ba21672400c011041a181c0798a548ff319a41b6c20d0c0e2d2c90d836d0cc11fde971891a8fc7010c839904b0b1a41ea3d6c20d0f591ece0ca804320960d6483d47af80862eba3d6c1cd26851e16220860701722bdc0f740b98086167c18480b90cfd1ad602183090b3e19fe4ec8673808612d433990d4896b2e0c021867e8173010c2cf819501720d648d891b720f63e742c481c7129902e603a80430b3e065410690cf21aa412c8668f650b0e0c44503894d138e02e40e686b48883010c006860716a2182c1068a571696486c330836d0d8d065602184b5169e010c25a8e2d0f86181c53c844100860c244e989d7096a1f0c0ca89d1082a4622220c60b0f5a1f8c35f800d0882181c23a8785008629ec30987af0c8e1b4c38c47afa4c2010c18487af008614d43fb86e10f6628ba3fbca31082a27ca3f1c4b50f8f010c71647c38c161afa3d6c4b500862d3a25ac441001a293c127878500860c2486c8535239a162c4ec444188821efc8c58a4f0f0a010c18487ad13b214d425d878523161eb422087bf096a293c021830913b2057c29a44b5949e010c18484410f7e276429a84b508821efc8c58a4f0f0a010c18487ad13b2133429a47bf80862dba220c0430b3e462c03a86110f0a010c18487ad13b214d421492610882057a3d9c0430612277c4f884150a691ebe4e98a110dc2283a3d6c5870b1a43723cbc6110a691e2e30890148f0b010c8c94733a31e1ccc868478380aa201a3c0c4ab173d1dbe23d850d08be49dc978476997d230043aac52f094a37e2380c28b081113fe0f1813486ab1c04327433786b20b8a16ac62906aa0cdc329410589fe036201cc03902a5024e9cb81a0809f0b5427c8093009e04123a8d0331fa20d6480a4535a3124c5c86542958a6a0e3414a474b81960182392c3110189057e2a1815e83f310440fc92ca8a7f2a6c1778780891f010c96c436b8c52123c584836a8987145c1798840896b4c0c528842a894714fc09a44718a16496454d4123896a048c31684c3275e1c94214856518de04d425185cd08e11cc617b88a684c7098c096415d9dae05747b7472589860f12390c43d115114a607887688137124454a8411013614a2320c47d0c811c2e2b3861a89bb1374385471f8a524b2a384c019044514162c48a530a091c1e89490b3228603a482d46798cf2198a379cb4b0cc91b8e01680351db91b6e28b8c1e8d9f010c938439b8d2e0cb61cd832d0fc51a9e396872f0d251a5627283f7121d1a3e00b8b408d1714542c48daa83e7175409f81f28cfb15a45844655875e2b92325c3f10a9518de027805711de005204cc099198907662e381d88c6b01bc06e4239867a08e207fc4f901fd180e30186238db21b022fcc5650a95102631284088beb008c5d545db898e04d22e1c5db0062170a2edc5db1eb2009c71145db805a00ac2ed45f38be6477c2c691d28be716242c591d88bbb008c61d45db804639522e1c02b004a38a22dec21f00c516be01193b28b4f14bc61245a185de330461b4561939e4baa2aec4810ffd156e2c492ea8a7b)) (q (ReplayFast.packedGroup 6 0x7840ef812d16ee342c0dd83830322053c2b180450cda1ac40c640b7816e03bc4d241918c16378c35f414b80ce014c0208541069d032e0bd816301ea019c00885e50196052c310817d867a285a0bdc05301ea010c30580070f860fb42b4856300c205ec50b89c507b21ac438d80e782fa03bc073417d885a26920bdc0f50c4105a602980f502d2019a0b1c0f50c35057e28f81a280a703d43e185d300a505361e983db06c904860c88a590cc5043e3c983d306c9040e022830081eb182c0ac86be81df02dc4cb868d143d039e105900f23220bbc890406781ce182c0338159019a02d454c86be81cf019c0ac8aa480cf182c03386c701ce019c3058607105e1afc30a866281cf019c552861f09e2019c30580cd016a1e2409a40b9819a1b1a05ac041002200342e785d70345019e2e9806701de2a04033cc2f00cd01e6303865308660fea033c0e70172001c2e9804100860044106800d0416019c09a84f109da13cc0308b2905ba186c05386d925420f4c1ed81f706ca49f2033c5630ace15342fb80e70172001c1f685d3008205d4021860b002200341058103142e00dc03080b50c3607f403b807903ee0e641e783010d621c6c07a8abb0cda0efc05585ab0e9a06cc3188067079103d61b8860b0d62195c0c6810f085a264c50f88fd06fa0ac41b440798086174c2b38103142e001c05c85f700c207f403b826b016a00dc2b180e707da182c106820b01ea0d4409083cf06021ac438d80790cae0a0c168886710461f4417c8873098101e62b185670a9a01040ba8043002200340cd866d077e16ac03c81b300cf019c0b141218082010c0088007001a04b40ea838903360efc05540f5808200440068199077203d2081c5670bee02e400383ed0ba60104008800d07a20f841ec80c903ee068c0cc81c304da040c30d867503ea0dec05340fb8c220512073c0b9000e174c02080430c1a182c008820d001a082c6f181cd0d76033419e81a3033209bc01b861b09e204d40af83670a9a15a42a9806115f215fc356865900ea18440a2899f0c6e26c44d084e10672300a05cc0410022001c106800d0416039c0e686bb019a02e407d833d04de2e4c3a583cd079e49f207dc75b01cf174c00380e704aa182c07d81058c2a1b0207dc5d3097e0cca073c5d301ce159c45b40e781ce28ca07ac1bb025901e647e80b700f1039e36c8374819b03241d68b928193010c1e883d906c902e62e9856900a71ef409a404180ea014c02080e7017201d4029804327261e5a05cc07500a6010c05c813518de1e5a05cc0c901720334021805300ea10a43cb40dd8dae186a066c60b041615c4229856504721b0a064c0530086032436c83850c4204d4222817c819302e402082ab0546014c0218007001a181c105812d01ba032407a81350cf62a2c27a8ae315e20a4c39980cd0bb103d607a86d70c4103d630585710aca1afa06ec0b900820aac008820d001a035c07a813501ba0c8c2a086d7029a15cc31040f589fa2a2a06ec6d70c4203ec55240cd80ea014c0ca8043019a092430e861f0ae204d42288a6f1cd102e630380b901ea1992066c053032a010c10593d9215502e603a8053008603d405c92610f2d02e6020805301ba1ecc05c80cd024101161c8804481eb014c020807501cf010c268879681bb010406680530086037452784d10a69037608d8041001a0bec06e40cd8082014c021800d019a0374267817c819b181c6ea40b9801a13c4082405380860c2405c89bd0082182c0088007001a181c4f086c70d821cac02983a50db2263c15182ab025a0dbc06680c903e6034c46888f513a61984393861512be1bf419588bf057e1dca066c04306122784029898f0172182c36086c70ace26f41d28041015e06540088007001a24fc09485c9019a49b44e988bd0f6201d41888b0481730104057804306120044003820d001a039c1de80b913ba03d418589e1127e014c2e4898f24da0aac45c88bd0f62077408d8323067e496c47a40b980860c2405c89e081eb182c36486be81cf010c18480e713c103b62df841504a21cec29d40e7808202bc0ca80430612182c0088007041a00343958053131e0aac05c89dd0d7e0c2c49f81fb0b920eac93688b9117a22cc95c87b103ba046c1918325067e0cec3ba88f5133a0bb407640b98082010c1848053131e0aac0578011000e003436c86bb1726275c08d85c1017207b449f83ab27b902e6020876d00860c24106859b13b2047440140538082010c184860705360ea407a86690996134c3df813513b216ec93688b925721b5c02183090082134c09a860b0022001c00689dd0d7e15a402988f4813b0c04358404181ce02e42e98041096e04d42b38375013a010c1848007001a00440f888f50172039c0ac89d10abe05ec6a4893f0ba601043d686bb13c2263c4ee83a90b920ce425b926d026a22e42b192b913aa1b342ac86890bf635bc4ce41f18082010c306860b001a181c127823f0a69039e02080b9098e10c4008809d03e2010c18480e702fa0044003800d096a23d2073c20d02f602e404e801103e20104220813508e607343d68607001a010c2cd847706121ecc251849304fa039c7ad44a38c161afc2b686d510ce2752239c60b0dae1b0a218d3af008105ee04e80b9002210c402084410172174c090c5410269010604e80b90022) (q (ReplayFast.packedGroup 6 0xc1c03a807b0a3a145c39888ef007e182c03f8135011a02d62e686c6811b01144d18041008600440068aa50baa068c49d89b914b2047c3ca407f808a001c2b8856708524b2c45191e680eb00fc02280410d7601d41a781df016901ee4cd89cb0d22270203ac03f0db2011410686070c7500fe0298041041a039c1ba830d076a00fc19183d9067a0cec0c881e7026a01d431c80b680eb182c357900f0c7219b40e1807b019601d203dc007180d01d603a804524c2421c8e791dd1d6214dc0ab88fe80eb03d403a80eb1d4500fe1ba830d01ce014c02280410c16003430381df0292498418c803f0d5a01fc05b807b201e19b40c4847900ea403c022808d01ea0bbc07589a31c6a3b0c2558eca81eb082c89040eb84922ac2046c611239d01ee01f83750082039c0f181350292114c2bb403f81ce0dd402081e302920c6409a854d008a046c0298371041615ac01f83070cb21a2403d8037160e03ac36588ff11f623dc484808d11c903ae1b88045141a24bc51689ef147a02362df85b30b6100fe1ba804101ce078c09a854d008a052493081df076a014c305800704161abc2d6803f036e023403086a908d603d201fc04506ea039c0a4926100a6182c35785ad0082078c09a854d03be046c003860704161994080806501d6179419a897302c211ac3c789a3131a23343a7803e820301141ba80e702924984029860b0d5e16b402081e3026a15340ef811b076a05d4003820b02fa0f2c16b803700c2040403b81bb01ea05141988a6702c2042c99281b081eb011445189a31362267c19c84db180502561058393012a22aa073c0450082010c008800d0c0e039c077c1a314b219a2073c0530c16001c10587c306ce07e4356830701cd03ae1058307008a49844ad8a69028903762e68ae68197159431040b58c0e200204ec041002200343d3407f8416040a029c07f00a60dd203fc09d00fe014c30580cb016a1afc2ea83d48197182c5c981490d7d02d6021860b07b20cec358871a813b01fc05a80530082010c3058011001a06641cb871b013a04d43e183d50d620dd419d85411725027603f809d00a6182c2e686be816b010c438409d8082010c008800d0336068c1cb836480ff014c02280410086004400683cf07a20f4c38e807f013a04d43e185cd03461954202409d80fe010c1e7871d07a60f440228041002200342f7809d250e165c0d1865514ad027603f8041013a0f3c3058011001a070c0cc83ad0549027602183cf0e360f44029860b0416027203fc043079e1c7402283b7080901f60228a7a80a71b4c0294079808a0104006806783ce035a029c0450082010c008800d0c0e1c6c38c8397071606640d085d1026a15c42cb84750c8e0372022c04100860834033804500a601e403e80ef019601fc09a856701ea0e8438d871916962bca03fc0b500a601e4003807d008a082c06583030db2010c106860709e213b427980eb0ca6018403f87190e3a1a941ed866d04de1aa470840b580a601e4003807d019603bc0218649072a1c6c07a813509e6018405a40f58daa0112065c07d01de011406580f508062b0207ac07d01de01141058293158203ae03e8007001a13b44f140cb81d6100c06540eb80fa03bc5608044819701f4020800709e213b427992e902c501f6065805300f2001c03e85d3008a159c09a84f300c213c436c820d04160f6c56b40cb80a601e4003807d0ba601142b3813509e6018427684f1001a070c05380b585ba187a03ec05300f201140338041001a181c1a781e3031201f49498ac080fb014c03c806700820d3c0f183a10856135427885e680a701140ac8053153101e6022857500ce01040218011000e003430380b50ba604fc09a84f109da13cc03c80a5033201f420186530716043a03ec00d00ce02d409f8041002201e40cd8199008a15d42e9813509da13cc3ec837f00fe001c00685d3026a13b427980a509e2019c9be80f480f301142ba80b50ba604d427984ed09e2010430580070c0e032c0dd8393072e0e3c03c87fd0ca61acc78c838100f9032e0228575016a174c09a84f309da1b64003800d0416032c0e180a70b7a05ca065c0450db2296c2ba80b50ba604d427684f10c0e082c32980cb01d60a3a065c0450aea02d42e9813509e213b4065863100ce04fc09084f309ae050400383ed0db201dc0b980370296234c46c88d5119a17141fb9186829708040a582c317ed052e50d8a3913da25444fd872b0b920882090c0450aea02d42e9813509e2019c09f80410086181c09040b5808a15d40a5813500a702d4029838901dd052e0a580410086001c006820b09e213b4279806302d205ec2bf821f25d22bac03c8f1900fa1f9c1c0407d919a25d403e89a082f705a400384ed081a01142ba80430416100c1cb830318321c6a0b4c007029613cc03184ed09e20034303820b014a05a42018653072a2de20b4c067000e003427684f3014a13c4215804100860044106860704160a4c03f80f50e3a0e2c0cc81df1696198a07ac20b0526083407a416380fe01e478c414b8ea6011207ac0790bc103be0338041002200340f185cf0335032e27684f1008a010c30384030d4a105a029c0670082010c00881e3016a054c1d68364808b05a407a800701960194136805300ce032c223800701ea01940b1817b05b2010430580110296) (ReplayFast.packedGroup 6 0x1d1c487850d0a260d848694239805e14f2105d0cf219a09bc105827d21de08e4879427da19a082c03d827d219d082e03d90cf04de082c855420d80561fd2105c59f219a08342f5830921b214d44ed820b032243c2106c0b9041909fe415850084df433c03d90cd04de09fa141c81110de0ff213fd0cb04fb122c82588471eca00ac3a3889b278a11f47eb426fa19609b634383f1030d0966343818684ab107c9554251853e30a2127c02f09c908fe21a84e484731af43d1422180461fd210ec2f10bb908368638c4921a507f60148e5283f30bc461d41f5806600bc7ab41598cf6135208fc47b081101f66428c5d0d3101ee85d815900f618440db811f00fa432a0f8c027112501f68668b8b039e075c03e81f50b0e073c0f884691cd630fc72941f5839e438473890510f5201020f8c0270492224c2b082f11f9d01f687190531ce601f4880411fa15a42c45c581d7209200c4188811f1f91079e5f9876f08c901ee0ac8611216a43b45c581cf087a4134737807b21f601f486e407f889e01fa0ebc1cf087a01ea0acc1592191075634e8755106d056686781d5215643340f381d706da07d42c381f902b22a9c0f841d783fa075c2c3861121b214d4878820b85e2144c92741fd83ea161c0fc85fd21a6144c99892f1094a210c34e85c30e8d07e6300937d094a10bc9e68461104220ac915931b278e3daa0fad0e322020bc461f90530a9220dc59d809c83cf167c86681e706da433486a81ed03e21e8c28693e1218e1fa482541f18e66437c439904e83db15248c041e78d060c240f385870172184429a89db0311079e30890f303c70fc40c441e1907e4bc20eec2ef05c1075e30890f283ab05041b64007800e2b1a072c00701c9073600384268077001c01d41c3800e14b20dbc00708a906ce00385de8363001c33741a1800e4a3a0cac0070d4506460038b90831b001c6464189800e4c2a0c3c007251505fe0038bd482fb001c440417b800e1e7a0b9c00710a505c600382b682db001c6784169800e4a020b1c00709cd0056003801482c3001c3074159a1fa2074828414d8292052e118823515bd0526913822f16a5050600383f124e104fe0138cde826f00bc3c0413385de224a090c47b08c9047e57f8b528223001c61e410f901e042e12182710207352c25e8408820311f428d40f580964372077c00718a103b6003835281d7143410d40e7829e090c44b40cb984620e2064c6d30d062fa4065828d0a860964064821d06c103360038c628197300411e865d17a1032618e86c0818f0b9c9f040b9800e1a0c1f8930a816f19d41dd40b384e2102204ec51305e22db458c409583d6035203fc01b00ca059c38f407d85e2010203dc6830da605fc1bb862080f30064134869d07d232f41f380c70cb501d69828c1880b3001c09b4053861a3592022c36106024f82021c021012100fe179803e808309241888ade807f14740624039800e0fcc7414011800e1a3a006c27f00c1001e03e867b00820044003800d007e00e4021815302ce13fa021c039001a001c30582b50d8500e601c8045100900fe00680070c1600fc0b886be807f011400680390022181c29c803f026a01ec3fc8152807f001c2ba85730739003600380450082010c008800d0c0e15a409a85d50b9a03ba01cc007008a01040218011001a00e42b481350baa173431a8a59034500e60038041002200fc2b9813503ce01e402c803902d900fe0038053008200fc3e186d90aea04d42da809d03ce01e42c78045008218d404a80af0c16083436383b307be0c8c1b7838f023602cc39680b901ce01fc4a089f313a21b84231403f8f8601d406480af000e014c022804102ea010c2ba81350b6a032c0f386150c6a0ebc52c8aab06ca0dbc1c3803f019a046c059872d0172039c03f899f128227cc4b080b712f1039e022804102ea28444a289a312ca02dc4be40b9808205d44a58a311352260c4b480b783f6075c1d5832f05722fc2059c045141e27c4517807f8aa203b201fc00700222b2a003c03f000e185403f80cb158101fe01f800700fe011430a8607064e199203ac0430299001e01f8ac100fe00fc36c80450082010c305807b000e18d452c808d069e02e2003c03f0db201ec00380b700ca01fc03a804500fa04cc2f286a901661b4c71a40b7807e15c409a8613016e032e0228041001a181c0f38c2701ad02de01f807f0c260114021820d0c0e02dc3798364816f01fc02283af14ad01fe0088041001a01fc0d1803f0db202dc03d8134816f1b5c01f407f80fe00fc2e88ac080ff00fc04686d900820d3c03f8b93154901fe01f808d00fe0ecc552408d8b9a061a03fc04514ad01d601f80750d12044203dc045151a010430581e303d22e4c0cb407580ea00fc03d900b04161a241838053136a01fc4d28513011a1c0c02289a3000e0034216900d259610443d5857108f6402409a8a8d0b0e316420e9006811b082c1838043000e08348149001259618644ad8bf30492394203fc20b1fbd01ee03a868900fe0bc41068ff3041601ea03fc689041a082c7ee807b8c220b7c0a240758d1200fc029804500860834006860704160c1c088866d00ea01ec03f8a23134a0bcc17b9105225e44ac3818381011a4494372912925e24e9c421408d800e181c96584110142184c328407f807e1a2408880530416))))) (q (q (q (ReplayFast.packedGroup 6 0x16631585890d0a01648ca820b0cea086c38882f48417465410591a5104248ac43483fc84db009c75142478c22065411a919723420fc43b688a901de14bc2178b4d26c90336308819500f608d40db83530b1203348df901307e21344077869d238e091c75340cd8c56162406687911b5611fc1a78cb91d5209b4757434f8b120d741a740cd8a2a1304066901486bb001c80a85151b5611ec636434f9dd23c7c28a834e86a7405c9c591c08673009c19c434f889220dc2978504867300c472e433184d6291a187c027273d0bd62868b8f0c9d091e1248560848b4014174906e846b06dc1224231846a08c45584245848a3e447cb82f50c223e4c5ee8f44848b0bd40168333005a0524308900701da32ba106c2ef0a2a0c3c3dd87df186e0864123824504190c3e407924b08020ffc28383310a11083617082e3061e0832198c5b70b461544270859085f318448c442f58c223e3c8c682f5056e46248c783f101de00b431591910d0e05fc8c3847d17f10bd630886270d0e01648c441f587de07d215bc195231509fe61c869c810f4f6c04342158c560de41604201a00e073c80241ad863e0f0a0d3c465034e2fca043c611010d05a62c48cd8810f021c0a091a281d72ddc0b4408781d6021c0ca8f951f2608040768f911f324b547cd40eb810e189c0898f92810f021c0758195042a06b413f428d85e207c474c427f84fe007c048427f832a00b43a09249000248ac8cb80ed035646ba10ac02d042a007c8d0822d97421434208847b0ffd08568d0802d0e8e20ac105d1a5245e4652075c19504da03ac01687412492000491587430f7646843139195041648ec33a8243234e085413889588417465491d8d4b234e10bc1054201887a29c2043c1b7010d069e28684de81d7189c1f781a0810f065404380eb034e3cac8f78fa723ea00b4000875f244640920d3c1a71e523c9c76d81ad805a4e7a0d3c1a71f4a3ea42408a9d10421d7c9118f48834f00b43a08747249220ac0d391970b1215748e280ed035a0bc48fc41ad8a1614bc41b81f11d71069e8f291e90b12120422f40eb810e189c07591e702270fc40d040eb810e03ac0a08f2681d7021c075826d1f4503ae0438195005a03ac9cf802d2382408c0008777034e0bbc0898c3f16a60554846830d256903ae0168741249247945d0850d043647ac2ad9020819b0fc4247408781d60fc40ca81ad005a08047a78ee11f5e4edc7da822d010e03347d9422da76e3ed4286822d04363ecc91187650a0108b62be8585276e3ed423f8cff1a061b74286851904363ecc91182790ec21d8c3af87b710da208410c863f0c82214417a84dc840300b40ca822d1db23b7c76a82ef0b12327c41c88430f6a1f84100422d805a08b42c4847f167a16249a68f531b56143410d8f51274a038a116c02d1f3e3d341778515247e1de43bd87b90fbe080610b81af845a0b820d6c0eb032a1d0c00087470f7648ac13f81ad1dde3c8c79b82ef186e489412182710f9e040c79d41ad832a1d1c41580010ebe1d0c43686dd235611fc6338c570aae08043188851244609e470782b708be18f426d85b91a5619040d781ad0d124c9a100c19523561d1c4158501032a46ac23f8c670a1a315c000875f0b0a15f414681a7276e020c10084e905f20cbe10d91b285f3155c70482f90faa206c197428da07a406410d84b9029109fe0ca874710561d0492480eb06620a3491d922f04fe327c19acef309623bc2146c74124920cd43a0924900021ddc3af834f06720a3413c8483244240221a7cb4d0a110a3681b828d23a90ce660d821a84ff1d1c13f4335993e3bb2198c1950e82492400087770e861f7c2c483311dda3c8428a82ef0a490cc62bd85830b121d04924800124561ddc3a1888507e20cc420083ff1b9e138419a834f09620ce21a7cde110ee1a9c69390170aa203a42624339a0721e9491f4335a06e2b6c33343318a2a144c0779038865f224c21b40eb832a03ac01686e31f563eb47a5847f0d1503ae0ca80010ebe1ddc1978331066a3cc48fd9223276e11fc90080eb24050cd62c485151e5e48fc17791ca866340ac2c4902c865f1d1c415874124920cbc198833385de0522198d02b205a3bac91d922f08fe40c481780eb81d6319a197c32f005a1b8c7d58fad1e9611fc59e432fa3963c7c8e6901508fe2fd2195c44d07050c9e308913a864b18448d1431b8c22473209cc01f02720e0a18ac05520b10c0e0ef8b2a85f72d8c44842ed8246432a16ecfeb0a1a086c41142d982464462168c02d1c4d0b0e0918f72857f14345f942b79dde12e47e1903c856b009c0168e2e837b009c0de42b185e207c2152c0271c610a7e00f849326262c8c09c840c851f009c75a428d8a2a2b6a13ec123234509be217845b08f62b32106c37306b9082e9df821a83eb006c00a41798b0e302203dd0cd04de42ac10581f500f6412c86a820d2196431c867853725560f944218f650fc24b6c1868178841b435486785870e4208347b2426f836e07d2105c07b03ea433486781b721aa161c105826f011639a2137d3c9219600a491a420ba792432c997854482f305e417041fd8c5605fa0fad0c90416433c03d81f5265e0aa41378e0d006607f20fac27d03ea09be12e8c3304de0c7458f812c84fb2ef40dc831506360b2412f812d04de00a40178e2484df) (ReplayFast.packedGroup 6 0x161c06c9245038a0d4431a81a309a6165a11ec53707be161c955823d10863a5c3f081dc87bf2ac48c943d5a0123a7429f918a879b41b45588fba879303c400b8b98878703c400b805e877f447402783bda246446c2c38fdf25b60c341548e0d1cee08f49979054847b14dc238404f809e20c2038c2ef159231e2027c07109960aa40278af481b300cc29b87ec809f0364027823c8773068c1eb819a8753166c03885f10992382a168c3a905a10ec628b8bb88753008c0138f6c874b023c8a143a19c920d8438e439d80460c4a1cac7350bf246021bec37d0da10e4e8a3915110a23c0a1c4c7fb0701059e0b38541074108ee14d823a81cf0c840738bbc870b13e4580877087070c343f9437f86b20dfa1c0c517266d026e002800b01362aa21bfc58b14d50df6701877085bb1d1c16e437b8b0e14341a7cc8f08bd0c0e2bc830285f72a8c5a942dd908620ac21e8be9180214bc252850708ba143423d840a8443161c110408fa23a0b748ae8457011e3a7c06881f085bb08a422b82dc817f1d9c05f42dd810e457416e911d1d3e2da43dd87df01a229d216ec8471f2d021e16e8015231500ee0168740802b073c00a82fb05ba021c01d834f00aa449483e8007006247242c3930d106d0d3e16e803b23861e0c41b844906fa078a01dc2dd05f6021c03d918d007620dc34e852f094a0d3c1bd92d11fc10dee00392d11bf2407a1a7d125000e37e48e4403b87e200ec78742fb85ba10948aa42dd802a09fe0e7808f2236023c13f82dd05f60d3c41b83110a9241ca1a7cc1120110bee047827f05ba408c41b84490a5e152484683111562227c12187c123e10b768a19035106e1524174909a84ff09fc047919722b6446c0478287a746402213fc08f084a45e2047c1cf011d07561f88cc8811f005404781d506f60b7417d83f1009600ec13f8201050e3bf213fd01104fe3b9a047c1d507e2012c1bd803b1e2e112434e847f094a117441293e726fa023c39f42dd802a0bec0ea82dd000e4f9c7b742dd805a0d3c003874711364ccc23e82dc869f0054003911c85bb145416e41d5802a0d3c17d837f03aa20dc34e852f0a9212946fc902905d2424a1bfd135204a20dc1778549187e423a0eac1d522710d3e17d8015000e445a17dc34f009610941f8837b007645747828ff108fe0bea1bdc087002a01ea1a7c42522ad0a1e23f827f07f214547f7427f8b0e11fc1bd8cab2529061e5648886811f3e5c0159074810f073c04780872315060628a8359050d023e0478181002a021c0ba86ed0e0d060604780870301023e043808f030e001c13f91b10e4603a483981ed235d09fe0439196830f021c212915a83030054899408f810e474c2129179011e00548a1408f800e483c43e86ed2135021e0e793e7002a021c04785f3084a4e148b3827f1f41023e1a78087084a4e140ba8181135e44347bb914d011e00b40c3905c830346dc2c6835906fe18049be8549094a10bc607846106f62084413922b0f321f7439483ff03020cdc91c881f0dd10dfe1ac837f1f1221cc7b0437f8b1a2d64833827f805a09fa1a7c087152610941a7437d8d6e2be21a7d38523ee3e9c8e1916b005a023c847818798721802047c311069d021e9c2868707e220dc34e81870a5e1524252842506fa021c8958f7722924174886847d038e00ac188808f08b9021e1be8175010e45fc8338d4f10ad0df68b58007226900f601e87de86ab41ac5b9900086a70d4c177835484c30984384437b88fe48c4280437983de0ed43634377a0120bcc8d743758246462a1b8c12322350db63a187bb0fbe29d4177900886d30bbc19b436785de0d64056435d9f0e001c7ba435585e644421a9cbdf1fb90d3e0e383590b1a31c203cc2e72459005632f83f1003201e400a432f8d064f3a02cc3f500b103d602a80f4862f0ebc1b242d589220b5218ac3170c050b2e1ed82ca85eb0c5485741d78192075a0fdc4f30761001e1078006838307ec0e042bb811a2b2a146c21d237909b66578c3a848f0bbc37842358a1a2f0a106c32f236907d603781f4841706bc0ff902c835f40b40259024813b01548c34007a7b6001a02cc4c1057614548ee4007836e001c02c809d0c22082c0d7902d07e20924013922701de12e2105c2011c9502768c68059800e016404e86111d3206bc0a09020813b001c02c86111d4e009c1249013237e0fc43a187bb1ad203bc8e340598c22001c02c820b04020fc47208249013a03bc807420b9d36401c0d7c0270665016602c800723120fc474b90030492145412c918f08fa2ed417b80ef2321033652f864a800f184411a800727ce468a003c059046a06bc11a80cd000e08061188332800f46240038f0e835f06bc8c3919504020bbc2248c3f26fa41ba0d7c47f0416145463384011016204441287e1041a0bbc0d78bba841b4624432869c84174f9c803405980b2065436e81750006465c8c591ab1b62083480440cda00e001c77340598c2208d402c80cd0e42468a066c6110199042e3a38811244a042c91340cd819a082c02c9199046a0fc402c80ef1d3e009c454842f000207c421f84b8841708d49f380cda34601660db8611048e03340ca807b046a18ac02c820b232a46749f3828c84171624105876d27ce22a4297842f115a1fbc136420ba34e2dfc1788513269a19d4420847b06a9)) (q (ReplayFast.packedGroup 6 0x210c0d581b3017646ac8d880e900aa09fc83941b380f606ac344802f0e8e20440d981691d3e10d44588aaf0a1a08320d9c68500f646ac0749073064236f20d5c02f0e8e20ac0d9826d017702ec0d5426da3620d9c80441b3805e1d1c41581b3095604444529198836704448cb4117805e46bc8da81171d45067e02d8187033e01ea0d5c169236d067e61587df0f762b0c8d78169236905861f9862d02c1062e28988b0830f016c0e6802f04d904e652287c8822f12ac11f40e38052388a05dc4ab0df1016e02d911904aa016c05d8123074a39dc7b78221223502ee02d81172245020e2bc802300021d7c39e925d01c20e7405d8459038a020c0d2819c819318b414f405b81924624064805b1f25021642887650109016e06491a301c6032402d90072342022c154919481c703248d181390192016c13791a11d36008c3a3884325e2161c415845f0b524bdc2a79235095a129c5b488a1000636a43e5930f2562061c2d48b690fbe1eec10e8a750a661484071818a830f161c37386e9073e10ea09cc117019209bc819413185de061c1c0409386a215e4049406da40a01548f6405b8262032408b8139200e468c8ca805b0a2a01b431686fa8273401c00f8493082246a48d1850d05de1c3c86581390365064e0d780552041060600f832b0e3e067c92b41398c5a04e2097c12f240504c60648f13035603240c991a301164654316813100e6432c0c090068357032478980c91d36008c0d59195260246943e6810a835718b40d584910cea2bc433141ab96d21eec55b87cd0431064e0648117235104c680382ef0a2a064a064c0c91f1e03240988123010e3a5c8c58221231904c606481172325032608b80c9024606ac09893a31e8904c60d58f9d1f221da47ca40c9822e048c064813100460a1c047821d16d21d1c3dd87df266629d428682e727c208848de4287850e0f9a13fc3590b164dbc14682e4826309fc1608e9d011e161c24581310fe90b0613f83e527463942064c12304fe032408b80d91d32467c1109196851b0e0c0c1407585ce01d2064c117024609fc5f48c01012214bc252801f07ce0b046fc80c9051a3a92160ce9d20123c5401182ef05f60c4a150c6850ddd058e1508162848334d42f641f58c4e07d211dc47f23d1084e121823a8357023c7d74117822e462408b81ab230e3e3c091918b010e3a5c011824104262d748c74241810e3a5c0119187231a4e3c8c841ab822e09548c68f8f1d2e008c088919117d2400c29786da829f11ec5784117a7b6045a09cc00b2626124c09c8476825f01548f54117825e44647b7911d022e445c16c911b04fe39dc0118747108620440d5912104262d7488f4117825e446488e8f6f04aa39dc0118fdf0e8e1d0c000811110861f7c3bb9121184a2bb417985170a5e0c3408b922d02aa053c82a412f825e05047c99007234209048ca826f23460aa6588830d04be0bbc28a8ac91112280c408827102064692137c2ef0bba3a6a120c5af07bd04be0918f930482465480382ef025e469c28e8ac91022221c1ff8697085e1b2410e8e9b04be1882120c1231f26022c09782411d35097628b85f484ab048c0434241843a469a0a1c02b004a38c2027c143009d076e8ee805920320bdc97982c50d310146423805081b347bc04791c280a301449ed80d880a3076c028918c83b70954028804f01b246248c5918f03b646440db918708fa2df4997906c83b71a1431588b525b60aa4120932f05820f2c0ed87130de905de1218bbc80a3014445a824325b60c340bb911884b70d7c0e4831d04b507d638a886080a3014406c82a925b622d4315830d04864cbc160866917ca185426992bd0c96158c0fa8caf15bd0146028825585522bca028c04f2236447c06c862b116a0aa47068e770d0e0b040fe867b0c2e445c21a847d093a01420c9cac90df5058e12e812c81b3036496d88b5061a090c1ea911c81b3211c0c9816300aa03641de919502c601548cb9187233e09bc3e98255200909be02a8107200a41bc29b92ab10864b6c3f0830d03b903661de92db116a0c3412180d9231205de558900681b30ef40c980d882eb00a411640d982c6036496d816302ea2e7206cc8b504864b6c186807b01b20fb48c940d9a5b60c3445a8243077e161c1e685370066036495581c5107620f40bb8815104a12941378422879b041c45a824325b60c341e643ed956240421a7c00505c6493c3ef850d10520d3a1f4d24303b909562c382ef05c61f7c414924b0e86095423043bda2320ef40c9c16302870aa496d811d099618b498a81931baa050a1f3d18d011e46aa1f2d20f011e477a1efc08b1d350e961d2912a853b3a5c8c88a6d20d90946619831c847b161c8cf41db83ea076c8c041f58482094412e83610259058e423823d234608f402791192352401c8d091890b0e0a748ca81631e2607d403d853506d231a492841f5809e08f48d09119200e46248d48587053a4654177932f20e207d474d922d0a1a145c12e8045234d0a761778580847b013c11e807b053a447480591b7231a0da43ef8b45265e41d214ec23d009e01ec1ef92db116a4cbc1868243053a0f321efd123222a4b6c997830d0e6e41521dfd0091562462a11ed0f9077e013c15492db116a0c34121932f047a0f568058ab1231908f603783cd0a6e0f5411e90032022) (q (ReplayFast.packedGroup 6 0xc02d8f9700e23d12026c003009a3e42008c35f08cd000e00180850022016c017804d230e1d1c408862504be2c4470686751a96074408183b3085e0d0462b8237029d021605d8011009a000c02d8085005e30ac3a387bb0fbe204456180eb016e097c5888e0d1a9607440818341076610bc11b933d1e2d02de05b920c81d703ac06fc4ab01bd03ae61587bb0fbe2b0c53e82ef207202de12f80b681bf00bc3a3869526d902ee001801102c2097c58886b903a1021661587bb0fbe29d4177900480ef12ac428401180ee0134001805b231a00448c3802f0e8e20ac04280bb23a902163a391e1231500468c6918700aa00448c7802f1e1e373c28a900280ef016c026818700ee46ac01787471056146c8cc847d236501de0178c2b0e8e20ac03b890f0a1a021405dc4ab0d2a146a042c7bb0fbe29d41738ac327c246ba03bc02f18561f7c3dd8ac3232e12ac91a8587233a04c48cf404d8116000a01cc191235d000e0018f8f0006463402d8003009a00e406f84ab086a093a026c05b007212ac0268085005e000c05d91c300ee14f48e4407780b6189422b84130d0e351c0fa867503120f14579888f1a6a288400780ea80730134042805b000601dc07e80390f8a474a01cc039009903f601c91c080ef016c0018085009a03f48c3807723a6475c5369081177a090c547901680ef016c001804d0c4a01dc43a84950af201640cf8811101a1d2492487fb0a12076a03bc05b0176000c0268073231a10d4312802f00aa03fc7928675031629b44048ef70eb201da07fc02f01c210d414e9191177a062c121926a81fb3a9c75583f303223ab46e18eb0809b021402d8003009a12ac01780fd01fe471411f91da81ff09048c340fd9d4e3abc756847d0a3620849158869190a0ff42898eb0809b000c8c581cd00b602ec001808501fa0adc02691d7238247548ec80ff202d01363169187009a47748ed91df01fe4062026c04d1b8e406a026c435005e464c08b81392322144c98d80ff0e06202440687590ff61a4c2f18177009904e6039802f1886421a08bca6d232103f675380df9d5a371c72140bf8a5e204a042c0bf010a0fbc0c840d1895608e2042c05b01a202fc00180bb02223a5c8c684ab005e021429e91e2810b037c255802f010a03f4083817d1e1d03f6059908881a302fc00181cd231502fe001918d036e016c06884ab005e000c05d8e9701be41b408381b902fa0a6c8c98f0f0b0e038405f846081bf00bc3a0936d249211ec08b40d18006034406f81b32315037e1f7813a81a3000c8c780d10006462c001919101be06040708279052630cc183900301fa0bdc54140df83023c3a068ce97000704e4068805b000638ac7c88f97005210d427280df083a322a001c0bb0006034409c81111c563e5c02d802907de3e740588315032201147a28f990a1a0bbc0a392f11dae20e400f877702da4ee47ad413981a2000c0e68f94822f14dc9ad8c41026d034602d802f0006045c098813901a230ea09cc02f095648d42c381d9187504c6342802f0e861f7c25592350af2119c36993f90d81045e02d802f06da0734001410b8d0a18ac36982a104a21b0207fcb49174d02ce3a092490b0e4aac20e92348007016c0018f9b027238aa001c0b300b6000c01781f9022e4672059c0b3189a016a059c05b000606dc01791b5235e46f4255853c8007057402d800304523e5c7158f9b043a3e4203bc1b901ce2bc4207836a80070a1c137815d017601cc02d80ff00ee08a40018e9f086a0bc408591b3092a10b40598a48821746dc085880d0ff62b4c805410b9d3e2e9c80540038a2608740018ea51932243c17887490fc2086410b9239178e0ae41b9835706521e8203bc15d2332016c05d807302ba09bc14380ff1d3201dc17884570006467c6d0810b2336125443a8579060e10b42959005249e210460684390ac20dcc1ab870509120934125864482170574098900481ff03fc1098229043a0bc40178f172602042c8d9421d886a0bc40c5851314da1fbc408880d0a621f843fd923907362f1a109cdc31d3d03fe14680ff0c52087207fc02f1d320bc48cf80031e22084c10e80e1244a129425492270f1a09c4139827508ea09341ab867501fe499c6c88a96851b0bc40178fc31e210a1e8da8ea300b602ec0ae919d00aa10d401780730c5a0a1c59288b0850f202440688150eb24924445852f0a6e039c83c4213805e084c788426f8c5e0fcc977421d843a3a820aec05b017609bc14381b3051a3e6c178802903020574912428d80b609bc10e805b01760a1c0d991b904de0a340c08f1a851b00a413c8caf2449084e1ce8b530426489a143c0730b2a0f1c246426f9c5600bc00087410f6a1f745618ea2848312ac21a8bd2841b090423341ab886a083205dc0bb218e02ec0d58f8e84db03bc8e441ab817606ac02d918d02d2462a0d5c1ab07e618b43ce420d978a4c6a0d5c0bb035646320d9c67505a906ae02d802f23220fcc367919310321a7a0cfc059116102ee05d8f650176016c0cf8e2b00521d0492481391f363e5c7ca88ad255e14bc7ad868306421b1a0cfc1cd00b602ec7cb8e2b1f360bc40cf8f9101d221ec0bb8f5a833f00a40cf8ae91f39067e17880290c5e067c7cc8fc3053e3b5a0cfc3f3027502ee0cf805b030e00bc03d87410f3230ac3ef87471056) (ReplayFast.packedGroup 6 0x3a741bb91af1e2a40248d08517004e2d1c2fe8f95187e00045a94071830e020c308805900e2189c0ea86111e26401c0d083ef025501c6308817f00e2010c2168131152208f40ec40719e3a3c5c7738f1b00e2385a0bfd007234e468c8d480711d3501668c481d500860162070c339279a0382095c61102fe11fc0cf82f30a3a30fc5cd818b02561b3a0cfd2031d86009c5fa412b801e11fc179851d172e2e6c6168027025602fc1818e6c82ff18448f58eb50396479c1798d170e82145c443819e8107020c308817f028246820bfc08302fe0fc45d6417f8c22020c7899007234a469c31581890d0e12040bf8035172e017209fc6111e663cc4343818903fa386c09f8f2683b7120411d40838312020c2168059039e0ddc8d891af23563c548d6919717f6120c62f41cf8262073c0ec85871d4a40448dd813f233d07662f48c2d004e3a620e7cf1d1e321e8c7884131a3323c5c0988e9e80b301648c341ab9dea387c79e813f1e5905ee79a8f2f0356386a041c0a90086184401083ef2352469401a8e9b234e46248d08f13200e120417980eb187e1d1c0568b53219605ec41583510466020c22f4035806a073a089c01d0225006613483c90031060e2c4818283a3101c2fc83dc839f009c74d4137805a009c710411d806a009c72340ed806a03b205bc0b7023a2dc41d4412b806a37ca08fcdcf235902ee33880bb0f46374c21040bba5e2210c00e8055026e4bc441c922b0f46073c14580bb0b0e047c09541cf9d4222c48d241cb806a0a3a0e2c02d19be3b420d5c027035506e601380311cc906ae68b81e110560dea065c517019621fa038c58700e105ae1d78151825a081c13040a9815206aa00cc01904d206fc5fe92c302a211bc1a2816a836f259c4e1822b132906ae00c8269037e113c961846f00c5067e06086988317015484b41898302061e00c8269037e2ff49618295060a0d1c0e84181803209a40df86d325860d6c63a410385e6040c8d1831109d502de2658af5023a02dc1be417d8ea62be414481d082f7040c7c9417785ce0cba0b6d1a92346051c8d04169893e149a0b1d1a3200e46a414b91a082bb048c803415184464b0c237805e829f00b40138e36828700d40138ebc82771c6c32841398b0e184409c91b9234e11f40728087037a48da09cc0550a262a9c28491a51086021c09bc1b1037a1d1a073c28b01ce4dc202cd193231601648c68f0f0b0e30b2073c62501cd04c60138298824f021c7554117824647ba089c2070445025615580948217085426a4103a19605ec83841018c5e072a03fc07f019103fe24d870081fb081413140ed804e3b12075cd5d109e0cda073c6751b21038601680271c6502fe01680be80df01bc0af40c984d2113c24b40bf806a0a9203fc26900fd00060168e9d20e643343008549109a12940008f14817718448d340b78bee0e12058c62717c5022e09380c880a300cc0a1401588ae005201dc051000500460088f77000600447b68b2d011600ec07680111ee2000c7b6819506ba0fc47bd8513010e0b4469782591ef1022e00880031eda00ec0ca835d010e0b4416e403b882600440018f6d1efa00ec7b88f43058614547ba92f11086345c0438e26807700447be841300063db41618f75039e0b445214011802200ec89d8123074900ee00880030076022c31581132211022e001803b00224424091910b2226161c7ee80b1220e327c4218087011502c688981232216073c1108e7481172dd473a403b802244641f8803b01de0dc41f8803b005a022c521802d032244e48a88cdf1fdd00ee0089119028200ea045c02d05b901de33d84a08077004401d911880e3345c42192ea808f161c0f3403b807600b4023882303c2448a023c0470075016e6a48378808f00b4521874717d2454c7f788430b4d00ee00882d92235007e1c4803a80030c34000875701c20e745b2822b038a054402340118b4a000e0088003222900460018f6f00ee000c02d8011223a037c88d401180b6000c03b8011003e447431683f3005e01c40b8808b00e618b41f9817100aa41544118beb0df61b9473b875d094a10d405f80e681170154017874718561d0442187df0f32370c85b906104fe454a038c62d07e605c441186428023016c001801f032a00448a184ab226a00bc0458071229211f459c408b80b6000c00f8195228612ac89a802f0e8e20ac08091490cea4db491a847b0af2083494b401180ee015402d8003032a18ac045807b01622c447068c33054e1a1c5f5831d04b6004437b8593072e07dc0cc800f034102c601780df1cfe10d43a3810b10224c6c8a2408b80ee016c0018195005e03a43a388430d0e02c40458beb01be416a058c6d323021b0429783211096416a045c02f01be39fc0d5914480ef000c00f911680e31a1c33a8af303ea34d40b1401f8116007c001911c803f01c40db80c9003e0fbc02d800300ee05b4058911a80ef007c017911b095614f48318537026e190c2178b0e80e3000c03881b7016e3a0477f805b095600bc001873f073a209414d807715e6452205bc05b095600bc00180b70a7a3c0c743839d05362bca05bc73f104a115c29e8392816305a403d4071800606dc88d800300e24472042c4c7041101c602d8c2b110a000c3168fdf224602c40d991210702447a026c2f304b9000e0018f8f009a)))) (q (q (ReplayFast.packedGroup 6 0x1b1c0d185672705016605f80ff0026003c1f9801705460aac00c812d03761b1402c40ff817e00c4009860907e2003c15182ab025a072419181bb032e066205fc3f300f60fbc1f88039017e0c9407ec30907e6167c1f885890f2e276a076c0ed01df0cfc19e83c281db0eb400b83d7025a0e1c02c40e9871e0162073c00f07660ed406a4031857a00ea015c02b00623dfa072c5c305b9007600e828081c701440718f5c809f000400380108007013c00140c186b246c205fd0732316465c07491aa8177143410d87d08173145457d407180e24562058c05522ad02b61a28349044902663418dbc8073001c00081950072446a034c0f100d2077c09440938076440a01cc6110002001c00886dd08ae01c40438e77004e00e4390911f16ba445a01cc0070002115c0438e77004e0f9c258803922424e3c88b40398002001c01c407d80fa048c043814e80fb048c04393cd037101e6454801080eb0004898800723d901c60009119000e46a2035d0bb20ca03a48ab4067843e029a02ec08f22f100e63908010806b00443909134805b011c75440198b3e00d42cb40018002073400c8001005a4dc4145803903c61894350809e805b00b41f8800103220062016c099003300648048019201a0174033801d005a006401c8087200a039409b801d00021b4c341887900e901760218067005a00641f780010c2240b4077800100ba40ca033c019000200e4043806700d63bc4813903d1c9a11fc68b882b04f621e4822406b8072019c04380191dce01ac0138031026e4f3471c406b89020fc444d9025175a024a033c04300730064039402d8032000480d802d202611f4033801d0072021c0728e431e8e04dc5b48c6718ae21b425940678032406c3089015010e390c013901907e23ba45d68147203d00e600c878a805b00643088043202900660358001003200b401c80ad00e2021c070807900ce006203cc6830da6007403ac32f05ce148c3604071803a049c8e991c10a2a21e40f6832f00f2420201cc019005a0fc400080710d1200e2038c0ad0032021c01680e12356465c28a811f003200b403891ab015a465c28a8413000201f40f68ef900ea1c92038c019005a0dd2035c01901720002016c01907e200040c88001003221e4016406790f20002016c019010e019c035802d016200740388027017614543388cdf237502ee000801d233e07b4197906f05ce4604188852f05c2490c95540719d3201c428a80bb0f463a8205dc1c51c6d02c61f8800110f2000405880270176145469781e123c502ee1368587261a4602058ceaf1d4e330c75940ad80860062035c0190256019e00c800110f200640438043005a019c74c80271e22467c0a3919a80cf14545488671035500b600091991d3e345c408886f07fa46ca010c3b30d81006630891a100020064342802103fa00b43089195234a468c23e851510ba14bc42d402d8c561c44145809e8033019c00c8611004201ac0df828b1f2646548d2802d19be468a035c019017e184403391950e8249240b14019804200740008ccf003218448d48021003a000466782f90c22019c035937105fe03f41738069234646542c3851500aa058c927883906a214d43bb81e508320462035c06b23da481c90280ed19bd01ae8d291a319864652033c61105f200848d4800101fe468c02ec01d0d061b4c19783a105ce143497889f50d8100660df8207051601a400c80f1012900d603580f109a6019a010c61123420084000805d0162008402e8611000204fc0ed9195031202b401a8bf4815b02b490040b1843605a433a80b080bb017404cc0010cea18940c0817107761cd40be801304ce4b241ca80f315e50176010861101320172056cebf1a2e0a0a04cc0010302073c28a91a280bb0174010c02107de00043088191234900860548611064a0fbc00080210c2200d4077816c804300841f786cf02f5024e0a3902880ff09a45fe844f115e01fa041c6cf208901f679780871c39007e2278269037e119404c8c208003007c0918000803f007c039c611200d007e00083f30c2246248d3862d03420bcc8d4827d159e145c1768073003e0f0402491a5232a1c0c02a8487102e130c3be8092803f00043089189234e09f431683f3034246a456782ed00e6061c74d801f232a345c243401f8c22061c74d9189234e000413e862d07e606848d48acf004206cc08191a5003e3e4a026c02701590006000808300fa46bc8048131232e14748c58377000200748d6861123420fc404380710d9e46ac74e8f95236201341c090cd110a05cc3bd93b920e501f60988001003a184403e9005200e0fc4367900b2022039c09c407d8002020c308813100020074216817f031e01f400a8071037a02ec8dc8cdf236902ee098842d0c2205fc0c7807d002a000400e8071037a0fc406080bb19be1b3c8dd40c1a5c246ca03ec611234e46948d182f3155a1e8c03e880d018246a20c7d189231e46341f887a30d9e464a0bfd19b230e46748cc919505e60fc459386cf233d04c6000801d0c2204c404891a082631844000801d026202448034131800203fc00e861102620fbc0488611234a469c8d186cf05e6145c59391a8826302448c4412b803a0242041d371031e0a2c1a183050722039c313809e80e3012c0d8405980d23012000c0830c2201640c380712356) (q (ReplayFast.packedGroup 6 0x54200cc019001a000401880130c12003c1f98b4b008a05441db8021063e1b1c2a3804f0346217c369809e809f0fcc2cb40198c121814027804500321bfa027c00d07e218141f98039042a19a4233827709aa0e2c52f81ad02a101160068031169605aa00cc01900730fc430283f3042a19a42e784d4803300c400680130c12005c5a5815100420c7c07982bb01f20f8c0c2400d80620fbc304800f0c0a0fcc00b800d003200e405786690cc22d2c16682ad26860f441db8021075e1b1c0da804f0a8e0c0402b89150746184c09a80f90cee011202bc3f30b2e0fcc00983ef001e068c42f8c19013d013e00c8609006200e405786050cd2198416693430d8e0ab41db81b5075e0f4400683f107e6419407f938300f6119c0e3885f129d00e600680311efe013c00c800f01e2035c30280170cc2015c09e803880af181400c866101e2182400b83eb0d81013e00c92290556003c07880d7006218241f880588073018430b805e8033018c01c80190c12003c302804f01e203540f5866300ae07cc18581050785015e07886090c0a005c33183eb0d7d013e031804f07e600e400c800d0062004c1f7860907e2003c3028017006e2ddc03480671baa2b640a986630d7e2c1c18f852707d603dc02b812d06de0d843e88307132a1f944d38a2912ce0e9c39582b326b1019e1f8800f07e6005c033406987e2003c1f980170a8e019e26a84f309da2c32031c04f07e600e403d8019001a00c41f8860520ca039c7bf8b77038e019c066806280cf182402d83f10c0a0fcc19183ad0cc613c426a85cf166e253a031c6090d8d013e1f9803900f60064006803107a20f641b181190d560fc41f9804f0b9e042c2cf404f87e62cdc034403980320fc430283f3007203e407b80f103f6135452f85cf009e182436c86be809f004c304800f009d00e600c80310c120fc4007803901aa2cbc0f28059817e025a01cc01900720f441e983f107e6004c304800f0c0a198c27884d51baa297c2e7804f87721b1a01cc019002e013c1f083d900722bcc148403987e20fcc009800f0c0a029c276855309aa198c6ea803902bd013e00c800f0c0a005c0278237014606ec33c812c809f006400983ef07e2003c30283f3002e013c26a8dd50b9e12740af81a30cc62d5c0e4404f801e005c27684ef008b019c031403987de182430283f307461bd200cc031002e00641f8800f07e60edc0fd80d30bae06a451d84d4803300c4006801307e2003c1f9801901f203dc07882ad09aa0ebc2e7804f034601ea00cc00d0062004c1f7800f07e6005c05280190be217bc26985cf0a4e00445a581a3075e0d9415681a907c20b240538301093a02ec01c40198cba0034018801307de0fc4007860507e6005c00c8b7726ce2d2c26a806300c213b41a482c90a4e019c09686310c9e0e6402287d10e361f9446d8a1d14521b742e48498803302941f984bf05460aac037801900b202fc09640598c1207d402c406f8026182400781a300de03b40e480b50d81029600b83f3001e0fc4018800d07de01ec165804f014a0aac32e86050252166463692f518aa02ac05184850ca102ae30483f30c9a08dc2f692fb1976217c04f40a59696135427692e30149013e32e829b094a00c4009860509a60abc7bf93430186013a04fc3ef0fa214ac50c40699efe41940f78aa0809f054c8324039934e259c1088980801b00341f882f8801b00e4027800d07e20fcc00c806900f60c2404f80fd018217fc4ed409f87e20c92034c16700d1013e02783cf07a20c04006804f063e0264055404f809e00343048017019e027c06e812d01561b4c3f380ef0e2e094a055c3ef07e214ac21680fb134d027e06783ef001e18141f98017023e04b41c6838f072202ac05180f9013d047e00681198c120c643114103a49e46fa06ec31902ca0372077c3ef001e0fcc3f38c190e2e0e5c58b409f813e127206ec6d90249033e067833101ee037400b826b01de018a067c0f707b6037402783ef001e18141f9801702060b3c16b80a70e361944067849c8207005c06e80f700c603bc16980dd0c0a198a077c3ef001e0fcc16d80a709f61a0424e40dd809e0fbc007860507e6005c06e83db01ee0b1c16482cd00c6029c27a83bb0276127206ec03105590036304800d0db21afc0068017017e03bc19f833d00ca017c07c86d90676013c1ec85650c220372077c6d90c121b0206ec0dd07de0fc45c28c190e3605144db89ad137626cc36f9208817f182405a80ef0d8102d61a5834d078501661f783f3093a14a2006c0310c120fc40078059017e003405a8010801b02fc02c80310c120fc4007800d016b03c406a81e5012f0c8c0cb400d800e02fc02c80310026003c30283f3001a0c8c1d683b503461fc42cb400d800e02fc009860907e2003c0cb800d02be18241f980b50b2d003630483f1032e02fc02c801307de003c00b83cf0d821b1c2b384072706066c293800d012e195c08181b70da610b2081c301000e0fbc30286150da6194c38d842d134e27dc5128a1d0c661ce2006c00d0c322e6205fc05901ce013c05f40e78c120fc400780f10d5603540738196817f0fcc2cf8309020602fc4ed410387e21e5a05fc3f107e617fa02cc03100b2013c5a58317017e03fe018801701fe0ab407b82c9173103fe009860907e2003c1d983b70042) (ReplayFast.packedGroup 6 0x840188005006a046c66780c91d11009e01c8035004200c4001811b2226009c74a8bfd01920bf403f40278062008402280030026001401a809122ee14dc59a8c2522c2046c0138354808b00c401090008073008401891630006004c01c8537006a0084018802d008a01248b0915f00161c0c59a8745057e3a22005c003002614dc01a802100620014005935b2556142c286915b0af210445688085193501260018013007214dc0108031005a073404c915b1fe20c341f492aa808b000c00980390a6e00840188035013605e48ad4039800a00d4048802100a100d600980310162008601080350026015480240358c22000401680030622008401a8039002607743ef800700aa465401081232496004c02a80871d763adc9558b210a5e1db47174039805a0bbc0208002806b004c02a8003002244c412a876d1cf614bc5b94021800200140488611223200b400180350c220014048831103ba0bbc55887df0082090c3bd80211d3500d6002809100e500b6002802d0072024417c402d813a004a013c30d0131004e0188013004e459c000912a804f00c4013802d0027463401380350026012c8d14035804e082a016c045005a012c89d800122e100b6018802d006a45c2022c0311ff600047f440278c22009a016c0130002184401540138026470c107803b22ce001430880912399004e009820f00764572010c005089e2fcc11a806480270ba4001c013008a00b40008057005a01140098003203218440d74003805a000400980032256012c19340038006004c8c6400385de012c001802d000e0084009804d00924812001c02d0006041c02c4021805a01140098003020e0084873805981ea18440c54021805a000402280130042015e02691e702460362010c02d00261e0c0108783005a004c18d8783005a00040228013009a44ec00382ef02960d9c036404d8c2200b2024c36906b21f7c441810f0b410116018801322ba18440ff8013234500b6009802780624572010c611205900668e982ef2069004e00980050122004c02a80030032461c0138001010e041c02a807b004244cc1878e7a8043041c02a800100f6001c5308020804f048c0094021810e001c02a802118621fd43ef80271c8a0da475d4021800e408c75b91f305de0d640264019806202c2009c013005a008400c80550062455c8aa8ff105de01148ad809b01163c146488219244a1eec01487631d120484910404580aa455c0028044802700b4010801900aa00c4002801322b6455c022c1a702ea3a22009c057005a024c0168021003200c40098ff100923a2401480591e0a0dfc022916280b300c401680211fe201548ab809b000a002c080925722c61f5c286858b159e493c0bb9160809301548ab804900aa02a48ab4057805a00e60189154805b184400c4021803218440188c7c8033106c02a8031004246fc6ed819322d2000403a91310b160d641b48acf05de00643ef87db025e143c288879b1052227437581cd23ca2c840758183114a0eac26c81c0804300c40109119231200c4038858b005a401c1ac82ef06d21c3c3ef850d0f36495c9288f12805b468401c800300a244640028007045a009c02b802d23a1015e02c8005045a1624083805705de0d3a02cc005045a001c81980470239015e00382310ea101460189158807300c4010400380a241b402b800300b200e4846804b212900e602c80570006016c01c908b01b2021c01d85891cb2138c832403980b200e202dc05920da016c025818a80b7015c17a80590006422c2368087007639648328027000e290c849405980764b1202bc00500ae1844048907080af00c48324051800a0a040009064809f020401d40458c5e0682017c02f01c5000e0228443008a083c0019064808b1844091907080730154841804b20e100d60ff916a80630014140803a805f02bc01780510046396a015c0352275008600091588033040c8f34017834a028495d8114801f0b8c170869702b60cb2006c18d002e0fcc1f883ef00620034000800f04ca02b41e180591efd003e0278019001e0084078802b01aa0794073402b80420aac0274021809e00c400680010032419430280130c120fc400783f31efe00ac02283b700420ecc07f86c7080e159c046864b0dfe015c2e989db129e282429a81c709ed00ae1f886050032013c304802b075a1b04363856714be152a015c00d000200c400c9065009e0f3c304805f005601842f7816f007207a402d403980020fcc0098609001e181403192e3007215e402b403980023dfc1f980670072167a033c94f1256240c0e3810d1f95018e009800f0c0a1fc40d14061801a000400c803107de017c01587d1002e1b4c030808904d2080a02fc3ef0a56017c36980618c121afa02fc3ef170900ae1f983ef00620034000801920ca00ac0df828b00be45ac8bc8d2f22fd017e1f983f107de1814030805f22d1018601583f107e601848b78ce322e501861f8860507e6017e29b8a15080e19a452f84d480b345748ac915b01be455a027c019001a0004018801307de18241f8800f002e081c0a8804f044e0e3c191819703324554035915c80af1bfc0d1885e8033003c00c80f1012a003400b820702a203a41134019801a006402b82690225015e30483f10c0a0fcc18f86c70cd2198c52f8158809f003400b8207250a))) (q (ReplayFast.packedGroup 5 0x2e41448bca800b003c0008003000a023c01581170246021c00c8b8b1d8e010484d4005801e003400281230002408c0438eb722660bbc124804115be423418681ed002647c40aa8ba8800b003c000843d00f2048c00780871d3a07c415880050f49003600a800d001e007400f8015000e3aec814807d0265007e00a801d0b0e091430093cd094a0ad491a401d800200442688c01222d003e00791570042458c00e8ff122ba145400f867122b500860a0801c803f048c00ec00322b1003e00191590086048c8ad808700ba00363908b8b01c9000e308800d003e456c8ae800322ae0fbc367801c8007000c308800d1fe2457400f915b086a145400783ff22c22034369924925e2141c3b59162803f18b41f9801f001a000c01b861102e245848ae8ff105e6032c832800f22ae022c0d080b722c606cc7bf915f185622141c0400f8006007c17980cb0a2e184463c8ba70efa1f8440683b10ff6003a00fc00d0b9500768b18003005202ca00dc01d00750036006803b04ae000c5de80172006463483691911746032c05e9186801b003400bc03b04ae0a140b8844b0775003601d80030052003480591b505e60082006c03b001a403c6e180812009003601d82571b8e013c2168643177a41ba001c611004e45747f88e890006371c8ab83ef08ca113c00b801f0d9e188430d847b15f200448b182430cd6457c023855522b62ffc64840038c2245747f88dc722ae0034232844f002e000c57c80770c35005e00d8bf3089e15b438f81110d36458c0b08016804f00ec15e8257050a009c72088b50d9e2ef47158ea51cae034474e81cd17123a8a013c03b057a3a7a010c05316a5005e023915a8007000c0e1401380064ad2006c0030019002e0708142800b010c0eb4003a7b6001401a8091004200c401c80170016000c884807f1d15000e0188021002e45840138039006a00b40098003000a14dc019915b013601142278bf300fe1c7c8878353060e1c642b18703182901160098035004200c4019915b0136002c00b9161004e00b40018e3f1d2221fc62983808067009c01a8013008e002c01080311d11002e013800b00620084002803501223fdc0188021002e45840138005006a024401680130006055c28b83b10ef61ddc442883907024bc48b9809b22b5005e0028035012200840188033008a01247fb800302ae046c01a8005199e042404880312302026429781d1080e074c2ea830d06462a6c1d6877f033a1d5c3bb801716650126019800b004d01160138039000a00d4048802100624424005cb35001500ce0138039000a00d404880210062000c0229109006620fc00540458006) (q (ReplayFast.packedGroup 4 0x4624000803b04ae22d400382bd177a00bc00b800500061d043bc8e9b234641c48d381570761001e000803b1aca0c3412b8009057a001400b80070016466474f803f2369002e0038001002e00ec6b2830d04ae002415e8005085a002c751919d004a4e1a005c2f305d6031474c40078002005c01d82570012122c6b2830d057a0014433800720de4bfc83c40079cbe423c85282f3007a2bb2002c001000a001c12a900b201239040069005108e3d14011801b00150036021803a80172f3c521889b271e3bd423e8334800f000c803400580060572000c003000a401c00082ef000205340074001800600140078001223100160078001000a001c7ef80010022002c9c4808e800f003c100800f000a002c000808f002a001c006850d164a3eec72080c70081001e0078005001a0004005808f002a036c2e18149001e0014006800b000e0054000808f07e2170c3388c67048e11f40c88082801b0534178800d001618042528007002a000404793cd026e07b429e9046801b002c9be842f0002023c17785151bde2d843ef801280170034091808700160ccc804400d801a048c04380011cfe00447f3876d279a4f14297905b0f0e0c4454d4013845e0772006c12307ea00048a18087206a0064763824900822b7c84d830d03da4df4009852b060e) (ReplayFast.packedGroup 0 0x2df0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36853 : (runProg 6 (evenMask 217) (s36853,get4 s36853 0) p36853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h21 h50 h51 h57 h67 h74 h85 h89 h105 h110 h114 h116 h119 h123 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s36853 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3618,(R Z7226 u74 74),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z4618 u127 127),(R Z7777 u105 105),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5586 u127 127),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 (R Z2487 u110 110) 112),Z6618,(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3842,(R Z7345 u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨Z1133,Z4799,Z1133,Z1133⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨(R u116 Z2879 116),(R Z6799 u105 105),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z403,Z4102,Z7487,Z403⟩,⟨(R (R Z1354 u74 74) u89 89),Z5065,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2079,(R Z6142 u105 105),Z2079,Z2079⟩,⟨Z3158,Z6956,Z3158,Z3158⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4344,(R Z7615 u105 105),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5217,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2307,(R (R Z6403 u21 21) u85 85),Z2307,Z2307⟩,⟨Z3424,(R Z7096 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z7248 u74 74),(R u65 Z71 65)⟩,⟨Z926,Z4664,Z926,Z926⟩,⟨(R u51 Z1785 51),(R Z5679 u127 127),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6731 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z293,Z3871,Z7376,Z293⟩,⟨(R u119 Z1181 119),Z4861,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1974 u110 110),Z5992,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2979,(R (R Z6824 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z519,Z4154,(R (R Z7509 u21 21) u85 85),Z519⟩,⟨(R u123 Z1406 123),Z5100,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2162,(R Z6194 u74 74),Z2162,Z2162⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z6984 u89 89),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨Z669,Z4434,(R (R Z7652 u21 21) u85 85),Z669⟩,⟨(R u32 Z1577 32),Z5263,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R Z6455 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3452,(R (R Z7121 u89 89) u105 105),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3704,(R (R Z7277 u74 74) u105 105),Z159⟩,⟨(R (R Z988 u67 67) u115 115),(R Z4730 u127 127),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u116 Z1850 116),(R Z5752 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6752 u21 21) u74 74) u85 85),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z325,Z3974,Z7418,Z325⟩,⟨(R u32 Z1219 32),Z4916,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,Z6044,Z2014,Z2014⟩,⟨(R (R u123 (R Z3047 u115 115) 123) u127 127),Z6851,(R (R u123 (R Z3047 u115 115) 123) u127 127),(R (R u123 (R Z3047 u115 115) 123) u127 127)⟩⟩,⟨⟨Z548,Z4214,Z7538,Z548⟩,⟨(R u96 Z1446 96),(R Z5137 u127 127),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u123 Z2225 123),(R (R Z6248 u21 21) u85 85),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z3323,(R Z7038 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R Z721 u110 110),Z4486,(R Z7689 u89 89),(R Z721 u110 110)⟩,⟨(R u32 Z1631 32),Z5305,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3505,(R (R Z7181 u74 74) u105 105),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3761,Z7317,(R Z189 u67 67)⟩,⟨Z1027,Z4757,Z1027,Z1027⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5849 u127 127),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z6774,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z354,Z4038,(R Z7441 u89 89),Z354⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5005,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6090,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3109,(R Z6894 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4274,(R (R Z7575 u21 21) u85 85),Z590⟩,⟨Z1508,(R Z5164 u127 127),Z1508,Z1508⟩,⟨(R u48 Z2261 48),Z6338,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3375,(R Z7061 u105 105),Z3375,Z3375⟩⟩,⟨⟨Z762,(R Z4550 u127 127),(R Z7724 u89 89),Z762⟩,⟨(R u96 Z1652 96),Z5473,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z6542 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3561,(R (R Z7204 u74 74) u89 89),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R (R (R Z7230 u21 21) u74 74) u85 85),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4632,Z7795,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z6643 u105 105),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3854,(R Z7352 u89 89),Z276⟩,⟨Z1139,Z4805,Z1139,Z1139⟩,⟨Z1949,(R Z5962 u74 74),Z1949,Z1949⟩,⟨Z2946,(R (R Z6806 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z4114,Z7492,(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5069,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6158,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3180,Z6963,Z3180,Z3180⟩⟩,⟨⟨Z648,Z4362,(R (R (R Z7634 u21 21) u85 85) u89 89),Z648⟩,⟨(R u96 Z1548 96),Z5236,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,Z6414,Z2313,Z2313⟩,⟨Z3432,(R Z7100 u105 105),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7256 u74 74),(R u1 Z92 1)⟩,⟨Z936,(R Z4672 u127 127),Z936,Z936⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z5707 u127 127),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2713 113),Z6735,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z297,Z3875,Z7396,Z297⟩,⟨(R u119 Z1193 119),Z4873,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1984,(R Z6004 u105 105),Z1984,Z1984⟩,⟨Z2988,(R Z6830 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z529,Z4170,(R Z7514 u89 89),Z529⟩,⟨(R u32 Z1418 32),Z5106,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u110 110),(R Z6202 u74 74),(R (R (R Z2185 u74 74) u105 105) u110 110),(R (R (R Z2185 u74 74) u105 105) u110 110)⟩,⟨Z3264,Z6993,Z3264,Z3264⟩⟩,⟨⟨Z677,Z4446,(R (R Z7659 u21 21) u85 85),Z677⟩,⟨(R u32 Z1581 32),(R Z5267 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R (R Z6459 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,Z7132,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3716,Z7293,(R Z163 u2 2)⟩,⟨Z992,Z4736,Z992,Z992⟩,⟨(R u116 Z1854 116),Z5807,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2775,(R Z6756 u74 74),Z2775,Z2775⟩⟩,⟨⟨Z334,Z3990,(R (R Z7424 u21 21) u85 85),Z334⟩,⟨(R u96 Z1232 96),Z4927,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z6052,Z2018,Z2018⟩,⟨Z3052,Z6858,Z3052,Z3052⟩⟩,⟨⟨Z557,Z4228,(R Z7547 u105 105),Z557⟩,⟨(R u96 Z1456 96),Z5141,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2235 123),(R Z6268 u105 105),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3328,(R Z7043 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z736,Z4502,(R Z7696 u89 89),Z736⟩,⟨(R u32 Z1638 32),Z5342,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),(R (R Z6492 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3515,(R Z7188 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3810,Z7327,(R u65 Z221 65)⟩,⟨(R u116 Z1031 116),Z4761,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1905,Z5864,Z1905,Z1905⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R Z6781 u21 21) u85 85),(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z375,Z4058,Z7452,Z375⟩,⟨Z1310,Z5023,Z1310,Z1310⟩,⟨(R u48 Z2048 48),Z6110,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6906 u74 74) u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z601,Z4290,Z7588,Z601⟩,⟨(R Z1516 u85 85),(R Z5177 u127 127),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2275 112),Z6352,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3385,(R Z7075 u105 105),Z3385,Z3385⟩⟩,⟨⟨Z766,Z4566,Z7736,Z766⟩,⟨(R u96 Z1656 96),(R Z5493 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),Z6560,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3575,(R (R Z7208 u74 74) u105 105),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R (R (R Z7237 u21 21) u74 74) u85 85),(R u65 Z31 65)⟩,⟨Z894,(R Z4646 u127 127),Z7809,Z894⟩,⟨(R Z1763 u114 114),Z5633,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6714 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z283,Z3861,Z7359,Z283⟩,⟨(R Z1143 u85 85),Z4817,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1956,Z5974,Z1956,Z1956⟩,⟨Z2965,Z6813,Z2965,Z2965⟩⟩,⟨⟨Z478,Z4126,Z7498,Z478⟩,⟨Z1374,Z5077,Z1374,Z1374⟩,⟨Z2143,(R Z6174 u74 74),Z2143,Z2143⟩,⟨Z3189,(R (R Z6972 u21 21) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z654,Z4390,(R (R (R Z7640 u21 21) u85 85) u89 89),Z654⟩,⟨(R u96 Z1558 96),Z5247,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,(R Z6424 u105 105),Z2319,Z2319⟩,⟨Z3437,(R (R Z7108 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,(R Z7262 u74 74),(R u1 Z102 1)⟩,⟨(R u51 Z946 51),(R Z4690 u127 127),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1819,Z5727,Z1819,Z1819⟩,⟨Z2734,Z6739,Z2734,Z2734⟩⟩,⟨⟨Z305,Z3879,Z7402,Z305⟩,⟨(R u32 Z1203 32),(R Z4903 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2001 u55 55),Z6026,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2996 u114 114),(R Z6836 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z534 u9 9),Z4182,Z7522,(R Z534 u9 9)⟩,⟨(R u32 Z1425 32),Z5116,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2191,(R Z6216 u74 74),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7002 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z692,Z4458,(R (R Z7666 u21 21) u85 85),Z692⟩,⟨(R u96 Z1601 96),Z5279,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3465,Z7151,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z180,Z3733,Z7304,Z180⟩,⟨(R Z1014 u52 52),Z4745,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1863 116),(R Z5813 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2782 u114 114),(R Z6763 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z342,Z4006,(R (R Z7429 u21 21) u85 85),Z342⟩,⟨(R u96 Z1241 96),Z4957,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2022 119),(R Z6058 u89 89),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3078 u52 52),Z6877,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z563 u67 67),Z4238,Z7560,(R Z563 u67 67)⟩,⟨Z1466,Z5146,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6290,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3337,(R Z7048 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z740,Z4514,(R Z7704 u89 89),Z740⟩,⟨(R u96 Z1644 96),Z5375,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R (R Z6506 u89 89) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3533,(R Z7193 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3823,(R (R Z7334 u21 21) u85 85),(R u65 Z233 65)⟩,⟨Z1095,(R Z4767 u127 127),Z1095,Z1095⟩,⟨Z1918,(R Z5870 u127 127),Z1918,Z1918⟩,⟨(R (R Z2865 u52 52) u55 55),Z6790,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z380,Z4074,Z7458,Z380⟩,⟨Z1316,(R Z5056 u127 127),Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z6120,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3150,(R Z6912 u74 74),Z3150,Z3150⟩⟩,⟨⟨Z616,(R Z4310 u127 127),(R Z7598 u105 105),Z616⟩,⟨(R u32 Z1520 32),(R Z5186 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6366,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3395,Z7085,Z3395,Z3395⟩⟩,⟨⟨Z772,Z4582,Z7745,Z772⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5507 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2474 112),(R Z6574 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3654,(R (R (R Z7241 u74 74) u89 89) u105 105),(R u65 Z64 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4656,Z7847,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1773 51),(R Z5649 u127 127),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 Z2674 116),(R Z6720 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z289,Z3866,Z7369,Z289⟩,⟨Z1147,Z4840,Z1147,Z1147⟩,⟨Z1966,(R (R Z5983 u21 21) u85 85),Z1966,Z1966⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6819 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4142,(R (R Z7503 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u123 Z1396 123),Z5093,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2151,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2151,Z2151⟩,⟨(R Z3205 u110 110),(R (R Z6977 u21 21) u85 85),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z665,(R Z4418 u127 127),(R (R (R Z7645 u21 21) u85 85) u105 105),Z665⟩,⟨Z1572,Z5259,Z1572,Z1572⟩,⟨(R (R Z2343 u105 105) u110 110),(R (R (R Z6450 u21 21) u85 85) u89 89),(R (R Z2343 u105 105) u110 110),(R (R Z2343 u105 105) u110 110)⟩,⟨Z3446,(R (R Z7113 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z146,Z3697,(R Z7269 u74 74),Z146⟩,⟨Z967,(R Z4718 u127 127),Z967,Z967⟩,⟨(R Z1844 u52 52),Z5744,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2754,(R Z6748 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z320,Z3883,Z7410,Z320⟩,⟨(R u32 Z1212 32),Z4910,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,(R Z6036 u74 74),Z2007,Z2007⟩,⟨(R u123 Z3029 123),Z6843,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩,⟨⟨Z541,Z4198,Z7530,Z541⟩,⟨(R u32 Z1432 32),(R Z5126 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u59 59),Z6234,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3317,Z7013,Z3317,Z3317⟩⟩,⟨⟨Z697,(R Z4466 u127 127),(R (R Z7679 u21 21) u85 85),Z697⟩,⟨(R Z1624 u127 127),Z5293,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2403 48),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7175 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z185,Z3756,Z7310,Z185⟩,⟨(R u116 Z1022 116),Z4753,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1873,(R Z5834 u127 127),Z1873,Z1873⟩,⟨(R u119 Z2816 119),Z6769,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z349 u67 67),Z4022,(R Z7435 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1247 96),Z4984,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z6074 u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R u116 Z3087 116) 123),(R Z6890 u89 89),(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z568,Z4258,(R (R Z7569 u21 21) u85 85),Z568⟩,⟨Z1485,Z5157,Z1485,Z1485⟩,⟨(R u48 Z2254 48),Z6314,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨Z747,Z4534,(R Z7711 u89 89),Z747⟩,⟨(R u96 Z1648 96),Z5436,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2456 48),Z6534,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3555,(R Z7199 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z261,Z3829,(R (R Z7340 u21 21) u85 85),Z261⟩,⟨Z1114,Z4775,Z1114,Z1114⟩,⟨Z1923,Z5879,Z1923,Z1923⟩,⟨(R u119 Z2870 119),(R Z6795 u89 89),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z392,Z4086,(R Z7469 u105 105),Z392⟩,⟨Z1329,Z5060,Z1329,Z1329⟩,⟨(R u112 Z2071 112),(R Z6126 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3154 u127 127),Z6924,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z622,Z4330,(R Z7605 u105 105),Z622⟩,⟨(R u32 Z1530 32),Z5198,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z6384,Z2295,Z2295⟩,⟨Z3417,Z7090,Z3417,Z3417⟩⟩,⟨⟨Z777,Z4602,Z7760,Z777⟩,⟨(R (R Z1733 u33 33) u50 50),Z5540,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2482 112),Z6592,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3614,(R Z7219 u74 74),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z4620 u127 127),(R Z7779 u105 105),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,(R Z5597 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z6628,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3847,(R (R Z7346 u89 89) u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1134,Z4800,Z1134,Z1134⟩,⟨Z1943,Z5955,Z1943,Z1943⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6801,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z404,Z4104,(R (R Z7489 u21 21) u85 85),Z404⟩,⟨(R Z1355 u89 89),Z5066,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2084,(R Z6143 u105 105),Z2084,Z2084⟩,⟨Z3163,Z6958,Z3163,Z3163⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4346,(R Z7617 u105 105),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R Z5221 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,(R (R Z6404 u21 21) u85 85),Z2308,Z2308⟩,⟨Z3425,Z7097,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R Z7249 u74 74),(R u1 Z89 1)⟩,⟨(R Z932 u114 114),Z4666,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R Z1787 u33 33),(R Z5692 u127 127),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6732,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z294,Z3872,(R Z7378 u105 105),Z294⟩,⟨(R u119 Z1184 119),(R Z4867 u127 127),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1976 u110 110),Z5994,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2982,(R (R Z6826 u21 21) u85 85),Z2982,Z2982⟩⟩,⟨⟨Z520,Z4158,(R (R Z7511 u21 21) u85 85),Z520⟩,⟨(R Z1407 u89 89),(R Z5101 u127 127),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2176,(R Z6198 u74 74),Z2176,Z2176⟩,⟨(R Z3234 u59 59),(R (R Z6985 u89 89) u105 105),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z670,Z4438,(R (R (R Z7653 u21 21) u85 85) u105 105),Z670⟩,⟨(R u32 Z1578 32),Z5264,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R (R Z6456 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3454,Z7128,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3706,(R Z7284 u74 74),Z160⟩,⟨Z989,(R Z4732 u127 127),Z989,Z989⟩,⟨Z1851,(R Z5785 u127 127),Z1851,Z1851⟩,⟨Z2769,(R (R Z6753 u74 74) u89 89),Z2769,Z2769⟩⟩,⟨⟨(R Z326 u5 5),Z3978,Z7420,(R Z326 u5 5)⟩,⟨(R u32 Z1221 32),(R Z4920 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2015 119),Z6046,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u123 (R Z3049 u115 115) 123),Z6853,(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z550,Z4218,(R Z7539 u105 105),Z550⟩,⟨(R u96 Z1450 96),Z5138,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2232 123),(R Z6252 u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3325,(R Z7039 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4488,(R (R Z7690 u89 89) u105 105),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1632 32),(R Z5306 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2408 48),(R (R Z6484 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,(R Z7183 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3762,Z7319,(R Z190 u67 67)⟩,⟨(R u116 Z1028 116),Z4758,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1899,(R Z5852 u127 127),Z1899,Z1899⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6776,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z356,(R Z4046 u127 127),(R Z7443 u89 89),Z356⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5007,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6100,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R Z6903 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z591,Z4278,(R (R Z7577 u21 21) u85 85),Z591⟩,⟨(R (R Z1513 u85 85) u89 89),Z5167,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6346,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3378,Z7069,Z3378,Z3378⟩⟩,⟨⟨Z763,Z4554,(R Z7726 u89 89),Z763⟩,⟨(R u96 Z1653 96),Z5476,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R Z6544 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3564,(R Z7205 u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4634,(R Z7798 u105 105),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1759 u114 114),Z5610,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2519 113),(R Z6652 u105 105),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z3858,Z7353,Z277⟩,⟨Z1140,Z4807,Z1140,Z1140⟩,⟨Z1950,(R Z5964 u74 74),Z1950,Z1950⟩,⟨Z2958,Z6809,Z2958,Z2958⟩⟩,⟨⟨Z471,(R Z4118 u127 127),Z7493,Z471⟩,⟨(R Z1359 u74 74),Z5070,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6168,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3181,(R Z6964 u105 105),Z3181,Z3181⟩⟩,⟨⟨Z650,(R Z4366 u127 127),(R (R (R Z7635 u21 21) u85 85) u89 89),Z650⟩,⟨(R u96 Z1549 96),Z5237,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2314,Z6415,Z2314,Z2314⟩,⟨Z3433,Z7102,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3670,(R Z7257 u74 74),(R u1 Z99 1)⟩,⟨Z941,Z4674,Z941,Z941⟩,⟨(R (R Z1815 u67 67) u115 115),Z5712,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z6736 u21 21) u85 85),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z298,Z3876,(R (R Z7399 u21 21) u85 85),Z298⟩,⟨(R u119 Z1194 119),(R Z4875 u127 127),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1990,Z6012,Z1990,Z1990⟩,⟨Z2991,(R Z6831 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z530,Z4172,(R (R Z7515 u89 89) u105 105),Z530⟩,⟨(R u32 Z1419 32),Z5107,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u110 110),(R (R Z6205 u74 74) u105 105),(R (R (R Z2187 u74 74) u105 105) u110 110),(R (R (R Z2187 u74 74) u105 105) u110 110)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6994 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z4450,(R (R (R Z7660 u21 21) u85 85) u105 105),Z678⟩,⟨(R u32 Z1582 32),Z5272,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z6460 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,Z7137,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3719,(R (R Z7295 u21 21) u85 85),(R Z164 u2 2)⟩,⟨Z1001,Z4740,Z1001,Z1001⟩,⟨(R u116 Z1856 116),Z5809,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2776,(R (R Z6757 u74 74) u105 105),Z2776,Z2776⟩⟩,⟨⟨Z335,Z3994,(R (R Z7425 u21 21) u85 85),Z335⟩,⟨(R u96 Z1235 96),Z4930,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2019 119),(R (R Z6053 u21 21) u85 85),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3073 u52 52) u59 59),Z6860,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R Z559 u67 67),Z4230,(R Z7549 u105 105),(R Z559 u67 67)⟩,⟨(R u96 Z1457 96),Z5143,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2237 u105 105),Z6274,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3331,(R Z7044 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4506,(R Z7697 u89 89),Z737⟩,⟨(R u32 Z1639 32),Z5345,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2427,(R Z6494 u89 89),Z2427,Z2427⟩,⟨Z3527,(R Z7189 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3813,Z7331,(R u65 Z225 65)⟩,⟨(R u116 Z1034 116),Z4762,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1906,(R Z5865 u127 127),Z1906,Z1906⟩,⟨Z2840,(R Z6782 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z377,Z4062,Z7453,Z377⟩,⟨Z1313,(R Z5028 u127 127),Z1313,Z1313⟩,⟨(R u48 Z2050 48),Z6112,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6908 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4298,(R Z7590 u105 105),(R Z612 u74 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5183,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3392,Z7079,Z3392,Z3392⟩⟩,⟨⟨Z767,Z4570,Z7738,Z767⟩,⟨(R u96 Z1657 96),Z5501,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z6566,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3577,(R Z7210 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7238 u74 74) u89 89),(R u65 Z32 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4650,Z7811,(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u116 Z2671 116),Z6717,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z286,Z3862,Z7361,Z286⟩,⟨(R Z1144 u85 85),Z4828,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨(R (R Z2967 u50 50) u57 57),Z6815,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4130,Z7500,(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1385 u59 59),Z5078,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨Z2144,(R Z6178 u74 74),Z2144,Z2144⟩,⟨Z3191,(R (R Z6973 u21 21) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z657,Z4394,(R (R (R Z7642 u21 21) u85 85) u89 89),Z657⟩,⟨(R u96 Z1559 96),Z5253,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2337,Z6430,Z2337,Z2337⟩,⟨Z3439,(R (R Z7109 u21 21) u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R Z7264 u74 74),(R u1 Z103 1)⟩,⟨(R u51 Z954 51),Z4702,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1820,(R Z5731 u127 127),Z1820,Z1820⟩,⟨Z2748,Z6740,Z2748,Z2748⟩⟩,⟨⟨Z308,Z3880,Z7403,Z308⟩,⟨(R u32 Z1206 32),Z4904,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2002 u55 55),Z6030,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2997 u114 114),(R Z6838 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),(R Z4186 u127 127),Z7523,(R Z536 u9 9)⟩,⟨(R u32 Z1426 32),Z5117,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2193,(R Z6222 u74 74),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7004,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z693,Z4460,(R (R (R Z7668 u21 21) u85 85) u105 105),Z693⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3467,(R Z7153 u105 105),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z181,Z3735,Z7306,Z181⟩,⟨(R Z1015 u52 52),(R Z4750 u127 127),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1864 116),Z5814,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2783 u114 114),Z6764,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z346,Z4010,(R (R Z7431 u21 21) u85 85),Z346⟩,⟨(R u96 Z1242 96),Z4969,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2023 119),Z6062,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u123 (R u116 Z3080 116) 123),Z6882,(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨(R Z564 u67 67),Z4246,Z7565,(R Z564 u67 67)⟩,⟨Z1472,(R Z5147 u127 127),Z1472,Z1472⟩,⟨(R u48 Z2248 48),(R (R Z6301 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3339,(R Z7050 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z741,Z4522,(R (R Z7705 u89 89) u105 105),Z741⟩,⟨(R u96 Z1645 96),(R Z5414 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6514 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3540,(R Z7194 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3826,(R (R Z7335 u21 21) u85 85),(R u65 Z238 65)⟩,⟨Z1107,Z4769,Z1107,Z1107⟩,⟨Z1919,(R Z5871 u127 127),Z1919,Z1919⟩,⟨(R Z2866 u52 52),Z6792,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z383,Z4078,Z7460,Z383⟩,⟨Z1317,Z5057,Z1317,Z1317⟩,⟨(R u112 Z2065 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3151,(R Z6914 u74 74),Z3151,Z3151⟩⟩,⟨⟨(R Z617 u74 74),Z4314,Z7600,(R Z617 u74 74)⟩,⟨(R u32 Z1521 32),(R Z5189 u127 127),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6368,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3397,Z7086,Z3397,Z3397⟩⟩,⟨⟨Z773,(R Z4586 u127 127),Z7747,Z773⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2475 112),(R Z6576 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3591,(R (R Z7216 u74 74) u89 89),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3656,(R (R Z7243 u74 74) u89 89),(R u65 Z65 65)⟩,⟨Z920,Z4658,Z920,Z920⟩,⟨(R u51 Z1775 51),(R Z5652 u127 127),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6722,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z290,Z3868,(R Z7370 u105 105),Z290⟩,⟨Z1148,(R Z4848 u127 127),Z1148,Z1148⟩,⟨Z1969,(R Z5986 u89 89),Z1969,Z1969⟩,⟨Z2975,(R (R Z6820 u21 21) u85 85),Z2975,Z2975⟩⟩,⟨⟨Z512,Z4146,(R (R Z7504 u21 21) u85 85),Z512⟩,⟨Z1403,Z5094,Z1403,Z1403⟩,⟨Z2154,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2154,Z2154⟩,⟨(R Z3207 u110 110),(R (R Z6979 u21 21) u85 85),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z666,Z4422,(R (R Z7647 u21 21) u85 85),Z666⟩,⟨(R u32 Z1573 32),Z5260,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2344 u105 105) u110 110),(R (R (R Z6452 u21 21) u85 85) u89 89),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨Z3447,(R (R Z7115 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z147,Z3699,(R Z7271 u74 74),Z147⟩,⟨(R Z984 u115 115),(R Z4720 u127 127),(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6749 u74 74),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z321 u5 5),Z3884,(R (R Z7411 u21 21) u85 85),(R Z321 u5 5)⟩,⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2009 119),Z6038,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u123 Z3035 123),Z6847,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z542,Z4202,(R Z7532 u105 105),Z542⟩,⟨(R u96 Z1440 96),Z5127,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2214 u59 59),Z6238,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3318,(R Z7017 u105 105),Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4468 u127 127),(R (R Z7681 u21 21) u85 85),Z705⟩,⟨(R u32 Z1628 32),Z5298,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z186,Z3758,Z7312,Z186⟩,⟨Z1023,Z4754,Z1023,Z1023⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z5837 u127 127),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 Z2817 119),Z6770,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4024,(R Z7436 u89 89),(R Z351 u67 67)⟩,⟨Z1250,Z4986,Z1250,Z1250⟩,⟨(R u48 Z2035 48),(R Z6076 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z3092 116),Z6891,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z580,Z4262,(R (R Z7570 u21 21) u85 85),Z580⟩,⟨Z1489,Z5158,Z1489,Z1489⟩,⟨(R u48 Z2255 48),Z6320,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3355,(R (R Z7056 u21 21) u85 85),Z3355,Z3355⟩⟩,⟨⟨Z748,Z4536,(R (R Z7713 u89 89) u105 105),Z748⟩,⟨(R u96 Z1649 96),(R Z5453 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6535,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3557,(R Z7201 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z262,Z3830,(R (R Z7342 u21 21) u85 85),Z262⟩,⟨Z1115,Z4778,Z1115,Z1115⟩,⟨Z1924,(R (R Z5907 u21 21) u85 85),Z1924,Z1924⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6796,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z395,Z4090,(R Z7471 u105 105),Z395⟩,⟨Z1333,Z5062,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6134,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3155 u127 127),Z6929,(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨Z628,Z4334,Z7609,Z628⟩,⟨(R u32 Z1531 32),Z5203,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2302,Z6390,Z2302,Z2302⟩,⟨Z3418,Z7092,Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R Z7769 u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5541 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2483 112),Z6598,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3615,(R (R Z7220 u74 74) u105 105),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R (R Z7228 u21 21) u74 74) u85 85),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4626,(R Z7781 u105 105),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1751,Z5602,Z1751,Z1751⟩,⟨(R u113 Z2516 113),(R Z6636 u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3848,(R Z7348 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1137,Z4801,Z1137,Z1137⟩,⟨Z1946,Z5956,Z1946,Z1946⟩,⟨(R u113 Z2924 113),Z6803,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z405,Z4106,(R Z7490 u89 89),Z405⟩,⟨(R (R Z1356 u74 74) u89 89),Z5067,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6150,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3164,(R (R Z6959 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z645,Z4354,Z7626,Z645⟩,⟨(R u96 Z1546 96),Z5224,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z6412,Z2310,Z2310⟩,⟨Z3427,Z7098,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,(R (R Z7250 u74 74) u105 105),(R u1 Z90 1)⟩,⟨(R Z933 u114 114),Z4668,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1796,(R Z5704 u127 127),Z1796,Z1796⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6733,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z295,Z3873,(R Z7380 u105 105),Z295⟩,⟨Z1191,Z4868,Z1191,Z1191⟩,⟨Z1977,Z5998,Z1977,Z1977⟩,⟨Z2984,(R (R Z6828 u21 21) u85 85),Z2984,Z2984⟩⟩,⟨⟨Z521,Z4162,(R Z7512 u89 89),Z521⟩,⟨Z1413,Z5104,Z1413,Z1413⟩,⟨(R (R Z2183 u105 105) u110 110),(R Z6200 u74 74),(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩,⟨(R Z3235 u55 55),(R Z6989 u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z671,Z4442,(R (R Z7655 u21 21) u85 85),Z671⟩,⟨(R u32 Z1579 32),Z5265,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R (R Z6457 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3455,Z7129,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3708,(R Z7286 u74 74),Z161⟩,⟨Z990,Z4733,Z990,Z990⟩,⟨(R u116 Z1852 116),(R Z5788 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2770,(R Z6754 u74 74),Z2770,Z2770⟩⟩,⟨⟨Z329,Z3982,Z7422,Z329⟩,⟨Z1224,Z4924,Z1224,Z1224⟩,⟨Z2016,Z6048,Z2016,Z2016⟩,⟨(R (R u123 (R Z3050 u115 115) 123) u127 127),Z6855,(R (R u123 (R Z3050 u115 115) 123) u127 127),(R (R u123 (R Z3050 u115 115) 123) u127 127)⟩⟩,⟨⟨Z551,Z4222,Z7543,Z551⟩,⟨(R u96 Z1451 96),Z5139,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,Z6254,Z2233,Z2233⟩,⟨Z3326,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4490,(R Z7692 u89 89),Z724⟩,⟨(R u32 Z1633 32),(R Z5309 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),(R (R Z6489 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3512,(R Z7185 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3763,(R (R Z7320 u21 21) u85 85),(R Z191 u67 67)⟩,⟨Z1029,Z4759,Z1029,Z1029⟩,⟨Z1900,(R Z5859 u127 127),Z1900,Z1900⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6778,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z359,Z4050,Z7445,Z359⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5014,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),(R Z6102 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z6904 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z599,Z4282,(R Z7580 u89 89),Z599⟩,⟨(R (R Z1514 u85 85) u89 89),Z5173,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z6348,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3380,(R (R Z7070 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z764,Z4556,Z7733,Z764⟩,⟨(R u96 Z1654 96),(R Z5480 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),Z6552,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3566,(R Z7206 u74 74),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R (R (R Z7233 u21 21) u74 74) u85 85),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4638,(R Z7800 u105 105),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1761 u114 114),Z5618,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u113 Z2520 113),Z6680,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z281,Z3859,Z7354,Z281⟩,⟨Z1141,Z4810,Z1141,Z1141⟩,⟨Z1951,Z5966,Z1951,Z1951⟩,⟨Z2959,Z6810,Z2959,Z2959⟩⟩,⟨⟨Z472,Z4122,(R Z7494 u105 105),Z472⟩,⟨Z1360,Z5071,Z1360,Z1360⟩,⟨Z2136,(R Z6170 u74 74),Z2136,Z2136⟩,⟨Z3182,Z6966,Z3182,Z3182⟩⟩,⟨⟨Z651,Z4370,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z651⟩,⟨(R u96 Z1556 96),Z5240,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2315,Z6418,Z2315,Z2315⟩,⟨Z3434,Z7106,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,(R (R Z7258 u74 74) u105 105),(R u1 Z100 1)⟩,⟨Z944,Z4682,Z944,Z944⟩,⟨(R (R Z1817 u67 67) u115 115),Z5720,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6737 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z299,Z3877,(R Z7400 u89 89),Z299⟩,⟨(R Z1195 u85 85),(R Z4900 u127 127),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1992,Z6018,Z1992,Z1992⟩,⟨(R Z2993 u114 114),(R (R Z6832 u89 89) u105 105),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z531,Z4174,(R Z7517 u89 89),Z531⟩,⟨(R u32 Z1420 32),Z5110,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6206 u74 74) u105 105),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7000,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z4452,(R (R Z7662 u21 21) u85 85),Z679⟩,⟨(R u96 Z1599 96),Z5277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3463,(R Z7138 u105 105),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3721,(R Z7300 u105 105),(R Z165 u2 2)⟩,⟨Z1003,Z4741,Z1003,Z1003⟩,⟨(R u116 Z1858 116),(R Z5810 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2780,(R Z6759 u74 74),Z2780,Z2780⟩⟩,⟨⟨Z336,Z3998,(R (R Z7426 u21 21) u85 85),Z336⟩,⟨(R u96 Z1236 96),Z4932,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2020 119),(R (R Z6054 u21 21) u85 85),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3075 u59 59),(R Z6868 u105 105),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z560 u67 67),Z4234,(R Z7551 u105 105),(R Z560 u67 67)⟩,⟨(R u96 Z1458 96),Z5144,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨Z3333,(R Z7045 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z738,(R Z4510 u127 127),(R (R Z7698 u89 89) u105 105),Z738⟩,⟨(R u32 Z1642 32),(R Z5362 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),(R Z6498 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3528,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3816,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u65 Z227 65)⟩,⟨(R u116 Z1035 116),Z4763,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1907,Z5866,Z1907,Z1907⟩,⟨(R (R Z2862 u52 52) u55 55),Z6784,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z378,Z4066,(R Z7454 u105 105),Z378⟩,⟨Z1314,(R Z5053 u127 127),Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z6114,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3137,(R Z6909 u74 74),Z3137,Z3137⟩⟩,⟨⟨(R Z613 u74 74),Z4302,Z7594,(R Z613 u74 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5184,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3393,Z7082,Z3393,Z3393⟩⟩,⟨⟨Z768,Z4574,Z7740,Z768⟩,⟨(R u96 Z1658 96),(R Z5502 u127 127),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6570,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3578,(R Z7212 u74 74),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3644,(R (R Z7239 u74 74) u89 89),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4652,(R Z7826 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5641,Z1770,Z1770⟩,⟨(R u116 Z2672 116),Z6718,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z287,Z3863,Z7362,Z287⟩,⟨(R Z1145 u85 85),Z4831,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1960,(R (R Z5981 u21 21) u85 85),Z1960,Z1960⟩,⟨(R (R Z2968 u50 50) u57 57),Z6817,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4134,(R (R (R Z7501 u21 21) u85 85) u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨Z1394,Z5083,Z1394,Z1394⟩,⟨Z2145,(R Z6182 u74 74),Z2145,Z2145⟩,⟨Z3193,(R (R Z6974 u21 21) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z659,Z4396,(R (R Z7643 u21 21) u85 85),Z659⟩,⟨(R u96 Z1560 96),(R Z5257 u127 127),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2341,Z6440,Z2341,Z2341⟩,⟨Z3443,(R (R Z7110 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R (R Z7265 u74 74) u105 105),(R u1 Z104 1)⟩,⟨(R u51 Z956 51),(R Z4706 u127 127),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨Z2749,Z6745,Z2749,Z2749⟩⟩,⟨⟨Z309,Z3881,(R Z7404 u105 105),Z309⟩,⟨(R u32 Z1209 32),Z4906,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,(R Z6034 u74 74),Z2004,Z2004⟩,⟨(R Z2998 u114 114),Z6839,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z538 u9 9),Z4190,(R Z7524 u105 105),(R Z538 u9 9)⟩,⟨(R u32 Z1430 32),Z5120,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2202,(R Z6224 u74 74),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7008,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z694,Z4462,(R (R (R Z7670 u21 21) u85 85) u105 105),Z694⟩,⟨(R u96 Z1604 96),(R Z5284 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,(R (R (R Z6465 u21 21) u85 85) u105 105),Z2401,Z2401⟩,⟨Z3488,(R Z7155 u105 105),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z182,Z3737,(R (R Z7308 u21 21) u85 85),Z182⟩,⟨Z1018,Z4751,Z1018,Z1018⟩,⟨Z1866,(R Z5815 u127 127),Z1866,Z1866⟩,⟨(R Z2785 u114 114),Z6766,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4014,(R (R Z7433 u21 21) u85 85),(R Z347 u67 67)⟩,⟨(R u96 Z1244 96),Z4980,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨(R u123 Z3081 123),(R Z6884 u74 74),(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z565,(R Z4250 u127 127),(R (R (R Z7567 u21 21) u85 85) u89 89),Z565⟩,⟨Z1478,Z5150,Z1478,Z1478⟩,⟨(R u48 Z2249 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,(R Z7052 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z742,Z4526,(R Z7707 u89 89),Z742⟩,⟨(R u96 Z1646 96),(R Z5417 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R Z6516 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3546,(R (R Z7195 u74 74) u105 105),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3827,(R (R (R Z7336 u21 21) u85 85) u105 105),(R Z244 u85 85)⟩,⟨Z1112,Z4773,Z1112,Z1112⟩,⟨Z1920,(R Z5872 u127 127),Z1920,Z1920⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6793,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z389,Z4080,(R Z7461 u105 105),Z389⟩,⟨Z1324,Z5058,Z1324,Z1324⟩,⟨(R u112 Z2067 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3152 u127 127),(R Z6916 u74 74),(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨Z618,Z4318,Z7602,Z618⟩,⟨(R u32 Z1522 32),(R Z5192 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6370,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3399,Z7087,Z3399,Z3399⟩⟩,⟨⟨Z774,Z4594,(R Z7749 u105 105),Z774⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u112 Z2476 112),Z6584,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3595,(R Z7217 u74 74),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3658,(R (R Z7245 u74 74) u89 89),(R u65 Z67 65)⟩,⟨Z921,Z4660,Z921,Z921⟩,⟨(R u51 Z1782 51),Z5658,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6723,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z291,Z3869,Z7372,Z291⟩,⟨(R (R Z1174 u21 21) u55 55),Z4854,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R Z1971 u110 110),(R Z5988 u89 89),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2976,(R (R Z6821 u21 21) u85 85),Z2976,Z2976⟩⟩,⟨⟨Z517,Z4148,(R (R (R Z7505 u21 21) u85 85) u105 105),Z517⟩,⟨(R u123 Z1404 123),Z5095,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2156,(R (R Z6190 u74 74) u89 89),Z2156,Z2156⟩,⟨(R Z3208 u110 110),(R (R Z6981 u21 21) u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z667,Z4426,(R (R Z7649 u21 21) u85 85),Z667⟩,⟨(R u32 Z1575 32),Z5261,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2345 u110 110),(R (R Z6453 u21 21) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3449,(R (R Z7117 u21 21) u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z150,Z3701,(R (R Z7273 u74 74) u105 105),Z150⟩,⟨(R (R Z985 u67 67) u115 115),Z4722,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u116 Z1847 116),(R Z5746 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6750 u74 74),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z322 u5 5),Z3885,Z7415,(R Z322 u5 5)⟩,⟨(R u32 Z1216 32),Z4912,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6040,Z2010,Z2010⟩,⟨(R u123 Z3041 123),Z6848,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z544,Z4210,Z7534,Z544⟩,⟨(R u96 Z1444 96),Z5128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u123 Z2223 123),(R (R Z6245 u21 21) u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z3319,Z7030,Z3319,Z3319⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4470,(R (R Z7686 u21 21) u85 85),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1629 32),Z5303,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2405 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3496,(R Z7178 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z187,Z3759,(R Z7313 u105 105),Z187⟩,⟨(R u116 Z1024 116),Z4755,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5845,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2823 119),Z6771,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4030,(R (R Z7437 u89 89) u105 105),(R Z352 u67 67)⟩,⟨Z1255,Z4992,Z1255,Z1255⟩,⟨(R u48 Z2038 48),Z6082,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,Z6892,Z3105,Z3105⟩⟩,⟨⟨Z586,Z4266,(R (R (R Z7571 u21 21) u85 85) u105 105),Z586⟩,⟨(R Z1490 u21 21),Z5160,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),(R Z6322 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3359,Z7059,Z3359,Z3359⟩⟩,⟨⟨Z749,Z4542,(R (R Z7715 u89 89) u105 105),Z749⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6536,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3559,(R Z7202 u74 74),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z263,Z3831,(R Z7343 u89 89),Z263⟩,⟨(R Z1119 u21 21),Z4779,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1930,Z5934,Z1930,Z1930⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6797,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z400,Z4094,Z7480,Z400⟩,⟨Z1348,Z5063,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z6138,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3156,(R (R Z6947 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z634,Z4338,Z7611,Z634⟩,⟨(R u32 Z1532 32),Z5211,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2304,(R (R Z6401 u21 21) u85 85),Z2304,Z2304⟩,⟨Z3420,Z7094,Z3420,Z3420⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,Z7773,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z5580 u127 127),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2484 112),(R Z6602 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,(R Z7222 u74 74),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R (R (R Z7229 u21 21) u74 74) u85 85),(R u65 Z22 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4630,Z7790,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1753,Z5603,Z1753,Z1753⟩,⟨(R u113 Z2517 113),(R Z6642 u105 105),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3849,(R Z7350 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1138,Z4804,Z1138,Z1138⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨(R u123 (R u113 Z2930 113) 123),Z6805,(R u123 (R u113 Z2930 113) 123),(R u123 (R u113 Z2930 113) 123)⟩⟩,⟨⟨(R u65 Z443 65),Z4110,Z7491,(R u65 Z443 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5068,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6152,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3176,Z6962,Z3176,Z3176⟩⟩,⟨⟨Z647,Z4358,(R (R (R Z7633 u21 21) u85 85) u89 89),Z647⟩,⟨(R u96 Z1547 96),Z5230,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2312,Z6413,Z2312,Z2312⟩,⟨Z3430,Z7099,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R Z7252 u74 74),(R u1 Z91 1)⟩,⟨(R Z934 u114 114),(R Z4670 u127 127),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1812 u115 115),(R Z5706 u127 127),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2712 113),Z6734,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,Z3874,Z7391,Z296⟩,⟨(R u119 Z1192 119),Z4870,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1981,(R Z6002 u105 105),Z1981,Z1981⟩,⟨Z2985,(R Z6829 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z522,Z4166,(R Z7513 u89 89),Z522⟩,⟨(R u32 Z1414 32),Z5105,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R (R Z2184 u74 74) u105 105) u110 110),(R Z6201 u74 74),(R (R (R Z2184 u74 74) u105 105) u110 110),(R (R (R Z2184 u74 74) u105 105) u110 110)⟩,⟨(R (R Z3236 u55 55) u59 59),Z6992,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z676,Z4444,(R (R Z7657 u21 21) u85 85),Z676⟩,⟨(R u32 Z1580 32),Z5266,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z6458 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3456,(R Z7130 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3715,(R Z7291 u74 74),(R Z162 u2 2)⟩,⟨Z991,Z4734,Z991,Z991⟩,⟨Z1853,Z5800,Z1853,Z1853⟩,⟨Z2774,(R Z6755 u74 74),Z2774,Z2774⟩⟩,⟨⟨Z330,Z3986,(R (R (R Z7423 u21 21) u85 85) u89 89),Z330⟩,⟨(R u96 Z1229 96),Z4926,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),Z6050,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R u123 (R Z3051 u115 115) 123) u127 127),(R Z6856 u105 105),(R (R u123 (R Z3051 u115 115) 123) u127 127),(R (R u123 (R Z3051 u115 115) 123) u127 127)⟩⟩,⟨⟨Z554,Z4226,Z7545,Z554⟩,⟨(R u96 Z1452 96),Z5140,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u123 Z2234 123),(R Z6266 u105 105),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3327,(R (R Z7042 u74 74) u89 89),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4494,(R Z7694 u89 89),Z735⟩,⟨(R u32 Z1636 32),(R Z5312 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),(R (R Z6490 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3514,(R Z7187 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3764,(R Z7325 u105 105),(R Z192 u67 67)⟩,⟨(R u116 Z1030 116),Z4760,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1901,(R Z5862 u127 127),Z1901,Z1901⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z6780,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z374,Z4054,(R Z7446 u105 105),Z374⟩,⟨Z1307,Z5022,Z1307,Z1307⟩,⟨(R u48 Z2047 48),(R Z6104 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z600,Z4288,(R (R Z7581 u89 89) u105 105),Z600⟩,⟨(R Z1515 u89 89),Z5176,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2274 112),Z6350,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩,⟨⟨Z765,Z4562,(R Z7734 u105 105),Z765⟩,⟨(R u96 Z1655 96),Z5492,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2466 48),Z6558,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3572,(R Z7207 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3639,(R (R (R Z7235 u21 21) u74 74) u85 85),(R u65 Z30 65)⟩,⟨Z883,Z4642,(R Z7802 u105 105),Z883⟩,⟨(R Z1762 u114 114),(R Z5624 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z6686,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z282,Z3860,(R Z7355 u105 105),Z282⟩,⟨(R Z1142 u85 85),(R Z4812 u127 127),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1953,Z5972,Z1953,Z1953⟩,⟨Z2962,(R Z6811 u105 105),Z2962,Z2962⟩⟩,⟨⟨Z475,Z4124,Z7496,Z475⟩,⟨Z1371,(R Z5072 u127 127),Z1371,Z1371⟩,⟨Z2140,(R Z6172 u74 74),Z2140,Z2140⟩,⟨Z3184,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z652,Z4378,(R (R (R Z7638 u21 21) u85 85) u89 89),Z652⟩,⟨(R u96 Z1557 96),Z5242,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2318,(R Z6422 u105 105),Z2318,Z2318⟩,⟨Z3436,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R Z7260 u74 74),(R u1 Z101 1)⟩,⟨(R u51 Z945 51),Z4686,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1818,(R Z5724 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2724 113),Z6738,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z300,Z3878,Z7401,Z300⟩,⟨Z1201,(R Z4902 u127 127),Z1201,Z1201⟩,⟨Z1999,Z6020,Z1999,Z1999⟩,⟨(R Z2994 u114 114),(R Z6834 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z532,Z4178,(R Z7521 u89 89),Z532⟩,⟨(R u32 Z1424 32),(R Z5114 u127 127),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,(R (R Z6208 u74 74) u105 105),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7001,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z4454,(R (R Z7664 u21 21) u85 85),Z680⟩,⟨(R u96 Z1600 96),Z5278,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3464,(R Z7145 u105 105),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z179,Z3722,Z7302,Z179⟩,⟨(R Z1013 u52 52),Z4742,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1860 116),Z5812,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2781 u114 114),(R Z6761 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z341,Z4002,(R (R (R Z7427 u21 21) u85 85) u105 105),Z341⟩,⟨(R u96 Z1238 96),Z4942,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,(R (R Z6056 u21 21) u85 85),Z2021,Z2021⟩,⟨(R (R Z3077 u52 52) u59 59),Z6875,(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨(R Z562 u67 67),Z4236,Z7558,(R Z562 u67 67)⟩,⟨Z1463,Z5145,Z1463,Z1463⟩,⟨(R u48 Z2243 48),Z6284,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3335,(R (R Z7046 u74 74) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z739,(R Z4512 u127 127),(R Z7702 u89 89),Z739⟩,⟨(R u96 Z1643 96),Z5368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R Z6500 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3531,(R (R Z7191 u74 74) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3817,(R (R Z7333 u21 21) u85 85),(R u65 Z231 65)⟩,⟨Z1036,Z4765,Z1036,Z1036⟩,⟨Z1911,(R Z5868 u127 127),Z1911,Z1911⟩,⟨(R Z2864 u55 55),(R Z6786 u105 105),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z379,Z4070,Z7456,Z379⟩,⟨Z1315,(R Z5055 u127 127),Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z6118,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3141,(R (R Z6910 u74 74) u105 105),Z3141,Z3141⟩⟩,⟨⟨(R Z614 u74 74),Z4306,Z7597,(R Z614 u74 74)⟩,⟨Z1519,Z5185,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3394,(R (R Z7083 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z771,Z4578,(R Z7741 u105 105),Z771⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5505 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2473 112),Z6571,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,(R Z7214 u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3651,(R (R Z7240 u74 74) u89 89),(R u65 Z62 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4654,(R Z7831 u105 105),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u51 Z1771 51),Z5645,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 Z2673 116),(R (R Z6719 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z288,Z3864,(R Z7363 u105 105),Z288⟩,⟨(R Z1146 u85 85),Z4834,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1962,(R (R Z5982 u21 21) u85 85),Z1962,Z1962⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4138,(R (R Z7502 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u123 Z1395 123),Z5091,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2146,(R Z6184 u74 74),Z2146,Z2146⟩,⟨Z3202,(R (R (R Z6975 u21 21) u85 85) u105 105),Z3202,Z3202⟩⟩,⟨⟨Z660,Z4402,(R (R Z7644 u21 21) u85 85),Z660⟩,⟨(R u96 Z1561 96),Z5258,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2342 u105 105) u110 110),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨Z3445,(R (R (R Z7111 u21 21) u85 85) u105 105),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z7267 u74 74),Z141⟩,⟨(R Z957 u17 17),Z4714,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1843 u52 52),Z5743,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2750,Z6747,Z2750,Z2750⟩⟩,⟨⟨Z310,Z3882,Z7408,Z310⟩,⟨(R u32 Z1210 32),Z4908,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2006 119),(R Z6035 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u123 Z3028 123),Z6840,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨Z539,Z4194,Z7528,Z539⟩,⟨(R u32 Z1431 32),Z5122,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2204,(R Z6230 u74 74),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7009 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z695,Z4464,(R (R (R Z7672 u21 21) u85 85) u105 105),Z695⟩,⟨(R u96 Z1606 96),Z5287,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z6466 u21 21) u85 85) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,(R Z7174 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z184,Z3752,(R Z7309 u89 89),Z184⟩,⟨(R u116 Z1019 116),Z4752,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,(R Z5816 u127 127),Z1871,Z1871⟩,⟨(R Z2786 u114 114),(R (R Z6767 u21 21) u85 85),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4018,(R Z7434 u89 89),(R Z348 u67 67)⟩,⟨(R u96 Z1245 96),Z4981,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨(R u123 (R u116 Z3086 116) 123),(R (R Z6889 u21 21) u85 85),(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z567,Z4254,(R (R Z7568 u21 21) u85 85),Z567⟩,⟨Z1479,Z5152,Z1479,Z1479⟩,⟨(R u48 Z2253 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩,⟨⟨Z746,Z4530,(R Z7709 u89 89),Z746⟩,⟨(R u96 Z1647 96),Z5422,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z6524 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3553,(R Z7197 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z247,Z3828,(R (R Z7338 u21 21) u85 85),Z247⟩,⟨Z1113,Z4774,Z1113,Z1113⟩,⟨Z1922,Z5875,Z1922,Z1922⟩,⟨(R u119 Z2869 119),(R (R Z6794 u21 21) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z391,Z4082,Z7463,Z391⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3153 u127 127),(R Z6921 u89 89),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z621,Z4322,Z7604,Z621⟩,⟨(R u32 Z1523 32),Z5197,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,(R Z6374 u105 105),Z2292,Z2292⟩,⟨Z3412,(R Z7088 u105 105),Z3412,Z3412⟩⟩,⟨⟨Z775,Z4596,(R Z7753 u105 105),Z775⟩,⟨Z1723,Z5537,Z1723,Z1723⟩,⟨(R u112 Z2481 112),Z6590,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,(R Z7218 u74 74),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3660,(R (R Z7247 u74 74) u89 89),(R u65 Z68 65)⟩,⟨Z923,Z4662,Z923,Z923⟩,⟨Z1783,(R Z5671 u127 127),Z1783,Z1783⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6730,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z292,Z3870,Z7374,Z292⟩,⟨Z1180,(R Z4858 u127 127),Z1180,Z1180⟩,⟨(R Z1972 u110 110),Z5990,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2978,(R (R (R Z6822 u21 21) u85 85) u105 105),Z2978,Z2978⟩⟩,⟨⟨Z518,Z4150,(R (R Z7507 u21 21) u85 85),Z518⟩,⟨(R u123 Z1405 123),Z5097,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2158,(R (R Z6192 u74 74) u89 89),Z2158,Z2158⟩,⟨(R Z3210 u110 110),(R Z6983 u89 89),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z668,Z4430,(R (R Z7651 u21 21) u85 85),Z668⟩,⟨(R u32 Z1576 32),Z5262,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6454 u21 21) u85 85),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3451,(R Z7120 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3703,(R (R Z7275 u74 74) u105 105),Z158⟩,⟨(R (R Z986 u67 67) u115 115),(R Z4726 u127 127),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1848,(R Z5749 u127 127),Z1848,Z1848⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6751 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z323 u5 5),Z3886,(R Z7416 u105 105),(R Z323 u5 5)⟩,⟨(R u32 Z1218 32),Z4915,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),Z6042,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R u123 (R Z3046 u115 115) 123) u127 127),(R Z6849 u105 105),(R (R u123 (R Z3046 u115 115) 123) u127 127),(R (R u123 (R Z3046 u115 115) 123) u127 127)⟩⟩,⟨⟨Z545,Z4212,Z7536,Z545⟩,⟨(R u96 Z1445 96),Z5133,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,(R (R Z6246 u21 21) u85 85),Z2224,Z2224⟩,⟨Z3321,(R Z7037 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4474,(R Z7688 u89 89),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1630 32),Z5304,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2406 48),(R (R Z6481 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3498,(R Z7180 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3760,Z7315,(R Z188 u67 67)⟩,⟨(R u116 Z1025 116),Z4756,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5846 u127 127),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 Z2829 119),(R Z6772 u105 105),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z353,Z4034,(R Z7439 u89 89),Z353⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z5001 u127 127),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z6084,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,Z6893,Z3108,Z3108⟩⟩,⟨⟨Z588,Z4270,(R (R Z7573 u21 21) u85 85),Z588⟩,⟨Z1502,Z5163,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R Z6324 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3372,Z7060,Z3372,Z3372⟩⟩,⟨⟨Z761,Z4546,(R (R Z7717 u89 89) u105 105),Z761⟩,⟨(R u96 Z1651 96),(R Z5463 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2460 48),Z6538,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3560,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z267,Z3832,(R Z7344 u89 89),Z267⟩,⟨Z1121,Z4790,Z1121,Z1121⟩,⟨Z1931,Z5943,Z1931,Z1931⟩,⟨(R u116 Z2878 116),Z6798,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z401,Z4098,Z7482,Z401⟩,⟨Z1351,Z5064,Z1351,Z1351⟩,⟨(R u112 Z2076 112),(R Z6141 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3157 u127 127),(R Z6952 u105 105),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4342,(R Z7613 u105 105),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5213,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2306,(R (R Z6402 u21 21) u85 85),Z2306,Z2306⟩,⟨Z3422,(R (R Z7095 u21 21) u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,Z7775,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z5583 u127 127),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z6612,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,(R Z7224 u74 74),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36853 ok36853)
