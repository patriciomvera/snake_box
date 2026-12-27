import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29923 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 954852741804097566) (lf 548875) (lf 548875)) (node (lf 8855234388183685070992) (lf 6641602578033813061672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2040021) (lf 1107963581577723918) (lf 2040021) (lf 2040021)) (node (lf 3440913) (lf 108858899480614) (lf 3440913) (lf 3440913))) (node (node (lf 9961593097067841052682) (lf 963865988708352046) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1531963) (lf 115462009045025) (lf 1531963) (lf 1531963)) (node (lf 1621357445551554600) (lf 9076897040647423164430) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178821) (lf 1108000970208362564) (lf 3178821) (lf 3178821))) (node (node (lf 12416393367) (lf 1135017065582231619) (lf 12416393367) (lf 12416393367)) (node (lf 96718788214909369626001440) (lf 1098953083654029320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68727597867093) (lf 82465922514966) (lf 68727597867093) (lf 68727597867093)) (lf 3342703)) (node (node (lf 127555698237576) (lf 7526983229984559317008) (lf 127555698237576) (lf 127555698237576)) (node (lf 15705161932) (lf 675616912469835788) (lf 15705161932) (lf 15705161932)) (node (lf 139105067032763) (lf 134148203528228) (lf 139105067032763) (lf 139105067032763)) (lf 1116982327450206224))) (node (node (node (lf 1188989886728896521) (lf 837761900606865448) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64324987297813) (lf 7896107278036934131756) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369947) (lf 78072707842062) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 7382859814) (lf 3522841) (lf 3522841))) (node (node (lf 82209907429036952849072136) (lf 918833285130903604) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 6567680476157833232392) (lf 4094124061) (lf 4094124061)) (node (lf 7449976939) (lf 7248052244) (lf 7449976939) (lf 7449976939)) (node (lf 3490121) (lf 1108000970342580294) (lf 3490121) (lf 3490121))) (node (node (lf 1286173) (lf 1144027563506122819) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 9076680864566774104072) (lf 117111747322053) (lf 117111747322053)) (node (lf 69827109511223) (lf 82470620151830) (lf 69827109511223) (lf 69827109511223)) (lf 3375481)) (node (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 1107962482066227212) (lf 5436465225) (lf 5436465225)) (node (lf 139105067245757) (lf 1098986069003108388) (lf 139105067245757) (lf 139105067245757)) (lf 837759151089598488))) (node (node (node (lf 106507) (lf 810742501865848876) (lf 106507) (lf 106507)) (node (lf 65425170161703) (lf 115457847992328) (lf 65425170161703) (lf 65425170161703)) (node (lf 8523603999) (lf 945853787812544526) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 945864785344905266) (lf 3260709) (lf 3260709))) (node (node (lf 29139004497941) (lf 981884785264377910) (lf 29139004497941) (lf 29139004497941)) (node (lf 16980091053) (lf 1044909887320129544) (lf 16980091053) (lf 16980091053)) (node (lf 13429788193594314407980) (lf 891810587452260372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440987) (lf 14093762668) (lf 3440987) (lf 3440987))) (node (node (lf 12819095695) (lf 1144031961552699459) (lf 12819095695) (lf 12819095695)) (node (lf 127008023109831) (lf 1044909887723470856) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150697582724241866934) (lf 882787997719232534) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3359103)) (node (node (lf 3154436111) (lf 9150296715071022415900) (lf 3154436111) (lf 3154436111)) (node (lf 1744981) (lf 9002812825677532119052) (lf 1744981) (lf 1744981)) (node (lf 1056895) (lf 1099005860212703268) (lf 1056895) (lf 1056895)) (lf 1143997876692082712))) (node (node (node (lf 112711552868493) (lf 1080958476085649452) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825639449) (lf 14093131796) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 891790798927478798) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 1098976173398802482) (lf 3309867) (lf 3309867))) (node (node (lf 100615985504407) (lf 981886979388497978) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325179) (lf 74769341120520) (lf 17114325179) (lf 17114325179)) (node (lf 111225898279994892218925104) (lf 1107994367903711252) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342691) (lf 1126035154961088622) (lf 3342691) (lf 3342691))) (node (node (lf 1384489) (lf 5756068777307456864272) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8559928838321111941132) (lf 13490512069) (lf 13490512069)) (node (lf 16712016057) (lf 9076843001849941131286) (lf 16712016057) (lf 16712016057)) (lf 774708755769425936)) (node (node (lf 3288703017) (lf 7822194193255813709854) (lf 3288703017) (lf 3288703017)) (node (lf 14430134471) (lf 1108000966450266124) (lf 14430134471) (lf 14430134471)) (node (lf 3449251) (lf 1044932977064558630) (lf 3449251) (lf 3449251)) (lf 963856087936163868)))) (node (node (node (node (lf 1335443) (lf 1080953531370700830) (lf 1335443) (lf 1335443)) (node (lf 168228903354419) (lf 6862999537914772619308) (lf 168228903354419) (lf 168228903354419)) (node (lf 2039961) (lf 7231799294908138962958) (lf 2039961) (lf 2039961)) (node (lf 3178773) (lf 1126008766681628710) (lf 3178773) (lf 3178773))) (node (node (lf 113810124972175) (lf 1080959579020197934) (lf 113810124972175) (lf 113810124972175)) (node (lf 8254906427) (lf 134154512400417) (lf 8254906427) (lf 8254906427)) (node (lf 128108474212521) (lf 801723200399654932) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 9076843027138708570180) (lf 3293509) (lf 3293509))) (node (node (lf 12550660253) (lf 1080976071694614604) (lf 12550660253) (lf 12550660253)) (node (lf 1548473) (lf 7305712368694143107080) (lf 1548473) (lf 1548473)) (node (lf 1675405039931916340) (lf 115458787541014) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3482023)) (node (node (lf 3959791627) (lf 6641602564839673528336) (lf 3959791627) (lf 3959791627)) (node (lf 59928551661581) (lf 945838394515308556) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372081034555501134010) (lf 891810587452260388) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 734172511369134104))) (node (node (node (lf 110510650499205) (lf 927833893154439208) (lf 110510650499205) (lf 110510650499205)) (node (lf 1098981675520925874) (lf 8043708252224643252268) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6241820701) (lf 801718802353274894) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 135247849963558) (lf 3473693) (lf 3473693))) (node (node (lf 97316511015049) (lf 1080962877555081268) (lf 97316511015049) (lf 97316511015049)) (node (lf 8389107765) (lf 8559928836122088685576) (lf 8389107765) (lf 8389107765)) (node (lf 909419) (lf 137447141048340) (lf 909419) (lf 909419)) (node (lf 3359055) (lf 9003056051943247773766) (lf 3359055) (lf 3359055))) (node (node (lf 10478164998020239958036) (lf 1135023665269669972) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1026937276964864197) (lf 891787500258377736) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1684412239320891446) (lf 1125982378402299926) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 3473785)) (node (node (lf 7315234829) (lf 7822203197156533583896) (lf 7315234829) (lf 7315234829)) (node (lf 7583965261) (lf 891789696731234316) (lf 7583965261) (lf 7583965261)) (node (lf 16980541628) (lf 108858899480612) (lf 16980541628) (lf 16980541628)) (lf 954852741401444376))) (node (node (node (lf 42333143932939) (lf 837764093187670060) (lf 42333143932939) (lf 42333143932939)) (node (lf 855785096552530070) (lf 76968230133772) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 761889) (lf 9002812826777043746830) (lf 761889) (lf 761889)) (node (lf 3211559) (lf 9002902918560800620594) (lf 3211559) (lf 3211559))) (node (node (lf 1243039680132481045) (lf 1116992771199623222) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228341807) (lf 675614713312362504) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 97863917256724) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375457) (lf 134154512400494) (lf 3375457) (lf 3375457))) (node (node (lf 270361) (lf 1144034160575987779) (lf 270361) (lf 270361)) (node (lf 126458200178887) (lf 74774173548552) (lf 126458200178887) (lf 126458200178887)) (node (lf 66528440393833) (lf 945864783465857046) (lf 66528440393833) (lf 66528440393833)) (lf 3506559)) (node (node (lf 61026049777679) (lf 7822338307344378200092) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509764628) (lf 882782500161093644) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3162371) (lf 134148204101668) (lf 3162371) (lf 3162371)) (lf 774708756574732316))) (node (node (node (lf 918820095555379332) (lf 1135001672419401772) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120639513) (lf 2550431777) (lf 8120639513) (lf 8120639513)) (node (lf 16443580645) (lf 115458251259918) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 9224480020227832070194) (lf 3277107) (lf 3277107))) (node (node (lf 819742003801809042) (lf 1135009371618508858) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226783) (lf 115457848016904) (lf 12819226783) (lf 12819226783)) (node (lf 16175136944) (lf 134154512400404) (lf 16175136944) (lf 16175136944)) (lf 3342697)) (node (node (lf 57727112241189) (lf 6862873421732043227152) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 675616911396077580) (lf 13490512009) (lf 13490512009)) (node (lf 69827377979451) (lf 1107967979624972310) (lf 69827377979451) (lf 69827377979451)) (lf 810737552788455440)) (node (node (lf 7583703081) (lf 7379481342685233922078) (lf 7583703081) (lf 7583703081)) (node (lf 14430036119) (lf 1107962482066817036) (lf 14430036119) (lf 14430036119)) (node (lf 3178761) (lf 1107983372787269670) (lf 3178761) (lf 3178761)) (lf 1134996726765027356)))) (node (node (node (node (lf 13221601413) (lf 1144003926154002462) (lf 13221601413) (lf 13221601413)) (node (lf 8929061900174174208146) (lf 7822230229749414133804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 190221820592219) (lf 9076473702282449567758) (lf 190221820592219) (lf 190221820592219)) (node (lf 3211543) (lf 134154512400422) (lf 3211543) (lf 3211543))) (node (node (lf 113260302041231) (lf 1135002774548742190) (lf 113260302041231) (lf 113260302041231)) (node (lf 16845873339) (lf 945832896688652296) (lf 16845873339) (lf 16845873339)) (node (lf 136904835670185) (lf 1098960780235292692) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227975) (lf 1098986069003452484) (lf 3227975) (lf 3227975))) (node (node (lf 14698373277) (lf 1144026466477916236) (lf 14698373277) (lf 14698373277)) (node (lf 565315) (lf 801715507845021704) (lf 565315) (lf 565315)) (node (lf 136905641074869) (lf 1098960780235407382) (lf 136905641074869) (lf 136905641074869)) (lf 3277173)) (node (node (lf 7181131823) (lf 8043555114444149587984) (lf 7181131823) (lf 7181131823)) (node (lf 13758922892) (lf 76968364376076) (lf 13758922892) (lf 13758922892)) (node (lf 9372076526007534436538) (lf 97863917256740) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 774708756306296856))) (node (node (node (lf 110511187435657) (lf 1080956277062393896) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 9298276000423524368428) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 1044913185855160334) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 1126035154961088550) (lf 3408159) (lf 3408159))) (node (node (lf 96766755192968) (lf 1135006070465912884) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685107381) (lf 9224011622776840503304) (lf 12685107381) (lf 12685107381)) (node (lf 68726792478797) (lf 14093172756) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391829) (lf 1107994367904038982) (lf 3391829) (lf 3391829))) (node (node (lf 12617752716) (lf 981902372551442499) (lf 12617752716) (lf 12617752716)) (node (lf 1026937276964839556) (lf 9224263824355973709832) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905775308983) (lf 8560090973405255712790) (lf 136905775308983) (lf 136905775308983)) (lf 3219847)) (node (node (lf 12617908397) (lf 6420178592157042720796) (lf 12617908397) (lf 12617908397)) (node (lf 7583965201) (lf 1098955282677284876) (lf 7583965201) (lf 7583965201)) (node (lf 115457138711704186634616894) (lf 1126008766681628708) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 981874339165716504))) (node (node (node (lf 42334217707533) (lf 918828887084392492) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974287310998) (lf 76973061971980) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 23757406274) (lf 882783599538503694) (lf 23757406274) (lf 23757406274)) (node (lf 3326247) (lf 115460667195442) (lf 3326247) (lf 3326247))) (node (node (lf 47830836387863) (lf 1144014369366499382) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 7305586267904576503816) (lf 4228309023) (lf 4228309023)) (node (lf 13503521126143666798638) (lf 115461874810900) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3490145) (lf 1126035160866701430) (lf 3490145) (lf 3490145))) (node (node (lf 1315079681447624741) (lf 1135039055815114819) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 9224470989938833129480) (lf 40136939708425) (lf 40136939708425)) (node (lf 13872528070710125199416) (lf 9224263832052555104278) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 100066497421366)) (node (node (lf 104465417232526) (lf 6420223629252828135454) (lf 104465417232526) (lf 104465417232526)) (node (lf 16443416773) (lf 945864782794768396) (lf 16443416773) (lf 16443416773)) (node (lf 3227907) (lf 135247849963556) (lf 3227907) (lf 3227907)) (lf 810737553593761820))) (node (node (node (lf 25840603766799) (lf 819750800632234030) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622839) (lf 7248052257) (lf 16711622839) (lf 16711622839)) (node (lf 16577798375) (lf 9076842997451894620174) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 891820485741428804) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 927851485340483656) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 1125974681820889096) (lf 516157) (lf 516157)) (node (lf 16443662515) (lf 1099005860212703252) (lf 16443662515) (lf 16443662515)) (lf 3309933)) (node (node (lf 57727649128457) (lf 7822122127965194256400) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 882782497342128140) (lf 128106595131529) (lf 128106595131529)) (node (lf 13946306041455445885018) (lf 9224480004834669281302) (lf 13946306041455445885018) (lf 13946306041455445885018)) (lf 900809545336029200)) (node (node (lf 11879702673) (lf 7379508364282998194206) (lf 11879702673) (lf 11879702673)) (node (lf 135804116164759) (lf 78067875872782) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293453) (lf 1044942872669356070) (lf 3293453) (lf 3293453)) (lf 774708756708950046)))) (node (node (node (node (lf 40133852274697) (lf 783718705078321192) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 9150395803058917769260) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794259) (lf 891790796242845710) (lf 1794259) (lf 1794259)) (node (lf 3408153) (lf 127550731649062) (lf 3408153) (lf 3408153))) (node (node (lf 9346855575561) (lf 819754099167117364) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065261234) (lf 639585915219591176) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9150634525732254580904) (lf 107756703219732) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375433) (lf 1044950575559278662) (lf 3375433) (lf 3375433))) (node (node (lf 119857371906194) (lf 1117005968225271886) (lf 119857371906194) (lf 119857371906194)) (node (lf 11953868503918762827842) (lf 7305793433487435923464) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9150688575524852891828) (lf 882787994900414486) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3211639)) (node (node (lf 1342130966965370924) (lf 6346382606463792283672) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 100949364644900102929432590) (lf 1044912086343516172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727732019261) (lf 891820483057057828) (lf 68727732019261) (lf 68727732019261)) (lf 810737553325326360))) (node (node (node (lf 900812294115631236) (lf 1144006675268616232) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 30239992635415) (lf 9298113888429124780108) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054863) (lf 1107963581577871374) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 882803390882021426) (lf 3522847) (lf 3522847))) (node (node (lf 14161207443) (lf 918834390481076278) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 801715503818244104) (lf 12685058221) (lf 12685058221)) (node (lf 68727060930605) (lf 134148203528212) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408215) (lf 127557442584680) (lf 3408215) (lf 3408215))) (node (node (lf 10551960982613844549646) (lf 1117010363385823299) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1468220762355195970) (lf 1098993766927073288) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 140204310192311) (lf 7305793441184017317910) (lf 140204310192311) (lf 140204310192311)) (lf 3391869)) (node (node (lf 1433647) (lf 7600770212876601507868) (lf 1433647) (lf 1433647)) (node (lf 981902380739747986) (lf 7305712370893166362636) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 17114808566) (lf 134154512400420) (lf 17114808566) (lf 17114808566)) (lf 1116982327987077144))) (node (node (node (lf 86321394720901) (lf 963864889196724268) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655849) (lf 882783596853862414) (lf 3825655849) (lf 3825655849)) (node (lf 1876131) (lf 9224254820455253835790) (lf 1876131) (lf 1876131)) (node (lf 3162411) (lf 1044932977467654194) (lf 3162411) (lf 3162411))) (node (node (lf 1252047979033067543) (lf 927843783054745658) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341855) (lf 675614718278418440) (lf 8523341855) (lf 8523341855)) (node (lf 62129856946257) (lf 115462009045012) (lf 62129856946257) (lf 62129856946257)) (node (lf 3195235) (lf 9224471042715391262824) (lf 3195235) (lf 3195235))) (node (node (lf 30239724216359) (lf 1135043453861691459) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101424440460528091144) (lf 6567680478356856487948) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136905775456441) (lf 1098993767866597398) (lf 136905775456441) (lf 136905775456441)) (lf 702640711203520528)) (node (node (lf 3288719405) (lf 7895963155152276619294) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 1044950571666964492) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 1126035154961088548) (lf 3293443) (lf 3293443)) (lf 918820090991370268))) (node (node (node (lf 43432789794827) (lf 900815587818102830) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416524441) (lf 115461874810913) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642313) (lf 1125977980356362254) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 1044950575425060932) (lf 3473729) (lf 3473729))) (node (node (lf 10330428900450345598996) (lf 1080973869248479299) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499745) (lf 115457848033288) (lf 499745) (lf 499745)) (node (lf 16846315731) (lf 134148204118036) (lf 16846315731) (lf 16846315731)) (lf 3244399)) (node (node (lf 128105521160329) (lf 6420178585559972954128) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278989) (lf 76973061865484) (lf 15772278989) (lf 15772278989)) (node (lf 140204713140467) (lf 14093172772) (lf 140204713140467) (lf 140204713140467)) (lf 954852740864573456)) (node (node (lf 16174686381) (lf 7379535385880762466334) (lf 16174686381) (lf 16174686381)) (node (lf 1761481) (lf 115458250539022) (lf 1761481) (lf 1761481)) (node (lf 3260687) (lf 1107993268392067110) (lf 3260687) (lf 3260687)) (lf 819744752982736926))))) (node (node (node (node (node (lf 17314627594) (lf 963859941058854942) (lf 17314627594) (lf 17314627594)) (node (lf 1466419) (lf 9372062974519473537064) (lf 1466419) (lf 1466419)) (node (lf 1745049) (lf 1125977980355641358) (lf 1745049) (lf 1745049)) (node (lf 3457297) (lf 108859033698342) (lf 3457297) (lf 3457297))) (node (node (lf 9961593105863934074890) (lf 963865983540813870) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094124083) (lf 115462009528390) (lf 4094124083) (lf 4094124083)) (node (lf 1621361843598065704) (lf 9224470993237368012814) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195205) (lf 1126015368717877316) (lf 3195205) (lf 3195205))) (node (node (lf 12416393353) (lf 1144024267454660680) (lf 12416393353) (lf 12416393353)) (node (lf 1564861) (lf 1107960283042988040) (lf 1564861) (lf 1564861)) (node (lf 68727597867061) (lf 801723200399769622) (lf 68727597867061) (lf 68727597867061)) (lf 3375473)) (node (node (lf 3959808045) (lf 7822131135164449013776) (lf 3959808045) (lf 3959808045)) (node (lf 15705260236) (lf 6567716507153875517452) (lf 15705260236) (lf 15705260236)) (node (lf 140204578857147) (lf 135247849373732) (lf 140204578857147) (lf 140204578857147)) (lf 1134986279256612880))) (node (node (node (lf 1188989886728962057) (lf 900812295390167080) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 134702591025331) (lf 8043681230626878980140) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241869853) (lf 1098956382188896270) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 134148204101670) (lf 3375389) (lf 3375389))) (node (node (lf 82209907429036952849055752) (lf 927840490224205876) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107771) (lf 7231763262812585050120) (lf 8389107771) (lf 8389107771)) (node (lf 8255283307) (lf 7382269972) (lf 8255283307) (lf 8255283307)) (node (lf 3539273) (lf 1126015368852095046) (lf 3539273) (lf 3539273))) (node (node (lf 51129237020685) (lf 963886879429279828) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 9224254817156718952456) (lf 112713432342661) (lf 112713432342661)) (node (lf 66528440148023) (lf 82470754369558) (lf 66528440148023) (lf 66528440148023)) (lf 3408249)) (node (node (lf 4094009381) (lf 6862900447727854010392) (lf 4094009381) (lf 4094009381)) (node (lf 7583965263) (lf 1125976880844144652) (lf 7583965263) (lf 7583965263)) (node (lf 16980590836) (lf 1126007667169984548) (lf 16980590836) (lf 16980590836)) (lf 900809545872900120))) (node (node (node (lf 122891) (lf 810742495423397932) (lf 122891) (lf 122891)) (node (lf 65424633159703) (lf 1044909887320236040) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 8560090969007209201678) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 8560181060790966075442) (lf 3309861) (lf 3309861))) (node (node (lf 46731190542357) (lf 1080963977066709046) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980091037) (lf 74774172827656) (lf 16980091037) (lf 16980091037)) (node (lf 13429734148749316948012) (lf 115460666703892) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3490139) (lf 134154512400492) (lf 3490139) (lf 3490139))) (node (node (lf 104464276177038) (lf 1080983764853276739) (lf 104464276177038) (lf 104464276177038)) (node (lf 117661570236615) (lf 9003056017858387312648) (lf 117661570236615) (lf 117661570236615)) (node (lf 9372063017957162926262) (lf 9002893895968383074326) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 3383707)) (node (node (lf 7449468967) (lf 9371657643955939688476) (lf 7449468967) (lf 7449468967)) (node (lf 64327135043605) (lf 9076599801972504543244) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056893) (lf 1108013059601661988) (lf 1056893) (lf 1056893)) (lf 734173611149213724))) (node (node (node (lf 112710479093893) (lf 1116987276527599660) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120639541) (lf 14093918228) (lf 8120639541) (lf 8120639541)) (node (lf 1925283) (lf 9002902898769591320590) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 1107983372787761202) (lf 3326251) (lf 3326251))) (node (node (lf 118209782161559) (lf 1080966176089964602) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292335) (lf 801715503818375176) (lf 12819292335) (lf 12819292335)) (node (lf 1974504) (lf 127557442535444) (lf 1974504) (lf 1974504)) (node (lf 3178857) (lf 9224480056511715786868) (lf 3178857) (lf 3178857))) (node (node (lf 26940786663461) (lf 5829855753602429288464) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 639588120148426764) (lf 128106595147973) (lf 128106595147973)) (node (lf 1121531563521933496) (lf 1098960780235997206) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 774698305241579536)) (node (node (lf 3288702993) (lf 8043555122140730982430) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 1126015364959780876) (lf 16577650899) (lf 16577650899)) (node (lf 3482023) (lf 97863783039014) (lf 3482023) (lf 3482023)) (lf 1080953531236483100)))) (node (node (node (node (lf 10872832132) (lf 1080950779504255006) (lf 10872832132) (lf 10872832132)) (node (lf 168229171789875) (lf 7379508371979579588652) (lf 168229171789875) (lf 168229171789875)) (node (lf 1117010369560772760) (lf 945838394649526286) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 3277077) (lf 127557442535462) (lf 3277077) (lf 3277077))) (node (node (lf 113811198713999) (lf 1080959575597277230) (lf 113811198713999) (lf 113811198713999)) (node (lf 8254873651) (lf 630578717038575624) (lf 8254873651) (lf 8254873651)) (node (lf 136905372803273) (lf 891795194289242132) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 9224416979728653418564) (lf 3342661) (lf 3342661))) (node (node (lf 14698143901) (lf 1080976068271767619) (lf 14698143901) (lf 14698143901)) (node (lf 1548465) (lf 945853787409891336) (lf 1548465) (lf 1548465)) (node (lf 1675407238955171892) (lf 1044917583901655062) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3506545)) (node (node (lf 7181131821) (lf 6862963493724590800912) (lf 7181131821) (lf 7181131821)) (node (lf 12249052440094493409292) (lf 675616917301673996) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9372081034555501002938) (lf 115460666703908) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 734173610880778264))) (node (node (node (lf 92919001325701) (lf 954855490918711336) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152768102578) (lf 9150539918246993887276) (lf 134152768102578) (lf 134152768102578)) (node (lf 8389369933) (lf 882783596853903374) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 137447141654566) (lf 3490077) (lf 3490077))) (node (node (lf 97316510998665) (lf 1080962874132160564) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094009373) (lf 639585921125171208) (lf 4094009373) (lf 4094009373)) (node (lf 1007723) (lf 97859890626580) (lf 1007723) (lf 1007723)) (node (lf 3457359) (lf 9224416980828165046342) (lf 3457359) (lf 3457359))) (node (node (lf 10478164998020239958028) (lf 1144030864524427348) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 954875284611965060) (lf 891787500392595464) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1684415537855774774) (lf 7231925400095752077334) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 3506553)) (node (node (lf 33538124849165) (lf 9372062965723380514840) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436448785) (lf 115458116468748) (lf 5436448785) (lf 5436448785)) (node (lf 2089087) (lf 108859033698340) (lf 2089087) (lf 2089087)) (lf 954846689523949592))) (node (node (node (lf 42334217674763) (lf 900814494413422636) (lf 42334217674763) (lf 42334217674763)) (node (lf 1107989974287311026) (lf 891789696731193356) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 663585) (lf 7305793436785970806798) (lf 663585) (lf 663585)) (node (lf 3227943) (lf 9076689894855773044786) (lf 3227943) (lf 3227943))) (node (node (lf 1243039680132513813) (lf 1135007172595253302) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4228341791) (lf 675614713446580232) (lf 4228341791) (lf 4228341791)) (node (lf 62129856700463) (lf 1098976173398310932) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408225) (lf 135254024044654) (lf 3408225) (lf 3408225))) (node (node (lf 270353) (lf 1117024659922944112) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 1107960283043561480) (lf 1646665) (lf 1646665)) (node (lf 13872528070710259515496) (lf 8560181045397803286550) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3539327)) (node (node (lf 104465417232526) (lf 9298077833243826683932) (lf 104465417232526) (lf 104465417232526)) (node (lf 14295916741) (lf 9002893890470824935436) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 135247849947172) (lf 3187075) (lf 3187075)) (lf 774704902311346204))) (node (node (node (lf 918828891648401540) (lf 1144008874291871788) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416639157) (lf 108856349065249) (lf 12416639157) (lf 12416639157)) (node (lf 15638241477) (lf 115458251276302) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 945864786552864836) (lf 3309875) (lf 3309875))) (node (node (lf 963857191877664914) (lf 1135009369000796218) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 17114325167) (lf 1044909887320260616) (lf 17114325167) (lf 17114325167)) (node (lf 16577896691) (lf 135254024044564) (lf 16577896691) (lf 16577896691)) (lf 3178861)) (node (node (lf 57728185999399) (lf 5829873768000938803216) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147913) (lf 76968230027276) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727732002875) (lf 1125982378402889750) (lf 68727732002875) (lf 68727732002875)) (lf 810727102260609040)) (node (node (lf 7583703057) (lf 7527055295275178770462) (lf 7583703057) (lf 7583703057)) (node (lf 16577650839) (lf 1107962482066833420) (lf 16577650839) (lf 16577650839)) (node (lf 3211529) (lf 1125997771565187110) (lf 3211529) (lf 3211529)) (lf 1144003926019784732)))) (node (node (node (node (lf 107761535877253) (lf 1144001175226966046) (lf 107761535877253) (lf 107761535877253)) (node (lf 8929061901273685835922) (lf 7896017206044386557996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1558312547588472923) (lf 78067876003854) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3277079) (lf 135254024044582) (lf 3277079) (lf 3277079))) (node (node (lf 113261375783055) (lf 1135002771931029550) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325107) (lf 8559919828922833928200) (lf 12819325107) (lf 12819325107)) (node (lf 9150666052579048063176) (lf 1107967979624251412) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260743) (lf 1107993268392411204) (lf 3260743) (lf 3260743))) (node (node (lf 12550660243) (lf 981897974504865859) (lf 12550660243) (lf 12550660243)) (node (lf 581699) (lf 9002812823478508863496) (lf 581699) (lf 581699)) (node (lf 139104664330421) (lf 1107967979624366102) (lf 139104664330421) (lf 139104664330421)) (lf 3309941)) (node (node (lf 7181033483) (lf 8855211853688846254096) (lf 7181033483) (lf 7181033483)) (node (lf 1695823) (lf 801717702841630732) (lf 1695823) (lf 1695823)) (node (lf 2072701) (lf 1098976173398310948) (lf 2072701) (lf 2072701)) (lf 774702703288090648))) (node (node (node (lf 110512261177481) (lf 1116985077504344104) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508519) (lf 7822230230848925761582) (lf 65424767508519) (lf 65424767508519)) (node (lf 6376087631) (lf 78072573640718) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 7305793456577180106802) (lf 3440927) (lf 3440927))) (node (node (lf 96766755176584) (lf 1144013272338382900) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685107373) (lf 675614712372822024) (lf 12685107373) (lf 12685107373)) (node (lf 68726792478765) (lf 127550328455188) (lf 68726792478765) (lf 68726792478765)) (node (lf 3424597) (lf 1126008766681956422) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 1080981569252753494) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1044950571398529032) (lf 1630279) (lf 1630279)) (node (lf 140204310421687) (lf 801723204426416150) (lf 140204310421687) (lf 140204310421687)) (lf 3244411)) (node (node (lf 11812577420) (lf 6862900449926877265948) (lf 11812577420) (lf 11812577420)) (node (lf 120410953392339) (lf 1107962482066243596) (lf 120410953392339) (lf 120410953392339)) (node (lf 115457138711704186097745982) (lf 127557442535460) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 981868287690825752))) (node (node (node (lf 42334217805837) (lf 927836092177694764) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161174) (lf 675618011645919246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 882783599672721422) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 1098993769745645618) (lf 3424553) (lf 3424553))) (node (node (lf 47832447000599) (lf 900822190994817082) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341879) (lf 945838394246873096) (lf 8523341879) (lf 8523341879)) (node (lf 13503584176538449985582) (lf 107759522054164) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3514795) (lf 1099005860212736104) (lf 3514795) (lf 3514795))) (node (node (lf 160531650773029) (lf 1144046257687216240) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 9224479997138087886856) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905775554793) (lf 1044950572338053142) (lf 136905775554793) (lf 136905775554793)) (lf 139648916504643)) (node (node (lf 104465417232526) (lf 6862945487022662680606) (lf 104465417232526) (lf 104465417232526)) (node (lf 134154714497220) (lf 891789699281633292) (lf 134154714497220) (lf 134154714497220)) (node (lf 3252619) (lf 137447141654564) (lf 3252619) (lf 3252619)) (lf 819744752848519196))) (node (node (node (lf 43432789811215) (lf 819750794189783086) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622761) (lf 127550328455201) (lf 12416622761) (lf 12416622761)) (node (lf 15638257863) (lf 9224416950041839468558) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 9002902928456405270596) (lf 3375425) (lf 3375425))) (node (node (lf 13745439023113) (lf 954873083104755784) (lf 13745439023113) (lf 13745439023113)) (node (lf 516145) (lf 801715503818391560) (lf 516145) (lf 516145)) (node (lf 16846348531) (lf 1108013059601661972) (lf 16846348531) (lf 16846348531)) (lf 3342701)) (node (node (lf 89464347826477860678582280) (lf 9150287701274697891856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012041) (lf 891789696731086860) (lf 15638012041) (lf 15638012041)) (node (lf 13946306041455445884986) (lf 97859890626596) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 918823943845543952)) (node (node (lf 16174686383) (lf 7600869293167915466782) (lf 16174686383) (lf 16174686383)) (node (lf 135804116066455) (lf 801718802353127438) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 107759387836454) (lf 3162383) (lf 3162383)) (lf 783715955963707422)))) (node (node (node (node (lf 40134926016521) (lf 783718698635870248) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140480991253) (lf 9297969755648862617644) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119123) (lf 115458250670094) (lf 16846119123) (lf 16846119123)) (node (lf 3424537) (lf 1099005860212703270) (lf 3424537) (lf 3424537))) (node (node (lf 26939175837705) (lf 837768497676632116) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548349) (lf 5534662808028219293704) (lf 1548349) (lf 1548349)) (node (lf 9150666052579047833768) (lf 108856349065236) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408201) (lf 115462009356358) (lf 3408201) (lf 3408201))) (node (node (lf 119859250970780) (lf 1135020366734786638) (lf 119859250970780) (lf 119859250970780)) (node (lf 1459208065542299714) (lf 945863683014688776) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9298262528114529304756) (lf 891795194289373206) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3228023)) (node (node (lf 1342130966160048138) (lf 6198817661073102192664) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 13893165199) (lf 76973061996556) (lf 13893165199) (lf 13893165199)) (node (lf 114852675792889672658288700) (lf 115461874810916) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 810731500307120152))) (node (node (node (lf 900812294652502148) (lf 1144006672785104936) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 65424633258023) (lf 74769206878216) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604055) (lf 1125977980355788814) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 9002893911361545863218) (lf 3178789) (lf 3178789))) (node (node (lf 1466515) (lf 927841589735833654) (lf 1466515) (lf 1466515)) (node (lf 12685058205) (lf 882780298318872584) (lf 12685058205) (lf 12685058205)) (node (lf 62129722466349) (lf 135247849373716) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 1099005866521034856) (lf 3424599) (lf 3424599))) (node (node (lf 86441664369572614550765582) (lf 1135024764781297750) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1468220762757849154) (lf 1108000966181830664) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 9372063017957968363734) (lf 945863683954212886) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 3416479)) (node (node (lf 3288719399) (lf 7822131141761518780444) (lf 3288719399) (lf 3288719399)) (node (lf 1089988771796639890) (lf 945853787678326796) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204511772862) (lf 135254024044580) (lf 140204511772862) (lf 140204511772862)) (lf 1116976278525206552))) (node (node (node (lf 95117487743109) (lf 963864884029186092) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825655833) (lf 891790796242821134) (lf 3825655833) (lf 3825655833)) (node (lf 1925351) (lf 945864782928986126) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 9003056040948131495986) (lf 3195179) (lf 3195179))) (node (node (lf 10256777044239291973655) (lf 954865386523361338) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819325111) (lf 9002686722688942260232) (lf 12819325111) (lf 12819325111)) (node (lf 62129856913489) (lf 1044943972181000212) (lf 62129856913489) (lf 62129856913489)) (node (lf 3228003) (lf 137447141654636) (lf 3228003) (lf 3228003))) (node (node (lf 161631296618535) (lf 1144050655733727352) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754491495030974873608) (lf 7231763265011608305676) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16712130745) (lf 1108000967121354774) (lf 16712130745) (lf 16712130745)) (lf 734173610343907344)) (node (node (lf 3288719401) (lf 6641602572536254922782) (lf 3288719401) (lf 3288719401)) (node (lf 1540295950055694406) (lf 115458117042188) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 3318163) (lf 882803388063301670) (lf 3318163) (lf 3318163)) (lf 927831143905607708))) (node (node (node (lf 43433863536651) (lf 918829992434565166) (lf 43433863536651) (lf 43433863536651)) (node (lf 16711622825) (lf 115461875310660) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642281) (lf 1098956382189502478) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 115461875138628) (lf 3506497) (lf 3506497))) (node (node (lf 10330428900450345598984) (lf 1117002669690388552) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 466977) (lf 1044909887320277000) (lf 466977) (lf 466977)) (node (lf 16846315699) (lf 135247849963540) (lf 16846315699) (lf 16846315699)) (lf 3260783)) (node (node (lf 101166882300040) (lf 6641539514444890226704) (lf 101166882300040) (lf 101166882300040)) (node (lf 15772377293) (lf 1098955282677137420) (lf 15772377293) (lf 15772377293)) (node (lf 140204713140459) (lf 127550328455204) (lf 140204713140459) (lf 140204713140459)) (lf 954842291477438480)) (node (node (lf 11879653521) (lf 7527109338470707314718) (lf 11879653521) (lf 11879653521)) (node (lf 2040023) (lf 78072573493262) (lf 2040023) (lf 2040023)) (node (lf 3293455) (lf 1126007667169984550) (lf 3293455) (lf 3293455)) (lf 837759151492251678))))) (node (node (node (node (node (lf 1204357) (lf 963857187447791646) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 6641611587432091074604) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040009) (lf 675618011847245838) (lf 2040009) (lf 2040009)) (node (lf 3490065) (lf 1098987168514752550) (lf 3490065) (lf 3490065))) (node (node (lf 9961593105864873598986) (lf 981880387217866798) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8254890043) (lf 108859033698337) (lf 8254890043) (lf 8254890043)) (node (lf 136905372803303) (lf 82465788182548) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 1044942873072304196) (lf 3227973) (lf 3227973))) (node (node (lf 101165338640520) (lf 1144024264971190339) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564857) (lf 1125974681820905480) (lf 1564857) (lf 1564857)) (node (lf 66528305913909) (lf 882787994900398102) (lf 66528305913909) (lf 66528305913909)) (lf 3441009)) (node (node (lf 3154485259) (lf 8043492064049366286352) (lf 3154485259) (lf 3154485259)) (node (lf 15705260238) (lf 7231799293808627335180) (lf 15705260238) (lf 15705260238)) (node (lf 140204578660539) (lf 137447141064740) (lf 140204578660539) (lf 140204578660539)) (lf 1144003925214478352))) (node (node (node (lf 84122371432581) (lf 900812289283219496) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702859460787) (lf 8855337969871575646252) (lf 134702859460787) (lf 134702859460787)) (node (lf 6241820749) (lf 1107963581577854990) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 135247849947174) (lf 3391773) (lf 3391773))) (node (node (lf 79724190736521) (lf 954862087988478004) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 7305550239107557474312) (lf 4094074925) (lf 4094074925)) (node (lf 893035) (lf 134148203511828) (lf 893035) (lf 893035)) (node (lf 3391821) (lf 1044943972449714246) (lf 3391821) (lf 3391821))) (node (node (lf 10478020867438799912972) (lf 1080980469741125716) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 117111478853765) (lf 945864782526332936) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826975031351) (lf 1098960780235423766) (lf 69826975031351) (lf 69826975031351)) (lf 3424633)) (node (node (lf 3020201997) (lf 6641602569237720039448) (lf 3020201997) (lf 3020201997)) (node (lf 5436465169) (lf 801717702841647116) (lf 5436465169) (lf 5436465169)) (node (lf 139105000128700) (lf 115462009045028) (lf 139105000128700) (lf 139105000128700)) (lf 918823944382414872))) (node (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 639588115115261964) (lf 135802102669491) (lf 135802102669491)) (node (lf 778273) (lf 801718806245687310) (lf 778273) (lf 778273)) (node (lf 3326245) (lf 891810590002561074) (lf 3326245) (lf 3326245))) (node (node (lf 46732801155093) (lf 1080963973643788342) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 1098953083653881864) (lf 1564735) (lf 1564735)) (node (lf 13429788191944845393964) (lf 1044932977064558612) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3539291) (lf 135254024044652) (lf 3539291) (lf 3539291))) (node (node (lf 270367) (lf 1117012562409111619) (lf 270367) (lf 270367)) (node (lf 126457663258823) (lf 9076842994153359736840) (lf 126457663258823) (lf 126457663258823)) (node (lf 9372058511608756486326) (lf 9076680872263355498518) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 3441023)) (node (node (lf 7449600047) (lf 6641602571436743295004) (lf 7449600047) (lf 7449600047)) (node (lf 1531287651155091524) (lf 945863683283124236) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1056889) (lf 1126027458379579428) (lf 1056889) (lf 1056889)) (lf 711654507528044572))) (node (node (node (lf 112711552966797) (lf 1116987273641484332) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 127550328414228) (lf 3825541145) (lf 3825541145)) (node (lf 1990819) (lf 9224263827654508593166) (lf 1990819) (lf 1990819)) (node (lf 3162419) (lf 9076897060438632464434) (lf 3162419) (lf 3162419))) (node (node (lf 100615985488019) (lf 1080966172667043898) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292319) (lf 882780298319003656) (lf 12819292319) (lf 12819292319)) (node (lf 16175136944) (lf 14093746196) (lf 16175136944) (lf 16175136944)) (lf 3211625)) (node (node (lf 31338833174565) (lf 6346364587667236257808) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 639588120282644492) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056315) (lf 1107967979624955926) (lf 2056315) (lf 2056315)) (lf 783715955024183312)) (node (node (lf 7583703085) (lf 9150359766565317345310) (lf 7583703085) (lf 7583703085)) (node (lf 14430134423) (lf 1044912086746726412) (lf 14430134423) (lf 14430134423)) (node (lf 3514795) (lf 97863917256742) (lf 3514795) (lf 3514795)) (lf 1116982328255512604)))) (node (node (node (node (lf 9463472261) (lf 1116982328389730334) (lf 9463472261) (lf 9463472261)) (node (lf 168229171806259) (lf 7527082324569524437036) (lf 168229171806259) (lf 168229171806259)) (node (lf 1794139) (lf 675618016813301774) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 14093746214) (lf 3293461) (lf 3293461))) (node (node (lf 113811198828687) (lf 1116988376039227438) (lf 113811198828687) (lf 113811198828687)) (node (lf 11585104751533025091634) (lf 630578717172793352) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 136905372803241) (lf 115458787426324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 107759522381892) (lf 3162439) (lf 3162439))) (node (node (lf 12550643859) (lf 1135019267223158860) (lf 12550643859) (lf 12550643859)) (node (lf 1515697) (lf 8560090965708674318344) (lf 1515697) (lf 1515697)) (node (lf 139104933028053) (lf 82470620135446) (lf 139104933028053) (lf 139104933028053)) (lf 3539313)) (node (node (lf 7181017099) (lf 7379472327789397770256) (lf 7181017099) (lf 7181017099)) (node (lf 12249124504285802504204) (lf 9002686724887965515788) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9372081034554964132026) (lf 1044932977064558628) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 711652308504789016))) (node (node (node (lf 110511187370117) (lf 963862690173468712) (lf 110511187370117) (lf 110511187370117)) (node (lf 134153036538034) (lf 9298113870836938735660) (lf 134153036538034) (lf 134153036538034)) (node (lf 6241755165) (lf 891790796242862094) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1108019656671526950) (lf 3522845) (lf 3522845))) (node (node (lf 79724123619464) (lf 1116991674574110772) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107757) (lf 639585921259388936) (lf 8389107757) (lf 8389107757)) (node (lf 2056427) (lf 107756703236116) (lf 2056427) (lf 2056427)) (node (lf 3539279) (lf 108859034009670) (lf 3539279) (lf 3539279))) (node (node (lf 85837127663781805736230924) (lf 1144030862041055299) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026932878649892996) (lf 9002902895471056437256) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 140204444672215) (lf 7305712376390724501526) (lf 140204444672215) (lf 140204444672215)) (lf 3539321)) (node (node (lf 59926403915789) (lf 6198817663272125448220) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 1044912086343532556) (lf 7583965257) (lf 7583965257)) (node (lf 69827243729007) (lf 1098987168514752548) (lf 69827243729007) (lf 69827243729007)) (lf 963859940656201752))) (node (node (node (lf 24740957921293) (lf 900814488306475052) (lf 24740957921293) (lf 24740957921293)) (node (lf 9076653869361651925142) (lf 115458116427788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084340327048937504) (lf 945863683417341966) (lf 12987084340327048937504) (lf 12987084340327048937504)) (node (lf 3260711) (lf 1044950574217101362) (lf 3260711) (lf 3260711))) (node (node (lf 1237015) (lf 1135007169977540662) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 6567716504954852261896) (lf 8523341883) (lf 8523341883)) (node (lf 69826438094895) (lf 1107983372787269652) (lf 69826438094895) (lf 69826438094895)) (node (lf 3440993) (lf 137453047332974) (lf 3440993) (lf 3440993))) (node (node (lf 1466531) (lf 1117024657037197379) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 1125974681821478920) (lf 44535120453701) (lf 44535120453701)) (node (lf 13872528070710259515448) (lf 891795196839772182) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 94568939282476)) (node (node (lf 12752126127) (lf 9298113862040845713436) (lf 12752126127) (lf 12752126127)) (node (lf 16443416787) (lf 9076680866765797359628) (lf 16443416787) (lf 16443416787)) (node (lf 3195139) (lf 137447141638180) (lf 3195139) (lf 3195139)) (lf 783715955829489692))) (node (node (node (lf 918828892453707908) (lf 1144008871808360492) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416639145) (lf 14093156385) (lf 12416639145) (lf 12416639145)) (node (lf 16443547845) (lf 1098993767329726478) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 8560181070686570725444) (lf 3326259) (lf 3326259))) (node (node (lf 963870386017198226) (lf 1144016570873266234) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325151) (lf 74774172958728) (lf 17114325151) (lf 17114325151)) (node (lf 16846332147) (lf 137453047332884) (lf 16846332147) (lf 16846332147)) (lf 3244397)) (node (node (lf 57727112241161) (lf 6198808649475800924176) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 76968364245004) (lf 15638012101) (lf 15638012101)) (node (lf 68727731871803) (lf 9076897045045469675542) (lf 68727731871803) (lf 68727731871803)) (lf 819744752043212816)) (node (node (lf 11879702701) (lf 7822203200455068467230) (lf 11879702701) (lf 11879702701)) (node (lf 135804116164807) (lf 675618010907705358) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178765) (lf 891820483057057830) (lf 3178765) (lf 3178765)) (lf 1144000075715338268)))) (node (node (node (node (lf 1122313) (lf 774711505823563816) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8043591158634331406380) (lf 1482805) (lf 1482805)) (node (lf 1558312547588472923) (lf 801718802353258510) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3326231) (lf 137453047332902) (lf 3326231) (lf 3326231))) (node (node (lf 113261375897743) (lf 1144009973803499566) (lf 113261375897743) (lf 113261375897743)) (node (lf 16845889723) (lf 630578721870413832) (lf 16845889723) (lf 16845889723)) (node (lf 9150666052579048063144) (lf 2550431764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 1126007667170328644) (lf 3293511) (lf 3293511))) (node (node (lf 14698373279) (lf 1080977171206242382) (lf 14698373279) (lf 14698373279)) (node (lf 1613893) (lf 9076599799773481287688) (lf 1613893) (lf 1613893)) (node (lf 9298276040563618513108) (lf 1125982378402283542) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3342709)) (node (node (lf 7181131787) (lf 9150359758868735950864) (lf 7181131787) (lf 7181131787)) (node (lf 61028197523471) (lf 891789696731217932) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727732084845) (lf 1107983372787269668) (lf 68727732084845) (lf 68727732084845)) (lf 783715955561054232))) (node (node (node (lf 756688309946753156) (lf 1116985074618228776) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 34638307680295) (lf 9298113875234985246772) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604059) (lf 78072707858446) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 945863685833261106) (lf 3473695) (lf 3473695))) (node (node (lf 1237139) (lf 837769597188259894) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 74769206771720) (lf 12685107357) (lf 12685107357)) (node (lf 59930564993069) (lf 7248068628) (lf 59930564993069) (lf 59930564993069)) (node (lf 3473749) (lf 9224471024023693590598) (lf 3473749) (lf 3473749))) (node (node (lf 10551816850933027094542) (lf 1080981565829988419) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 47834058006599) (lf 115457848606728) (lf 47834058006599) (lf 47834058006599)) (node (lf 140204310323415) (lf 9002812831175090257942) (lf 140204310323415) (lf 140204310323415)) (lf 3277179)) (node (node (lf 103365905588364) (lf 7379409283991684235292) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410819158163) (lf 1125976880844161036) (lf 120410819158163) (lf 120410819158163)) (node (lf 115457138711701987074490430) (lf 14093746212) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1080953530968047640))) (node (node (node (lf 9887797121270329483274) (lf 927836086473351212) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1515577) (lf 78073982910478) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 9002893891570336563214) (lf 1925349) (lf 1925349)) (node (lf 3506473) (lf 1108000969000402994) (lf 3506473) (lf 3506473))) (node (node (lf 47832447049751) (lf 918836589504331834) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243487) (lf 8559964864919107715080) (lf 4228243487) (lf 4228243487)) (node (lf 1974385) (lf 1098986069003108372) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 1099005860212752488) (lf 3539297) (lf 3539297))) (node (node (lf 160532187643941) (lf 1144046255204073539) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 639588115316588556) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130805) (lf 115458788130838) (lf 16712130805) (lf 16712130805)) (lf 734170311808974864)) (node (node (lf 12752117902) (lf 7379454321087469649950) (lf 12752117902) (lf 12752117902)) (node (lf 1761367) (lf 891789699415851020) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 1108019656671526948) (lf 3260675) (lf 3260675)) (lf 900809546141335580))) (node (node (node (lf 43433863553039) (lf 837765199141748782) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622745) (lf 7382286369) (lf 12416622745) (lf 12416622745)) (node (lf 16577781959) (lf 78072708431886) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 9076689904751377694788) (lf 3408193) (lf 3408193))) (node (node (lf 31337759301653) (lf 963880282359513160) (lf 31337759301653) (lf 31337759301653)) (node (lf 516129) (lf 882780298319020040) (lf 516129) (lf 516129)) (node (lf 16577880275) (lf 7382859796) (lf 16577880275) (lf 16577880275)) (lf 3162479)) (node (node (lf 89464347826477860678565896) (lf 6198817656675055681552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044945627757707400) (lf 115458116321292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13946297033705294348346) (lf 107756703236132) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 918813493921603600)) (node (node (lf 11879686313) (lf 7896017198347805163550) (lf 11879686313) (lf 11879686313)) (node (lf 1108003719927611542) (lf 882783596853755918) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 107759522054182) (lf 3211535) (lf 3211535)) (lf 783713201077731358)))) (node (node (node (node (lf 40134926082057) (lf 810740302842593320) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987412517) (lf 9371756731943835041836) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056411) (lf 1044913185855143950) (lf 2056411) (lf 2056411)) (node (lf 3473689) (lf 1108013059601661990) (lf 3473689) (lf 3473689))) (node (node (lf 44531361882121) (lf 900818892459933748) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 639585916293333000) (lf 4094124085) (lf 4094124085)) (node (lf 9150666052578913616040) (lf 14093156372) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424585) (lf 115462009372742) (lf 3424585) (lf 3424585))) (node (node (lf 119859250954386) (lf 1135020364117164099) (lf 119859250954386) (lf 119859250954386)) (node (lf 1459212463588810818) (lf 8560172030501967134728) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 2023543) (lf 115458787557398) (lf 2023543) (lf 2023543)) (lf 3252619)) (node (node (lf 1342130966965354506) (lf 6346391613663047041048) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 13893157006) (lf 76973196214284) (lf 13893157006) (lf 13893157006)) (node (lf 114852675792889672121417788) (lf 1044942872669356068) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 819744752580083736))) (node (node (node (lf 900812294652559497) (lf 783720904101576748) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 65424633258007) (lf 74769341095944) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 7231925395697705566222) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 9076680887656518287410) (lf 3195173) (lf 3195173))) (node (node (lf 1728659) (lf 954863187500105782) (lf 1728659) (lf 1728659)) (node (lf 16980091061) (lf 891787497707831304) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 137447141064724) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359067) (lf 1108013065775792232) (lf 3359067) (lf 3359067))) (node (node (lf 10671546511) (lf 1135024762163740739) (lf 10671546511) (lf 10671546511)) (node (lf 118211393167559) (lf 1126015364691345416) (lf 118211393167559) (lf 118211393167559)) (node (lf 9372063017957968363702) (lf 8560172038198548529174) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 3506557)) (node (node (lf 3288719375) (lf 7895918118056491204636) (lf 3288719375) (lf 3288719375)) (node (lf 1089990970819895442) (lf 801717706734059532) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 17114808510) (lf 137453047332900) (lf 17114808510) (lf 17114808510)) (lf 1134996726496591896))) (node (node (node (lf 95118293082253) (lf 981879282807103532) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 78072707817486) (lf 8120639543) (lf 8120639543)) (node (lf 1990887) (lf 8560181040999756775438) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9076843017243103920178) (lf 3244331) (lf 3244331))) (node (node (lf 1252047979033116695) (lf 963872585778118714) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325103) (lf 9076473698983914684424) (lf 12819325103) (lf 12819325103)) (node (lf 111225898279995991998988336) (lf 108859033698324) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260771) (lf 1108019656671527020) (lf 3260771) (lf 3260771))) (node (node (lf 161631833489447) (lf 1144050653250650179) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101532530700077023240) (lf 7305550241306580729868) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712114409) (lf 1126015365630869526) (lf 16712114409) (lf 16712114409)) (lf 756694357259911184)) (node (node (lf 3288719377) (lf 7379472335485979164702) (lf 3288719377) (lf 3288719377)) (node (lf 1540295950055694358) (lf 115458117058572) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3326211) (lf 891810587452260390) (lf 3326211) (lf 3326211)) (lf 954852741669879836))) (node (node (node (lf 43433863667727) (lf 927837191689322542) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 107759522054177) (lf 16711622809) (lf 16711622809)) (node (lf 62129453998121) (lf 1107963581578461198) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 115461875155012) (lf 3522881) (lf 3522881))) (node (node (lf 10330428900450345582600) (lf 1117002666804314179) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1056825) (lf 74774038757384) (lf 1056825) (lf 1056825)) (node (lf 16309182643) (lf 1108019656671526932) (lf 16309182643) (lf 16309182643)) (lf 3285391)) (node (node (lf 127555698294953) (lf 6862900443329807499280) (lf 127555698294953) (lf 127555698294953)) (node (lf 15772377295) (lf 1107962482066096140) (lf 15772377295) (lf 15772377295)) (node (lf 140204713140443) (lf 7248068644) (lf 140204713140443) (lf 140204713140443)) (lf 963859940119330832)) (node (node (lf 16174686377) (lf 7822257243650597011486) (lf 16174686377) (lf 16174686377)) (node (lf 1761433) (lf 78072707710990) (lf 1761433) (lf 1761433)) (node (lf 3375377) (lf 115462009045030) (lf 3375377) (lf 3375377)) (lf 900809546275553310))))) (node (node (node (node (node (lf 1335429) (lf 981874339568369694) (lf 1335429) (lf 1335429)) (node (lf 1378133375436881971) (lf 6715425585324827770924) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1646745) (lf 6567716508253387145230) (lf 1646745) (lf 1646745)) (node (lf 3522833) (lf 1107994367903711270) (lf 3522833) (lf 3522833))) (node (node (lf 96217938927759) (lf 981880382318731310) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228341811) (lf 127557442535457) (lf 4228341811) (lf 4228341811)) (node (lf 136905372803301) (lf 82465922400276) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260741) (lf 9003056050843736145988) (lf 3260741) (lf 3260741))) (node (node (lf 10671595667) (lf 963882481382768716) (lf 10671595667) (lf 10671595667)) (node (lf 1564849) (lf 7231925392399170682888) (lf 1564849) (lf 1564849)) (node (lf 68727329169461) (lf 891795194289356822) (lf 68727329169461) (lf 68727329169461)) (lf 3457393)) (node (node (lf 7181033517) (lf 9297870661063897497616) (lf 7181033517) (lf 7181033517)) (node (lf 1679437) (lf 7305586270103599759372) (lf 1679437) (lf 1679437)) (node (lf 9372081034555501134042) (lf 882803388063301668) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 1143993478645571600))) (node (node (node (lf 92918464454789) (lf 918826693899681832) (lf 92918464454789) (lf 92918464454789)) (node (lf 103366442524850) (lf 9150485875051465343020) (lf 103366442524850) (lf 103366442524850)) (node (lf 8389369941) (lf 1125977980355772430) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 134148204118054) (lf 3440925) (lf 3440925))) (node (node (lf 97316511015053) (lf 963869287243235380) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074909) (lf 945833996200296456) (lf 4094074909) (lf 4094074909)) (node (lf 8255299691) (lf 135247849357332) (lf 8255299691) (lf 8255299691)) (node (lf 3490125) (lf 1044943972583931974) (lf 3490125) (lf 3490125))) (node (node (lf 10478164982626875768844) (lf 1117009266760155220) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 117111747289221) (lf 8560181037701221892104) (lf 117111747289221) (lf 117111747289221)) (node (lf 1684415537923154006) (lf 1107967979624382486) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3449251)) (node (node (lf 7315234853) (lf 7822194189957278826520) (lf 7315234853) (lf 7315234853)) (node (lf 5436448841) (lf 882782497342275596) (lf 5436448841) (lf 5436448841)) (node (lf 16980590780) (lf 1044943972181000228) (lf 16980590780) (lf 16980590780)) (lf 927831143637172248))) (node (node (node (lf 42332338626571) (lf 837764099630121004) (lf 42332338626571) (lf 42332338626571)) (node (lf 135801968418967) (lf 675616918576742412) (lf 135801968418967) (lf 135801968418967)) (node (lf 1056861) (lf 801718806379905038) (lf 1056861) (lf 1056861)) (node (lf 3162407) (lf 891810590136778802) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 1116992774085738550) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341815) (lf 1125974681820758024) (lf 4228341815) (lf 4228341815)) (node (lf 69826572574799) (lf 97863783038996) (lf 69826572574799) (lf 69826572574799)) (node (lf 3318163) (lf 137453047332972) (lf 3318163) (lf 3318163))) (node (node (lf 270365) (lf 1135026961187029059) (lf 270365) (lf 270365)) (node (lf 126458200129735) (lf 9224416946743304585224) (lf 126458200129735) (lf 126458200129735)) (node (lf 2039929) (lf 9224254824853300346902) (lf 2039929) (lf 2039929)) (lf 3473791)) (node (node (lf 7449468943) (lf 9371720694350722990108) (lf 7449468943) (lf 7449468943)) (node (lf 1531287651155091476) (lf 882782500026875916) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1056881) (lf 7382859812) (lf 1056881) (lf 1056881)) (lf 756694358065217564))) (node (node (node (lf 774704907479523460) (lf 1135001675037114412) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120639529) (lf 891795194289332246) (lf 8120639529) (lf 8120639529)) (node (lf 1089999768121016482) (lf 1044950571801182222) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3195187) (lf 9224471013028577312818) (lf 3195187) (lf 3195187))) (node (node (lf 118209782210711) (lf 1116994973108994106) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 891787497707962376) (lf 17114325175) (lf 17114325175)) (node (lf 1974448) (lf 14093762580) (lf 1974448) (lf 1974448)) (lf 3309929)) (node (node (lf 22542605918217) (lf 6420151563962208682000) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 9224011624975863758860) (lf 15638012103) (lf 15638012103)) (node (lf 69827377979483) (lf 1098960780236013590) (lf 69827377979483) (lf 69827377979483)) (lf 783705504496336912)) (node (node (lf 3288670225) (lf 6641611579735509680158) (lf 3288670225) (lf 3288670225)) (node (lf 16577650887) (lf 9076842996352382992396) (lf 16577650887) (lf 16577650887)) (node (lf 3547567) (lf 1098976173398310950) (lf 3547567) (lf 3547567)) (lf 1116978477548462108)))) (node (node (node (node (lf 13221568645) (lf 1134996726899245086) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 7600869300864496861228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1558312547588472923) (lf 9002686725987477143566) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3326229) (lf 14093762598) (lf 3326229) (lf 3326229))) (node (node (lf 95668115996815) (lf 1116988373153112110) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107379) (lf 6567671468958578475016) (lf 12685107379) (lf 12685107379)) (node (lf 132506789159081) (lf 82470754238484) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 1126007667170312260) (lf 3211591) (lf 3211591))) (node (node (lf 14698127507) (lf 1135019264605519939) (lf 14698127507) (lf 14698127507)) (node (lf 104466222612656) (lf 801715507710803976) (lf 104466222612656) (lf 104466222612656)) (node (lf 139104933028021) (lf 82470754353174) (lf 139104933028021) (lf 139104933028021)) (lf 3178869)) (node (node (lf 3959808011) (lf 7895981161854204739600) (lf 3959808011) (lf 3959808011)) (node (lf 13758931085) (lf 9076473701182937939980) (lf 13758931085) (lf 13758931085)) (node (lf 9298289549712696230074) (lf 97863783039012) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 756694357796782104))) (node (node (node (lf 92919001391241) (lf 1080956280485314600) (lf 92919001391241) (lf 92919001391241)) (node (lf 134153036562613) (lf 8855419034664868462636) (lf 134153036562613) (lf 134153036562613)) (node (lf 8389369885) (lf 115458250686478) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 1126034055449444390) (lf 3359007) (lf 3359007))) (node (node (lf 96766755192972) (lf 1135006073083625524) (lf 96766755192972) (lf 96766755192972)) (node (lf 8389107741) (lf 9002650693891923230728) (lf 8389107741) (lf 8389107741)) (node (lf 62129722712109) (lf 108856349081620) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375445) (lf 1098987168515080262) (lf 3375445) (lf 3375445))) (node (node (lf 12684861581) (lf 981902377450422358) (lf 12684861581) (lf 12684861581)) (node (lf 1026937276696404100) (lf 9076689871766028861448) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 140204444672183) (lf 945853788349415446) (lf 140204444672183) (lf 140204444672183)) (lf 3187075)) (node (node (lf 103365905588364) (lf 6346391615862070296604) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436416017) (lf 76973062012940) (lf 5436416017) (lf 5436416017)) (node (lf 69827243728991) (lf 1107994367903711268) (lf 69827243728991) (lf 69827243728991)) (lf 963853888912908312))) (node (node (node (lf 42333143965709) (lf 918828892922937388) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107986675685277846) (lf 115458117214220) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 876611) (lf 8560172033800502018062) (lf 876611) (lf 876611)) (node (lf 3309863) (lf 115460667179058) (lf 3309863) (lf 3309863))) (node (node (lf 30238650343447) (lf 1144014371850010678) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 7231799291609604079624) (lf 4228309039) (lf 4228309039)) (node (lf 13503584177088541573166) (lf 891820483057057812) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3473761) (lf 1126034061355073652) (lf 3473761) (lf 3473761))) (node (node (lf 29140078370853) (lf 1135039058432458864) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 1098953083654619144) (lf 57729259987013) (lf 57729259987013)) (node (lf 13872528070710259417144) (lf 9076689879462610255894) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 95668450910254)) (node (node (lf 11812593806) (lf 6346436652957855711262) (lf 11812593806) (lf 11812593806)) (node (lf 134704470319301) (lf 9224254819355742208012) (lf 134704470319301) (lf 134704470319301)) (node (lf 3219847) (lf 134148204118052) (lf 3219847) (lf 3219847)) (lf 783712101566103580))) (node (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 127550328438817) (lf 12416639129) (lf 12416639129)) (node (lf 134155989721284) (lf 1126015365093998606) (lf 134155989721284) (lf 134155989721284)) (node (lf 3391803) (lf 891820485607211076) (lf 3391803) (lf 3391803))) (node (node (lf 963870386419851410) (lf 1144016568389754938) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9371806279240076607646) (lf 1098953083654012936) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16443662547) (lf 127550731649044) (lf 16443662547) (lf 16443662547)) (lf 3260781)) (node (node (lf 57727112224777) (lf 7379400270195359711248) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490495625) (lf 801717702841499660) (lf 13490495625) (lf 13490495625)) (node (lf 69827243499579) (lf 9224470997635414523926) (lf 69827243499579) (lf 69827243499579)) (lf 837759150552727568)) (node (node (lf 11879702697) (lf 6862999530218191224862) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 78067741655054) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244301) (lf 115461874810918) (lf 3244301) (lf 3244301)) (lf 756694358199435294)))) (node (node (node (node (lf 22541666230281) (lf 774711499381112872) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638579237) (lf 8855247897879028072492) (lf 31339638579237) (lf 31339638579237)) (node (lf 16846119123) (lf 882783596853886990) (lf 16846119123) (lf 16846119123)) (node (lf 3375385) (lf 127550597431334) (lf 3375385) (lf 3375385))) (node (node (lf 1187857) (lf 1144009971319988270) (lf 1187857) (lf 1187857)) (node (lf 16845856947) (lf 9076428662987640897544) (lf 16845856947) (lf 16845856947)) (node (lf 8855486620552901755048) (lf 97859890610196) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342663) (lf 9224480030123436720196) (lf 3342663) (lf 3342663))) (node (node (lf 102265185861778) (lf 1080977167783411779) (lf 102265185861778) (lf 102265185861778)) (node (lf 46734412161093) (lf 9224173752363426136072) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298276040563618513076) (lf 801723200399786006) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3162487)) (node (node (lf 1342104577880981514) (lf 5829873772398985314328) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 12322920488879407095878) (lf 115458116452364) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 68727732019293) (lf 1125997771565187108) (lf 68727732019293) (lf 68727732019293)) (lf 783709902542848024))) (node (node (node (lf 900803498022609028) (lf 1134999476013858856) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 34638307680279) (lf 7896107283534492270646) (lf 34638307680279) (lf 34638307680279)) (node (lf 6376087583) (lf 1098956382188912654) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 8560172053591711318066) (lf 3490079) (lf 3490079))) (node (node (lf 12013723795) (lf 900819991971561526) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 74769340989448) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930637) (lf 7382286356) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 127557442568296) (lf 3359063) (lf 3359063))) (node (node (lf 10551960982613844549654) (lf 1117010366271782998) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1468216364308684866) (lf 115457848623112) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 140204310323383) (lf 9076599807470062682134) (lf 140204310323383) (lf 140204310323383)) (lf 3375485)) (node (node (lf 12617883788) (lf 7526983236581629083676) (lf 12617883788) (lf 12617883788)) (node (lf 1089990970954121427) (lf 7231925394598193938444) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204578889919) (lf 14093762596) (lf 140204578889919) (lf 140204578889919)) (lf 1080947480969371672))) (node (node (node (lf 9887797121271134789642) (lf 954857689941966892) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825655861) (lf 78073982926862) (lf 3825655861) (lf 3825655861)) (node (lf 1990885) (lf 9076680867865308987406) (lf 1990885) (lf 1990885)) (node (lf 3522857) (lf 1044932977333436466) (lf 3522857) (lf 3522857))) (node (node (lf 1252030385236410391) (lf 927843788759089210) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341871) (lf 675614718144200712) (lf 8523341871) (lf 8523341871)) (node (lf 62129856946281) (lf 1107993268392067092) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162467) (lf 1108013059601711208) (lf 3162467) (lf 3162467))) (node (node (lf 160532187676709) (lf 1135043456478969976) (lf 160532187676709) (lf 160532187676709)) (node (lf 12101532530700077023300) (lf 639588115450806284) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712130793) (lf 115458788147222) (lf 16712130793) (lf 16712130793)) (lf 734172510832263184)) (node (node (lf 1450033) (lf 7600815249972386922526) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 9224263826554996965388) (lf 65427317907527) (lf 65427317907527)) (node (lf 3285391) (lf 1126034055449444388) (lf 3285391) (lf 3285391)) (lf 918823944650850332))) (node (node (node (lf 25840603750411) (lf 900815593925050414) (lf 25840603750411) (lf 25840603750411)) (node (lf 16711622837) (lf 1044932977064558625) (lf 16711622837) (lf 16711622837)) (node (lf 1908841) (lf 1098956382189486094) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9224263857341322543172) (lf 3440961) (lf 3440961))) (node (node (lf 84626873552489231146975240) (lf 1080973872671359048) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 499761) (lf 891787497707978760) (lf 499761) (lf 499761)) (node (lf 16577880243) (lf 134148204101652) (lf 16577880243) (lf 16577880243)) (lf 3211631)) (node (node (lf 128104984289417) (lf 6346391609265000529936) (lf 128104984289417) (lf 128104984289417)) (node (lf 14698537165) (lf 1044912086343385100) (lf 14698537165) (lf 14698537165)) (node (lf 13946306040904549089338) (lf 108856349081636) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 927831143100301328)) (node (node (lf 11879686289) (lf 7379517371482252951582) (lf 11879686289) (lf 11879686289)) (node (lf 1761493) (lf 891790796242714638) (lf 1761493) (lf 1761493)) (node (lf 3244303) (lf 1098986069003108390) (lf 3244303) (lf 3244303)) (lf 810737553727979550)))) (node (node (node (node (lf 1188989885655154697) (lf 819747502097350696) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 64324987412501) (lf 7379535393577343860780) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869909) (lf 78072573624334) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 1126027458379579430) (lf 3490073) (lf 3490073))) (node (node (lf 82209907429036952849072140) (lf 918833290969448500) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 639585916427550728) (lf 4094124077) (lf 4094124077)) (node (lf 1925227) (lf 127550328438804) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 1098993771087822918) (lf 3457353) (lf 3457353))) (node (node (lf 119859250970770) (lf 1144027565989544014) (lf 119859250970770) (lf 119859250970770)) (node (lf 1459212463857246274) (lf 882780301137838088) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 69827109511255) (lf 1044917583901671446) (lf 69827109511255) (lf 69827109511255)) (lf 3277175)) (node (node (lf 1342130966965370890) (lf 6420178589958019465240) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 5436465229) (lf 1098955282677268492) (lf 5436465229) (lf 5436465229)) (node (lf 114852675792886373586534460) (lf 107759522054180) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 819738699561877528))) (node (node (node (lf 1006739467) (lf 783720897659125804) (lf 1006739467) (lf 1006739467)) (node (lf 34638307581975) (lf 801715509120090120) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604047) (lf 7305712371992677990414) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 9224254840246463135794) (lf 3227941) (lf 3227941))) (node (node (lf 14161436819) (lf 963870386754863158) (lf 14161436819) (lf 14161436819)) (node (lf 12684992669) (lf 115457847885832) (lf 12684992669) (lf 12684992669)) (node (lf 13429788193594314408012) (lf 882803388063301652) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391835) (lf 1126027464285306984) (lf 3391835) (lf 3391835))) (node (node (lf 12819095703) (lf 1144031964036055126) (lf 12819095703) (lf 12819095703)) (node (lf 127007486189767) (lf 1044909887589253128) (lf 127007486189767) (lf 127007486189767)) (node (lf 9372063017957968232630) (lf 882787997585014806) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 3539325)) (node (node (lf 4228243495) (lf 8855148809891132719132) (lf 4228243495) (lf 4228243495)) (node (lf 1089990970954113170) (lf 801717706868277260) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 17114775742) (lf 127550731649060) (lf 17114775742) (lf 17114775742)) (lf 1144003925751349272))) (node (node (node (lf 112710479126669) (lf 1080958479508570156) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639465) (lf 78073983516686) (lf 3825639465) (lf 3825639465)) (node (lf 1892515) (lf 891790798793261070) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 1098976173398786098) (lf 3260715) (lf 3260715))) (node (node (lf 100615582834835) (lf 981886984287633466) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819325087) (lf 9224047651573859532808) (lf 12819325087) (lf 12819325087)) (node (lf 111225898279995991730552880) (lf 1098987168514752532) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309923) (lf 1126035154961088620) (lf 3309923) (lf 3309923))) (node (node (lf 161631833538599) (lf 1144052852273938499) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101532530700077006856) (lf 945833996468731916) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712114361) (lf 9003056025554968707094) (lf 16712114361) (lf 16712114361)) (lf 756683906732064784)) (node (node (lf 7583703087) (lf 7527046288075924013086) (lf 7583703087) (lf 7583703087)) (node (lf 12618104422856248573974) (lf 1098993767195508748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3350935) (lf 115460666703910) (lf 3350935) (lf 3350935)) (lf 963859940924637212))) (node (node (node (lf 9961448981879765196810) (lf 954858789453594670) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9150418326558640242840) (lf 1107993268392067105) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66527500509225) (lf 1125977980356378638) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 1098993770953605188) (lf 3547567) (lf 3547567))) (node (node (lf 10268893321) (lf 1135017068199903304) (lf 10268893321) (lf 10268893321)) (node (lf 401441) (lf 74774172975112) (lf 401441) (lf 401441)) (node (lf 2007157) (lf 1126034055449444372) (lf 2007157) (lf 2007157)) (lf 3309935)) (node (node (lf 127555161366664) (lf 7379409277394614468624) (lf 127555161366664) (lf 127555161366664)) (node (lf 14631420108) (lf 675616912335618060) (lf 14631420108) (lf 14631420108)) (node (lf 140204713140411) (lf 7382286372) (lf 140204713140411) (lf 140204713140411)) (lf 1080943082922860560)) (node (node (lf 16174686353) (lf 7896107270340352737310) (lf 16174686353) (lf 16174686353)) (node (lf 1745097) (lf 1098956382188765198) (lf 1745097) (lf 1745097)) (node (lf 3408145) (lf 1044943972181000230) (lf 3408145) (lf 3408145)) (lf 927831144039825438))))))
set_option maxRecDepth 524288 in
private def p29923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e6364844c860319ec18045dd8cf20c02001c5dd000504de0a281368273051409c4135828a04d2050c14b01410cee189833a8277051409d4fdf80223f7a7b7c14d1edd3dd61598f749fb3052c7ec4ee588463fa2501c5c71dc9084e0a68212841f05341074211829a0842329c7270ca519a61068669033919f6180844d140619f236bc4511dea1b5a339c67306014066180867f0cf93d86106819f0cd33d843344eed827a024237cc0a500d507562288eed0df1073e0e7830703a93fee2538ffa8ca30c4c32850179df618f2126c0b904993eb61898fac8e67129c2d68732a02b05a40a84f5f801a3e8a347cf5f02bd0cde347833682a308740a845fb8d8e17ea809c3d90675404622f800aa01f1524294500d88320e1238fc6fd0e3d1cd637e87349de33bc47a4500b86260cec77d865a9f270c4c19b463b82ae11447c9863aa0130c4c19d84d10d23401c3484f4386263d0a7a5c3131e96057a803c71d0df13bd6397863b02a51b662d685768cbb1b6432e47338aee3bd4399500588320efa801c0b5027a03ba800c0b5027a047a780c3131e013ffe324815c9ffb08e47894ffb8b5a134a7fcc13d01291bde39886f69e873d0c0af46e18dc2114277ec4511dfa0cda7eec1470186099407e462181fa0d747ee86209fef00640f1804d1f813fd615d81309fe707dc057462f83fe02c22fec2c30b4d0bde09c862f0e8617f4311809f05ee04aa26fc5c709bd13760ef84dc9fe3144c2d24fef83ee06d27f6c0bf077d3fae7dd86169f6b003c2358fb49fd3051c15081288d8b051c21b80d5026e18e620986c50c713f9e06880f89fcb051c155804d02593f8e03282bf1ee9330610e82211981180e226860301f11946328815c9fc3099c0ba4fdf871e01a2303c6071fbb19fc3514fdb8e16181636986049fb307ac1d8809e8d4b00ac005438b8e761a941c54fd789d611a423884669fab11940054fd3801e0d941964fd1829209a407c8fbd0aa13f3e39e862b8da618aa7e6c36500753f2e236846686330c4418c432186420e422f3c5e70c713d5e23d82671eae13827e4c365006d3f160a38fc49f8f051c13480c31f8b03f431281289f3b0abc217859b1f3a15327dcc1491f7119de18080fb0cee186e393861a9f8719dc1804f819f020c027e0c14901fa028c30d87270c013dae7b5812a9f7f09a42a680fd1f7b1cac30fc6d30c3d180e30d87270d99178e2f186028d8b179c3624fbb8e8618ba7dcc0fd0c4a04b27dbc52b0cce1c6639887189f6b0dc41964fb3863e3ec67cc81549f5f179c3034fad9dfa11427d5c41d0b0d3ea6340831e8e0f1b5c22846258c4a1cec30c449d8bc61c1a24dc49d08a6126a7d3c7290d3f1c2434f4fa5801a002a32bc5e70cad3e8e05a800a9f433c2c3464f9f855e10bc2a8859f1f3b1c8c39cc73b0e713e6e28084270aa20f1c358872286330c64345864502ad3e6632186898d8e1a227cbc5e70c413e5618d868188a21a047c9c72f0dad3e4614b81169f1f04f408c45e98e5e17a2793c64902bd19463288f2706713e3611c85ce9f1702f40054f898442055a7c3c42308621b427c2c5c504ba0b3c2918f838602153c7c0c5e10ced1b467b5812c821b043400543c9889a1b441e44f7d8b82107c2b7844d1efa16c27bfc44d0b6a3df67b386c88e831d043a187369ef70ad47bcc2db061d3dde186830503953dd60f681b49ee70ddc1ff83308ceb19d41804eef88a23bbc0cd454389ae134229fc53f08ba150a7b8c23919753dbe27b82109edb13cc29d49ab8b8217144d54a038bce1b52392c5c10b8a280a2f0c5e10e493dae22686250e761b2a368c6cb0d631cec35845e58bca1b4422646a78da61a9a7b4c2570a4a0c042da86731ecf1d0c3a046118e6218427b2c46b065d3d8e27984669ec31bf432f4f5f810a3d7632585f78e3a17da2dac5c10b693d6e39d86249eb3171c26f8f5786021c1c38486789eab1c7439946b78e861ada354c7030e861aa27a9c6590dd71cbc3754f518c92056a7a7c6d908a13d3632686138dfa184a7a5cf41066d1a5636386949e93010c0e0819e8cc73c7432345df8bbe198a7a3c5d90cc13d162ef86509e87194419d8f278bbe1a5a2fac7310be9173e2e7815e9e4308ec7938f209e831a54363864e8baf19a42eb85d58baa000a79fc00f00153cf609980ee9e770c7c2e5c6810b9617262e480028cbb128422845d38cba054c2e9863e8c8b177c3224f3989523be279bc011071e0cc279ac1571e673c7432c4f0380063c0c0ab46098e5e1822798c1c30335192622886490e621b62797c1c902bd3cb60b4815c9e5708ec789c4511e260832794c0110015173e32485cf0cce0832103c2071e4f057c792cee70ccd3c8e2e7864902b93c8611d820c8dbb1b742284f1f8cca3c76397863a9e373c5c78984509e33089c28b4f17843a082a2f6c72f0bd93c5610f845104163c4e36e8f118dfa19a2787cef103393c3632d85cf0c92056a2e8c5d100053c2e39786809e1302940494f0782be3bfe77f86488bb7114436f85d98bb617640014f0580063c0e31d872f0b913c0619d868f8d1e3bfe2e785cd8b9a000a77ec6d91df71cc43474ef988a23bbc0cf4ef78e3a197277ac5d30db71b6c2284ef387de0efa778c4511ddf1974776c71d0db53bae0af8ee98cb63b9e39886489dcb0eb40f4847d09bd) (ReplayFast.packedGroup 6 0x6ce0d9830b036d45961fc803aa2c701c416a813aa2c309a42a6515f87fe0fdc1a3515d85ce14e42df4ff1857a3fc28adc39b0701183e307868aa2b30b9c2de505586a241528abc1f1011602ba8aac5850b75454e17585bea2a3162c2c884ed0b51453e17385baa29b0d148a5c3f90691452626b84c29c87390c1a88e36a28f1a343669052a28b0d4418d402381e6008a8a1c41720ad450617280e7028544fe0fa82b3061d44f61e1831ca277010c001505b82ce056c82d8646a27313f41dd513783e613a289ac34f09023e4c34a86e68c2b037419d86150d2d436625590d8a26712b41c15131818203e2897c2c704ae19d22cec42f00a612f40958fcf0b3944b617385390b75429e25290a6a2570b042d3512982da120c374815ca24f0fe420380eca24b0034098512386da1262890c45f08b2125288fc417070508b6036806903ee02c2115c22d061208aa88ec41d070905460d38150a2370e1c88cc393070100fe01f85d8a22f0c7c3448712a22b0e1c82e511387263e4a888c38f1f69443e1cd8384a21b0c442ed510b906e20bc25c8814a2133d3c36a9052a20f3d9c2d9510588c611942c381150b11440e0528036a203178c31450ff84d2153c87ec4df093a1ca27edc1df09920ec426f8fdb014143ee0d38152a1f308e410450f786963e4a87ac5df033943ce7829044a1e3152426b894c8df3003437c46078c0e0d72869c5e10d9107560ea8ffaa15742ac86950ef8dba43b67888208a1d711f40a950e98086020a873c6df0985439626b8860a1c742ac29550e18626176a86fc4190705413e8278084a1bb0e3c1c050db80323f02244c035091200da86cc28b1e2514a611e8528a1af12840e48f50a1ab04c408b4f6b828e0aac0298f6aa1a716b4293505da0ba1312868c6cf0e0d433e0b4815a9e8f3d1c85350cd84420552865c31b1e161962864c16902a6198c0ad50c782b61ba67a286e8a18b08c410a820ea1870d3c77e50c18a92149a85fc4a9214d42f61a784ab1df942ee34a8f92a1730e1c18d50b78392056a85ac681063942ce417883909922062858c895098e2222857c1c302b5174e2e9819c805300a405950ad8386057a855c71f0db93f2e01f8fca8cd30a2c02086689e473c8c31e4eef83863bba854c49d0e8d429e020819a8daf069436b50a5869e41527d0cfa11f2541567c990550d19428e2548f95869e3e52850c2bf0369427e0f984e6a13b11b41e8836100220cba84dc4f9083602f41de50998696125a84bc2e3212b09bc125509383e202ca848c34b068d423e121815ca11b0f541e083baa117106c05e9056980f090c6035089847a0832843cb7507862f7a842c23b0411420e0fc84e6a1031c7c326507f87fa03a283ec15d1bf941ee0d48054a0f30f5419d4f61847a3d8283bc0bf042541d62298344a0e7177c380507188e60d1281fc371207d41be7828152a0db16442c382b70b5141ae006803aa0cb41940345069817e0842129c63f1dee0672127c253060a093a833c34f0635419615f81b0866311b41e78330a0c708ec5665061955e3e2454c505f8b1e16a418185bea0bb1bac383505b9e3a411282cc3cf07760014198505789f20efa82acf0b0635172e2e5831aa0a7135c240505189da11a4233504f8bf61982815c23d205541361b88f64a097003c1b2832ea09309a433e504788e60d8c1a2458d8b56162e2c684610b1541160b38152a087071c0cd5041838e3bba81fc00f1ec940ce2399032a07b0e1c261503b86a22b2281cc24302bd40de2f08744a06b07040af4233848208cc33e46ab8d561b2a819c363068d40c61fb8f64a05f0a04800502d88d6119a815c21d041140a6125902784de03aa812c3090361408e0b38f50a0430a041188212a03f07040cd501d834e055a80dc0a500713fde15e85a89fd31524284429585220a527f3c21f04110a5614a830e9fa30b0c0984fcd8e461ce42cd4fcb813201527e3c1a71f3d3efe1a883389f3f05bc0a947438ba2172477b8f1d033a055c14087429f3b0b042d44f8784363e1a7cdc21d1f0f082478fcf1f02ad3df62768fca8a533d3c38c85289ed30acc0da4f5789f60a5c05d82108e870854108473b840a055a17bc14705ed1cc61698f688e5f07a47ab46d1828e1b42393c1471f0d1c761668f7c8e230ebc7fb470f8b863e72362c4230d891c262e18f9e8dfb17147df46ed88523f1a372c5c31f3513762e384dc8da717147e846c7801e3f32361c1491fcd19fe1368248863f0c4418f45518b8a15422a7c5c50a9d152e2e2854a8257051c0954129828e04a2092c1470249049e0a38126825b051c09645b18b8216c22d9c5c10b650c76188831c86370c4418d454d8b8a153219cc3130671028e0a580a2813f052c04f44e18b8e138207ec14901f903e60a480f881ef052407b40fb829203ea2cdc5c30b35167e2e1859e8b3b170c2ce462d8cfe18b2350c6d30d8519c636986a08c6f1b4c31b40038ce2000a336c6710cd9185633886148c1f19c4307460d8d8e18322f8c6c70be11aae38486aa8d771c9c35d46b38e4e1aca34ec7270d391afe39d86be8cdf1cec33746bd8e861af2371c6fd0e21182e37e860a8dbf1c7437645ef8e3a17ba36ac7310dc917ae39885ea8d9f1cbc38746cd8e5e1b8a228c6df08a1113636a844c8d971b3c22646c98d9a113233dc6cb0899)) (q (ReplayFast.packedGroup 6 0x30ca5f7c31f1f661a2c5f78c329f7f07e40ff806a85730ae40d84bf797da47e48fd8bf7245a115c1e083bb077a0f541888417243247d4006845124161a547df51fba3f248b422a921123f6437a90cd22d08b2002a8e6c3111846307c9088c270b2a128c8e651f9a3f2486291ec2b10451486690c8c6ca47716542ba523982ae131491bc6df0c7d48d62558706a46716542858bef0e2942d618890b4a4631c1c78e901ca45b02fc115521b82aa405e80b8f92a433306c10a84b118d1485e25486e0a4172a641e18aaea3ff115c22991fe8a53152429451ff87c247de8af83baa1db175c10550e38946482a641c2e902853206610868918f712842284c7583e202c25f9cbf317fe086c6244319834e0c62631c155181f43b43204c0385d616f25fec5e70e592fce10e822117e51b3e78e8f0b0d9e055418e847f0a112fbe322901c97db31d45f791ff23f2318c5f68bfd0786486a5fecbfd09422fea5f6c3c10622115c5f68bff18f61b7438f8c03077644e490b4c0387aa0fb41f78c81181e090c29591c70b5647dc6414bed87820c4422b83c317fa1b74788871f24320f541f683ef18022fb4121852b238e16ac8fb8c0298c747fc9168c6321c60f0c63d84a71905438e5fe84a71805318e91683c10622115c8718c7b19061b74228871f0d2a318c1dd913917fe485e05c8c49181e485610d84b298c7318c1ea833906a22abc90a8c0f07c6485c12191c6a1c70f04188845707861b7478890e3243148960e190cea4330eec89c9219096a2fca871c3c321c60f945f650e386220f0c5fe86dd1e2248b425a83c308ae0f8c601921721c62fca5f7cbef1845487605f820e98eb487491284a918e94896912831108a61144344831d069648be1f08346a44b48948fa922d88aa105c1ce8384a44b11549128fa8a4570a0483452298a76489e8ac8540a44b0e1c86f522386a20c72910c367243f0fa41a3521d983631ac63684a9243a482c6344c75894a31d290ec22117f1403e0b4824302ba42048074bf798c60f0c5fb521b894a31da90cc0b917d9485e64083c318013e867d0831ca42b02e4909c4591f49484620b9188a3ff47fc61b520f8622483c7a850f982d20c4487c920f030e064c837520f8dc2176c322818502a543e60b490cf1ea2193c32385d91e3a06340a9436b86d60d1a25ac21d21f112ce11c90ee8963482c258831f0d161a1c32286e30966055a258c4b50962055c906d2070a15482e18886dd0dc23ea437186450a1612f40ab5209a2621b82903c6e30c813ece18f8fb30d16059c322901d1555468e14591a2a40b175c78b520382b24362637cc6f094631a2900c5570a752fbe1e18beea3ff0f0c5f851fd834e31a28fdc38723ea3ea28fccbf9078631b28fbc417231947d625584a518f147ce23b846ea3e31294619460b8786088418886dd0dc23ea43058645070e47ae0658f89024206840365049829241228c0c4a1230142ae25390aa8b970c442e547318b821cc233bc1490ced3e0e0a48f82a09f010c8275109894244227b5c42d1ed518860a486208e5f1714397471d886a1c728dbc149236d46a61d091a8a25f0a74897507b808241ea362c2d10d893ece1888fb28dfb052437e51d989de47aa8dfc1df23b144c618980028b3b098489842ad855a1672891c46b2245440e0069102a0b311b482c50138626404a8dec471237d45c623891bc9fdb10bc8b8418189fa3fb20bfc181061a05fa779c0b91de5429e0d490a6a23f12b488f467f85c619fa8e9c2e123a5469e15f91a6836f11cc0db51ef85da16ea8f6c2ed028544e605f9138a2ab0b848aa507789fa41da834c4fd20d1438e2d680bf062241a4107828104621ccc871840d07aa0efa7efc38f1fbe043c1c151eb879e0eec002832ea3d30c1c1868248a3cf0f6419c51e583923cbc25084d323c7401c32551e189e214628efc4790a9d47760f681caa3b7077c26f51d98996137a8ebc1ef23ab0b8c0e551d38b0a16f28e8c2690a9d473e30d80fa8cef09a433b51cd8e0e1b3c2854eef89523bba8e5c6db1dee290a8e4c5792059471e2d6852aa38b1af43115101a202028a50fc019143d470e21091c18ada10528dfc4690aa6124a8dec4690aa612528ddc6f7099d3e0e1348f829f9b3f342a8452d8a5a16fa8dcc6bb07b946de2e2826921a6153a2eec5e30bb946d61c7801121ba0e0c8d9cf73065946c6063831e851f02ec1478210a35f0c4458d501f834a054a539c3111cf1290e021901e936b051c0a5814512d600c44da4a3d94e6290c0b48a3c94e7059c0b78a72a35b071c25484d0a35714042a651a988721132835c0af20d602c28d3c065026146960fb80b2a347069c78f4f359e6a0672259c4b30a1546861fe8403076d467e15c8226a09f413c0cf519d801e0caa8cdc35502de3e7c24091998daa18f28cbc365068d46560d9884e9f1f00147c75193895211428c8c0bd201a10648c7c461077d4636256906ca3170d84197518989f2415c8c3c3f70779461625087069f530c447d4518388e240b28c0c6db22ff401c2a14f9181763e428bec1cd011d45ee0d681529dfb0d4477e5179873602428bbc595078608842854f1f9e3e082a8bac5530a2d45ce22082d9027145c6157859aa2df04ac880809ea2db13c4107516b85920c028b4c5d70419459e58d8b33069e2c920dbc36b0689) (ReplayFast.packedGroup 6 0x40f418990670786087c25880b52146355402185d70969431e18980430bb1428e6bc80431e06069c7065067993a08740218f03034e339281ec3131b7233a410d80431e06069c761500982ce3c8e79190f68903135c0b690c709013bf6199801f09120e1c8a28ae897f712842ed4685863e45141e18abe80470f0c11084b0804302ec05e84690042366c6d98db51b6e135c199831317f6007c1c390a2804302f480480211c6a39ec51a8e7d09ae33440d383330d1a2fec31f801f0dbe40f2010c02300420e1c83386850dbe3bf434586450d120c4c8c98ec10d1a339a77ece511c9e12a48fd402386663bf401150f78436055280ec26b044d40262348313017a3ae46718e4d1d6e086c5a6409782c2025c01c4fb38086069c7814efd8626115489d8e869db7010c2ed4e8d870e44647c94e87869e1a5c3458c8f9f26446c8334c6f872a4022604c5f701092fee189839522761c048d64bef894a48c254cc16902a928d625284a91d191b9e02192468dab086c8d1468d84364072307c1690c1d1a0e05280348cbb0294033460f8472057206cc0f101b1182e05a8c8e8bd312a42558eda89670d3c57543b5816a343a00fc60f08aa0e041c9801f08d211b40108a3517f602f458d8e791cfa2a6473d402188d200845fd80bd08aa0e041c98005076a0d447c9868d1df617a478e860b02de12ca305c3131d72197475b43b5966a2cdc59986e702d22be2010c46908aa0e041c9831317de008488f8c811dfa0ed2237cd8d02da35ca1dac31321862baa010cdb715d236cc6da84d7226a05b46bc401f8c1e11541c0839307060c4c05d80050912182c36a846f1812008434180b9076a31bc04b801f06960d4c1958e868d073aec764816f06a63e4c8a38ec2804311541c08393017a3eca00fcf930d1a17a478e8021003e1a0c0b78cb301e6347a7d9c3131f66087490d8eb9169a3ada7d9ce511c9e2a647264c0988d6302405e8e7e981302f42358e351cfa39ec10e8b4d894248c2237c60b08aa0e0c1c08b4d0726001463780891812447c1da831308de0cac1a58f931df63d3c640cc810942129c6e64c819b8e128c6e94c099b6e36cc7d98db4969b11ac51ac0bd1b351b568898455070630246408a3508aa0e041c98313000a11bc5a68f4f0e0e3bec78e90f7076a1b5287bcb33157e2be40b490cc946b11ac05e8b1a8c1711541c08393062628d430583511f263e8434685e91e3a1a0c87b845507020e4c1a88f930d1a17a434a8fa1062631bc04b801f23e232e470880f3017234928f8c3c308a2128465a50f79c4e0f0c65b460b990243dc5a6860b222702f459c460b800a444c3058abf01722aca5a6c4a1094e2cd488f8b4ca2270874002860b21de08e455b50f796262c3c25092451571320605e8b36946b11541c18a3518120d4422a838107263e4c3468f0b0bd23bec1898c6f012e007c64080f3249636e405c8d10990319746504c09817a2ba251acdb71b9e36446e3911f076a48b46518dd30b46087c1e18a3497f711545f7c0a518dd2a661a9816f228e3e4a36ad0f706551a0e0028167208a47e4010460f804602f462d44b3804247e47cf44afa46e130a011cbef08da11a405d84550966494c1c38c81095e30f46278bf51546313410d816f0172055460480230c7912be05d8bef08aa12cc9298387190211a4307925522260c4c1a790670d061a2c34486d50c8a11448f8821b17f62a640b784aea227319c554841706a2444c8a25255a4aa310a640c46d1902305a90dc16f06a6486a7dbc23d1f6d494e0028383021e08b2889c683070a3bec88944b3891211b425991f5817a3132259c48909660e1c18980bb08aa320430791f520ce1a2c344864508a249548f8821b24a62fe28f8c15502d247c292acc4124a7105c1c283932149183e1c3831323ea183c83351f588d2001422c8f8b18cd32061898469183e30741a78c8106353f7e252821b2461183e34491f508a112ce22a839d0701122605d800508aa02f405a8bef014a3f7c637838723d612240788373007205842598da519b23a7c3078e6a896712cc189925319d235647298ec31d92495470852538626495c6468cc319ca339c9298cb0a4af183c8668e351bde34ec3208f11096912ce1898d8b193a34246dc8db51af236dc10f84b2a4ab128490a5253843a12ce25084b2a4a3087c0644c6f800a0e0c087806897df02ec05e8c1b17e62fbc0028455249e0e3c1c1841d021e01b40d08c6f0c75493e5578c4c946b165451a524d86de4672244c0050911438e7cf90e30635492e1a8913ca493191486644af9f3e12bc240460f84420f0c064860f063d17ae5f68034804717ac01152478952176a873d0e70d094916002860aa487070c1a88f4aa4830f0c919c2212465478e26891e3219d48fe0b4816f15f148660f8830ea42712942ed520b89ae069c8cd50eba1d6130a8fdc4d7034e130a011c35302de008a8fcc1a1012e01aa8f5c38f08dd4736002822123d53ece25083131e9e460477d81b91f26023c1a980a515d11b9e26b834f08aa414c89a86e707261a247d98380a1c712ec2404fb3870e419a5fbc1ef03a12fbe1898c5a97db04142038038955f2fdc5f691f9155e0f04916845707c20eea557d1f9245a085418891cd24263ecc5f78387223e47d43838f1d02aa059c5558aaf21c62ac27d9cc370962))) (q (q (ReplayFast.packedGroup 6 0x49de05d8e50a4eb49146db8d790176362c11c90aca4e7164c93950b9869642e2939c2150a35499e11c8f06a4a702f46dd5247816a02f46a44dad843e36b2065d247019648b2923c0cb1d0e032c04b92470436032c1888b4d23f9493e1889192a48f032c92251fd816a02f46ab51f18b7a15128bfcf2f039212848bf864aa39b090c666516980ce0e4286bc0bd1b4940ae11c91689f4f02f405d8c40819702f406547138a9e3e9c1ae40cb8e26032c815804324d6306a815c3112056491c760502b894a44327d9c4a10a851c4e00f80cb1b491b3e0d3819a8c13129493340cb8176032a18cc4a124a908de72781a72089032e11b8319017a494c065801f0d9e12d2065c3c304420c442ec85c91e063cec3218609070e032c8e68053235912d605e8e40846f0c647d990d709fe0c541888237096a19ac2ec8043017a47c211bc0bd06323ecc86b82370d9f010c27f831523e108de18c821d062217642e48f030c8619ac389860902aa082c104902b2426078414f823707861b3c064850b0a12170c7c150d7817a007c74d4fb3817a0c647d990d7062a13fc8fe91f1a4d601048f851fd86323ecc86b821d062249ac8fe8f02a3f303cc06451f1a49e2d7a86bd0d7233308e47cdc1a71f35435e00f80bd1bf93ece10e83111f65397e8cc90528c1f05bc87b4319a4ea0c6405e8e5f19ca459c7274319817a007c18c860f1c8249ac620460f863202f493a801f24ee49cc10d927504720c547c38209035a199c773860f23e249ac927846918cd0c6605e9275062247e418c816921ae39428fcc0bd047247e410d82090cce3b9c797860f1d7211a476451f9817a43e48fc52779d3e336423491671d3149d605e8311003e37f49358c2f1c1a383c0218bfaa4e702f49358bf8a4e30c1c0d8526f883a0e0a0eac4a703a949b620e8590a1cf439c18f526b88a64532934c3112275499e0d39040a4cb47b408d526387ce49861b48346a29b0e6c8a64f2f84723cba92fc1c10b9d1aae3558396a4bb070c2e7525b847a471a92cc3e7068d495e05e8e4ca0df05a4837522d817a48b292ac4d723c5494e05e8488863302f418c5245817a02d46845237817a36ca918c0bd016a34ea90dcc3708da30aa909c0bd196147ee2d485888d6b1a7c35a51eb817a338a8d8c0bd016a354a8a3d1d11f7a03ea72fc0bd1cbd428e05e8ce4812f02f404b503d817a36d27cac5e123a13a1e05e921a9cbf47ec75b4e5786263e525f7c26f020901260d4819c803f02f4024801f17de01045cb4bef80920c4c9098db497bf36e42368d9a8d0b0f0c36743199ca611a47264097816a3552024c01f06260c6404b8049235a010464790a30bb20884321901f02d21a1405f8caa8d0b01043424049812e0c6400f8313235a01040d28049191e02fc11091b1198d025e05e83130632025c00f8bdf214601042ec8643203e05a481e846d1c212f7e8a380bf17bd025e18c831308aa025c05f8bef00820694647800323623a1c72b84691cbd46c618985d10bde176432180030d1647ac1c491b0812f0c4c22a8bef0082069464780030bb2190c04b83130ba217bc001868b08d23b0c1c48ce9236346c402b4bef8632007c8d6431986260c6410e8c8f017a087400f831317de2f6a647c041034a3c0a18cc0bd003e0c4c18c8bdf0082176422884a516eb39ec2368ec286330c4c22a8b750082176400186430632025e7438096863311a418c4b75803e47c4647864317b61a345ba522d816a02ec697521b816a3232851c0bd243611ac851521b817a40f283cc39320f1459e30781690c8e3c7487b514597b211ac5e24bdf97be11b45e245cb8b9639fc2358eba8b9711a42368e78812f0c4c2e48f0b0ba217bc18a8333000a3adc1c481ad0b96451402a81530696025c8b351fb88d23b0a8fccce908d2338a8f8cbdf08d22f628f5c3130b923c2c2e885ef000a0e240d685cb228a01540a9834b012e2ae2024c3130092190c8f540498c1a1a242ec8489044201228f5c0bb19863c9472740498786032c024831ea35b02f405d8bbaa28f2edc2368bc0a23305a480f51159f1a32fa875c1ad21d5444e1108e5e9f1b06947c44f25835a3e2278bc04121c1199630486648e7b07ec05746a18d421cf277ec1f909d12dee10d8b7a803f02f400f4021896a3c94307401f804211b4235801f06263e3402185d90c863c5c77e4f8d88aa00841c7838308da11ac00f8043062617643358643000a0c6420e810f0d0a01b410f81a104163c0c1458dbc863336e47c68ec2804302f40108319207b02ec71a4021817a0c640108e7f1cf60c4c252845108ae11546688f150bb20a0414581891d0610742c783830b26445200fc33323d6007a258c66b04150c6605e8318891302ec6614319a07a12c40108333091202ec00f8e531b16330c585838704420f0c1a883191c9d428e05d8e4ca07b00842588efd0626010c2ec86431e2f02ec6c58cc31f12069c7274efd8176394a647c34f08aa1a543448c8e8d0b0c4c9098ce4896302f401083330962007c1c38489062640f43428db5094a1a0477e4685843a0c4c342868b0c8a19b40ab8f1720cf0624001503d9b722ce476191450d1619147c6c68d19d112c605e84b0946707047c645d7894a0672258c06f0406008418983d3045640f483383c3043e073c51984b11af2070c6db44b18042) (ReplayFast.packedGroup 6 0x292417c86a1056a0aec4d189a10306267c224810f1f46047c05d867e8d4300ac0a28149051e42844ce82f90f160434015814502920a3c850899d1492052c4b189a30306267c126826b04da2684224cfa113350be60a281490296258c013899b000a449415a82bb023e26840a7841914d90a3e0a58145029200ac4b1830b03ee07c44ce899f0306268c8928145029200ac3c5810c849b0b8c90c402b8806112417c802b006200bc0128979028a09348ce904d065e469c0988457139e27744ed828f0812299423f89e4849b0ff4137814502620c0c15f87f1021e09341c8814513ba277c54489e0889325e47fa42f992f23fd40158031005e25e41fe81450d420ad422489f113ea27bc0c189e722ae27cc1a182f88d4325e40984449856a29240a284491f42274a224ca4903063e840a289d513a227648ab834313ae0be619a8a4b034a29aa015c9790296051409882bf056a0b0c15d897712fa100c0a2814b12f6261c3ad844905f2260c283802b021e26142b6897f0d42166a087c10f001500ae0a2814b12f600ac5248fa112e925fe2248445238125e6137897f130200340a5814513d21d6c4fe8fa3021a02ec5f6897d0cfe060c4bc49e984de25fc4c0812f014a00c4055805f1ef60c3c171814513d227ac0068a59080627ea982c1830fe529660a283c1062e0cac52c93050fe63e2c53c5305838e29f24c0c00d029605144bb87f10062017c7c589dd13be100c4f0832b151125fe006814b028a019402e89810eb6101c201897f06563e2c544898293fb052c0a2875b001527e6400800a93d327e40c189e893f727f40c189ec93d727ac0c189fa9493069c0d48a488ff71fec005424da2720ee41db84f5049944d60f881d0a25301747f94a778292051453b8183133d29de0a581450292258c0f891d494df00d413684dc94cb29bc532821b14ed3e860a78a7095130c5c53c4a6194f229841e18a888d4f0aec11344dd857e0c3c0fa81f700690ea60a48147029605144cb802512d50e362a483552251012e0b4834f214a44d49828f931f421a5c2128f4502b60cdc02583a9071a1a9c38581c309b94c1685284bb2269173602085cc9ef309ac7bc46fb9ff616b437d421189e2084279dc3891e754c0e8af839c817f13f405f83bf07ee4c0627e80bf07794bfe12385448df715dc39a86faa5fb37bc65883c31c214bee1fa92f987f20d1297bc0bb022e0b9410947098a061c22979c29d25e5487627e921ca5eb13dc10952f384be19ca978c1ff015d4bbe27783bca5db0b8c0f9830ea5d713bc1e783baa5d311748cac3bd07ee0efa486c3f9065d2426486919509722422973c49925cb124c971c1fd02f54b862af840901da03ac96fc2e50495407628b85410576407296ec29905be046296dc2b1044d4b661158898a5af09b40bd52d588b2117c139827709314b4e44e88a3066a229a968c14d04554b3e15e8228a59b0fdc1974fb19f620c6a965c38f06594b260e081c71c1d2246444883d09722242963c1a721914b160e18c46a5870e6c88e52c180c604c295acfeb02714ace18881918472064495992b48e6310ec39852bf8626176219bc313066d19a62558668a52b11cc94a517588d245d291dc469247517a625285e8a4c711d493151bf874646fa8ecc46d23b13f260078fc8a0b313bc82c522188e648821b5c47306d5406e006901a9e4f070c2548f2683a70ba40e952bd85024aee099811ea08312a482041918bb640ac0c89266a57340448a652a787360d128bac4eb22e9426695390989d1b08ec81a46918d2a3a322a1c5430d223e4a95bc4a9034a18ea84ccefb1dce3e4c84c815a8b07160c233526f895a49ba88ec4ad22394ad611c8f4f0bb63c4c773818f02bd3d8e2388f628ca30d3c0b48650a54702d4683529987ee150293ac49924e707f4273523b89d6154c28a44a3894648ea2bacf110e6a082c9398574a42b12ac88650a3a546485494c90a3062249d410d8f87041219ac33685d9031a1b8293ac3111b6e12a493a52b3832a064c2e7509982c24262958c4891b694abe0e08c6aa55b09b412552ab85da16fa93fc4a924fd4aa601d803703f605f236cc4a70db14a3e253928ea54f13542684d0d816a343279dc0411e754a860208b66a42b00240658475242a4a149525215a542428c24483111b6a485470652a5895612a476650a38912428a0cfc1c7033d497611c828b24b94a8e2448096a0cf1914336815720ce082a950c0b525413bc62558ef0a54312246aa4ef185163bc294fc66d253b0a2c105529b83ee0ae2257c4af02a549e67c0854ca1f3071c61d4489817a122491692790622129493b929b08ea11cc90990f924fe3af294dc48924f2069c25283112426472c8a68fa6a53308e411e8e12a42702ec6ef4fdf82ce2cda607cc0f21ed1226244927906223f7a39dc6450d19122605e848924f20c4425281a725321cec9095299817a339a94bc39b06914a561b3855d0925468e10e91a28e77070c36d8f4f0e0e3bdc7738f1d03321cec0af52938a2a0af411344c18dd61302948c61301b94a3e36e871f238d4a361458af0a517071c8275289816a3452941c4eb25054a1e2da813b0e97179c3a55285895a3d8a941c5530a314a062a9853aa4eb192493a527f9e9e090c77390aca4fb0e6c0db527b85c216fa93cc4a506221b847a280bd24e9)) (q (ReplayFast.packedGroup 6 0x282c50b84310802171c22686c9143218b47cb85e10d3a09a423c812b23be01144c680fb07b20d7217ec2fd002a1c9c51789910b8e02c405980450da210f421c89e3011228a2393c015029210c44c98727089a011431680b31dca287c4c5499394c602f408e42fd8292264c2188995089a0bf47e249958c5a3e5c77280fd04c228224c9ca1504c23f124c7c1eb014126360a480150166263c4c68991084610c44c985c50cf63d6c09480c1141600644c44993944e00644ca4991944600644c8498d932628941d8898c932700641d68992931f288400c898e935b04f407549a3834a055a4d0c119056a0a624cfc15f1e9a03724cec4d723763d3a103c23b040d266e4cc8ae315de087c55a499993322c4c1108ab89333087410d8ac4932f2d0c575821d1619261e27783cf130126160e0904e85f30be414786d311cd0be64c182f903061b4c43149838f2a1b4c4464981921a0eea0adc15b12ff3d0419d497d87ee0d0a123c24725e925ee03091a492f311d429d433f88a60cfc19649758ad21c3a4b9c377065925c62568417070925be27c83b68caf001432b496d83823c345214253834a094c80f496b8502085410849699fd604d24b2c4f30a81150e250854292c3087463147c59e3a43323a0c16702a91c360af8f4106711c1618987039dfe056a371c5bf23191a96255920889c313847a4468b834a3c3a343c21b181d195e19383bc8cab020c7ae815a8ca711ec3694607895a3df22fcc1a5043621022b5c56b146e03444fb456b81a6033c4ff41d5838e075229bca4309c33ba481a44df8952410a225c1c121911126102815e888b07040ad43a9894a066a1afc68b0d0e1a2433686e308a2082c2b5850a85ff13dc10742fb88d6126217ac3fb02eb10041dd417387fa100c1dd410f83f602ca072c2e305ba0c14181822f044e13c410940df857a169206dc57f23dd01fe21d85690b621d042cd402d803611fc30380a080570394137807f05ca03844b1824901761a9401580e504de01fc17280e112c6092405d80db04a2051c0a5896d01be003c01683fd081225bc2018973227225c423f8a61150e11a4238849881bf01fc17280e504de03844b1824901762fb406dc025001501fe03f802b028e052c0a2896b0152037c06d40e3866a0d7206fc2e30399036e0a3802b028a03940a5896b005e26b403f80a9014a26d41d480151362036c4df810f01c614743e1826f0016037c128830305b63fbc4d98183135d038e0a2814700560054072807f136a052c4b580a508960bec20189bb01c60d7c18a8317072226da071c6710e56038a087c47709d1038e2a784091381036e0a3814513621f0c22582ff05f60bd4222847d01b605cc0e184df0e061c2c3828f670ce217841ae800b03861f1413780df01c6270c2d985b509561474128920905b6063c4d940e385ce094428e852f23be270206dc47d0f86195432986710e0a0d7450184c91386002c17385bd003e16fc29b928480ff0394015844b05fe051c0a58145002a01fc4b0896b136a00bc97889ad137e11f406d89b9015e455c0fb89b1135e038c3298705140613840e381a91489038e17f82fb02e605d40e081a51489036e23e814b028a051c4b5844b01b6270c17380e3237e44d44d840e385ce09bc385867106ba0cd44de80e30a72094206dc47d028a051c3e2844b05fe0bec0a48231098e035c26f84ab0e161c34338865706ba05cc19a86dd0dc226f43098f4501c6036c81a8a5281af112c17f82f5088a131c26f90a90b6501fe072844901ca00ac0a3814b028a25ac4da802f015626b403f847708fa13a44df407f828e00ac0a280e5029625ac01780ab136a01fc00a80d723aa26c40e081c314b9035e0a38145135a112c17f82fb02e61954338835d06660e7203fc07f028e051401580e508920ff44de407f87aa043c072802b028e05144b089b513720cd452d814b005605140a3896500861f0c118807f0bf2184c7af8149028a035c5334965838e2a124b0c0e508930b940708142821f0394137802b06860d241a58475136a0b94070825081cb00ac0a48147028a265c172810f028600ac0a38149028a265c224878901ca002a224c147029200340d989751331043e0a381490056052c4b0810f133202944ba410f828e0524015814b12c202940d9402b8056041c4bc802b05ca0524087826b05760c3c084896503ee25fc224810e92cb11244bc802b057605240a5810905ca09ac187897d09ba2592224c2bb2249043e01582e512d2043c084813d0891043e4bd8979021e05240a5898106160ad48ea80af12c92606015896912f625e4172814902120c3c892897f851e0be40f8897d83de00d24b4c10f061204c24b3c28f05f30be4005496592ce25940c1896892f7043c0d94979821e00ac172826f01c2041c0848ff5089125de32b872c92eb292453881a514a111261248f6f04a1043e01582e5021e09bc070844912c7053412444498056041c7d2410f801a00ac0a4814b021e02943aa81070015043e01582e5021e02ac22486a1825e0c3a224c02b021e042402e800d0292041c147800b1eee0be63c881830f290a3e3d0800a821f003401582e50292052c537803512ca475c4b38183021225a2015c149005605140a58963021e01744ce80a5001a1e2c0868a771345043e0a2814900561e2c14790a1133a) (ReplayFast.packedGroup 6 0x10a41fb8a1086bb0af4160832114260b0c4e2829b02520d741fe89a686bb0af4160832107ee284a190c2c1056e0af450482cb058627142e2814705360c2c1ae86311f76179c7ad86cb025646a433c804514160e941d1839f1312285c50680b306424132365c30b057a0b0416189c5056e2824165835d0c661aec18184290846284450a840307fe269450580d1066a0f7c28e851f143a15f42dd435d8b8a051c09c813700de01cc0688989134a02c4017801500622804505847f07420cd41ae869f0d9610a42018a10a12b147c2d8506389ce285a826c4e9207e0e424d3c9a7134a030c50849a7818e03044d35043819e096c07d4f8f85be050a179cf8f1f450bc617982f122dd407e29285b0931f0ec44c74fc79f8e36a40d48b949f8f069c0d28bd293af09844eb4fb7818a3dca7ccc0d101f53dce1d7826121b5167e210859e9ee34b246174eff87ee3cda72fc16f1cbe3f1a631cf73070529ae97483ef0736158698183b88abf3edc844455b98c63bfc3aa427d847a3dc213dcf4d150909c6535800904e209f42af85611f3209ec542855b07f63d340768f4684f7001c13d827d203d3e6613e800704f63e6480fc40500753fbe18684e89f3309c413b88990abe3e627f6c99b1131294e0a68a5320c62b727e7c1e903c2217a7d0c87d122a132448f49678012001c4b34f0d88c60e12529c14d1e9a090c58a49f394a61e722afcfa1002a29ac2af84650012001c22c827b04e209f42ad83fb080a10042b080ed065e0eec786801d13e53c360a6846f0f3a1ea478692fc9f4329ac13b827d0f320074202889c9f2f1e9c00e88f09c3338640b78d7e94d729ac13b827b103a157c003827104fa0fec202803b1f2d3e662af814d13353e5e3c78009029a03b45348ac9159a087456d4f7d847634ba535c01504f609f43c78009000e116422f827107f61014200856101da29a44118347065e29ac7bdc35106a634f27b7cd371a2608746b64f5d8032208a7a6c23d04722c0a7a3cf4715a93d067a0898d1e8f2b240b48aca9e8305342378f0d1a023c3e0b78d1e9e1b059c0b6823b1b8511be237816702de378277fc01b0f453b9664a816d193d2a160a68a849cb72c1c1a78b08931b05344c64e4382d22bd41a78af69a9705a455b44b395ce12cc5724a85950a2b8a663c82910460cd44164c63802e00743b84a87829a2a1c5598a84824b0a9c0924c0f85162c12542c14d15092ace7218a8986a60d547194a87829a2b8c6c483531b192a165798169161929de0a6928d15c529c611c823b192529be40f801d116d29b64f9889c94d705345328a69003a2bdc5848abd15ce459c5934a69903e034c41649f3916e208c47a88f301a634740628a6313e515ae1fa8a6714ca15aa533ca67117e033c4014a6781a2034c3fc4a659a72352c1aa8ad08ad70fd42b588231a3a341c0b38ad094c7059c5594a5b818a03043ee4a59860a0732529c78f02b21e52525c83d00ba1f32143c2870882292a528c14d2559292e145874b826e1d2c2d84a498b8e07a43394a45887a110449f4a438a0a098c2a64a3b829a089a51bc2db21292686004814d05ba26822dac74b0b6928962328009144928be22f921e81cb265400480e5039928a61fb909a944f22fc19a88b6944b0ffc1fc83ba944700240a680eb212e03ba382c1670e0928860d28f46943f005400c8017113a2074248817e93ff123c0bf431d82ae3e6418e49fd818e03143c449fb92ae24a428288ae93ef119422c814d045609d494949f582fe116422f840704f24b924f9cc9519322ad464f835502da208a1bac37513de27cc5728ae7069e27c24f9c9ef02da35d41aa89f191f611ec47b49ef905e20cc23c882293d707d40bd491992320cd447d49e9856e0a624f3cd8f1b92087c65049e5994206a45b549e39b3636e41e18c9c93c308845b749df83ea3da2034c279000e01b403481f513bb00bc0bd49d993b2086c1108e5a93b333c410e8cc493af031407e49d58582274e0fc81b093a3274410d911293a3331c10e8cf6939f00240a692dc938707b40e649c1834a2eba4dfc46508b2146c65c49bd8606089a4ddcfcf1fd926e6004814d05624b724dbc1ff09cd1a9e0a686a691d30c04315812891ab23a425e88d4936b23a4473850111b526ce231838293630134027884e835f07e40d749af800e01a494d806c932b0534185830d044d26460a68c91197208e4665497988ca001c22c814d08be457c42b897907f60fe41fe83e907ce218c4258791049e264c422899122ca00dc0fd817d060a09cc0a188410a321fc428280c5019e32424bcc459000e117c8af918b08ca002442c8347080a0da4203886302fe1e4440a89af12f2449c2a08845132a148c069847b1a8a2b748cd8d1292f3117c1a384070f221014431826906d20d248af8857001205341358979019a03ac172824b0a3a26c43b0801701f6187c39591ab22c2219c27f92ce9363053404480b10616089a4bcc465029a093c12482e712f126be0bf88150f22218c42b846508b2053442085190a0a03144cd8ca502de33c24cac4070f221014431885908ca002422f91270a82211429180d31ac1264e22f914c932305340bf881508fe00744c6cafb168a08ec586402b88ee00ac51e8a6902da28ea4c5c26708f6153a393c1df22d50bf60a483d505fa03040618a151422)))) (q (q (q (ReplayFast.packedGroup 6 0x240c479889d116e1e8c47a80c501a614946494d9d95ca12cc1aa83511b4d2b965728d9d02da35d285fc313062236627d6cfad23cd352e5608d4b156942a65458a9302d22a32096c3a7084a04b260bcc1702ce2a8a70ccb4f1c322bfa5a7c16702d22d02561cb1f15860f0c5a750a193c627640b492fca12f3274674821d19852dee5cf8b7b178142562e082cd220e4bca287c2770a1e08a283cc2d90b6126ee15d92c0888726ec221507587f20cb27f4c2211fd205a49248714a0c70d3c89e504d87a23cda824c34f104540de2a9845508b646f49718498a06307248c0501f879e4bba80bc31308a1404e10a921ca00314f47f2c2e10b7915e60f185789fc30d8423a92589fb30f2c84d4fc188aa118428c4fb988a6117428c4fb1a0620d1a32bc46d079e13bc1948657065d3de61ea91909ecb3cdc1c784550701281e1798a07200131d622c801f001525de10a916c813711fc04d89771fc128767fc90792005285e77f8348942b11d41f691f68cdf086c729428d853a0814897866f0519284e97e816713c518960f082a5060116761588f78854f0304153859d0c4a04a224ac47309ce1252507c36b07ee40fa506c4012531282e23892808ccb082433291f8833f010c0cf4a09823e0464503c2b502610c8e20c92e90d260c8c0058465077e0d849664323864648ba502c00b08be11648af832e9403022c63a49db838642fa4e2c26b04960c0c11449a786a6405c7cf49a5821e023a4c4c1ad24711c9e08c8f8f02391c8e1e0909a8da30c2c18682288d970d440b38fb08d930fa4930431b8d2a1a247c9911b06351b0e6d2821d1d3d1aa61c9911c8d27115c20c8693077d142686885088d27115c20c91868c5b105c1de462ba0260f64349871f24b518a621d90948c4710ec80f46038c2e3eec09b45e783fa09b418745799fca0134880454b829210a40618602891f141404d4487811247b2242c44100fa1334943444d84f205ea1ccc3a3099646fc3548398888f10d416985210b6240dc2a74443885e0abc09541d186060c2c0e843c99fa60d9483a427d94e209f4643435d85d616ea190c32b0652001422b83bc85fb0ebc00c826101823f020efc1fd091d04b618b83c8813b0db47b2409b84c61542018c2bd05820b0c4e2809b085228440188401143100c616082b7057a027450e82c3138a026c2148a1107ee111c221829b06160c0c01889db07fe100c4d290631416284c28f8a09059a11e47c181eb03be2624502808703a1027616082bd0586271404d8423142a0c0c190409b85820af41ae8a1d0136282c0968a17075a0b0c4e282b705360c2c181809d07f6102450989a505fa15f42dd85550b45027616082bd06ba287404d8a0b025a285c1d6809d058627140a38303089a19e435e85bd05820af42b2857d08262852226c2c1057a026c505812d142e286423c844d06ba287424288410586271415b83030b7a16fc2bc857d0af628542188a1307fa14d41f389a708ce336c00f811c889b0b0415e835d143a0c0c190848686bb0b0415e812d142e026c505835d0802286423c85e686bb0b0415e809b141604b450b83ad013a0b0c4e2829b089a286423c835c889b051c1fd84090899121616082bd0136282c0968a17075a027416189c5028e0a6c2428a190a9628741fd84090802113650989a70876113431681288a970c0c2ab85be890b11dc16082bd0136282c0968a17075a027416189c5028e210414d830306ba287424285bd0b7e28542bc857b0a3a11c4816854b0722011409586271eb6178433d91d1086226941fe8a128a970c0c89985bc86bb0b0415e85e714220adc50482cd0136282c0968a17075a027416189c5028e0a6c185854b14260ff44d289a70c4610fc2208a0f13b60d74503852123a21c8c7ad81288c4709a40a386c920921b4430d81eb008a03f44c480150165152e21d851f0bca1d2439585b10a96159427f85a28bcf0b0415e809b141604b450b83ad07ee284c201843b0a3e46dc4d2448785820af404d8a0b025a285c1d682c3138a0adc14d830b07ee284c20182fd134912162be85bb237a168a1aed1410112262400c86ec825b0c2c273409d857a0b04420830b0606171c2e085c5142e287450c809d025a12142ab85bb0af215ec233412d861613a204ec48709d1026e15e82c10bce262416189c505360c2c181840507f2101c1ae8a1914262694134809d00de026c7dc80fd008a013c30e8a0d0bc6263c50b84e906da0e4204ec1290c4e186c07c86c3019a050c4ed409b857a0b0420389a5080a286413485c507f2284c16189c506ba051c15b8a0905360c2c037812d0136027409486270c563d6c30d83010cf61b0c164843913b628140468a0e825b101c4d2801714020d7409686290bc63f642478a168bcf0b0c16082bd138a051c15b8a0905360c2c20389a5080a0fe41ae8a191426171413485e7002a02cc0588045025a189c315861b0d86276c0438a0505921c9c1808a1703b62804247c48f09d1179e1348fc4874b0b2c09c439f87360dfa1aec3ff080e269a018c2c1057a00c450782c3138a10b42118a0d06ee2852190c57d0b7900c616082b7057a282416582c3138a17140a3829b06160c84509839f06ba188c7ad8fbb027201bc0398989016200541fb8a110dda19ec4d283a10062282a1cfc2bd05820c8450982c3138a) (ReplayFast.packedGroup 6 0x200c004814d01de1fe42928e55074b384c11c8d5a85972044401802b08ca00242318589101e0b2c138844101de1fe429283a509fe141c8dd87f6874b0f042328459029a0e9496d851a8883053477242cb901e0f044018465001211640a68515101a140428f82cb074a28dc07743a5829a3994716824f1ada08e43fc42cb80120534075878b049e299c6b642c5801211941e083bb100620440158007029a15942c087fb059a0b14406851f0c521d142f08a430fee0b2c075878b049e299c6ad42cb878227da162c8110012001c2c087fb100600ac0a682710596149416287f88597053428787f70012001c2c087fb08ca0f041dd802b05961fe41028e548597002400385810ff60534138802b058b093c1258a2306060c1c3f981b103061fc2015c4650012001c22c814d08be159428e85451eda09c4858850f0056200c40887f708760b141dd8801059616043fd8405059a0cbc2d887450c3610242ab855501d61e2c4f192fd23d2275c0b3817d0fdd0b2e408843b08ca118c2b28591100e0b6c20f8963082603348dc86c0858b117c2008f6c8057117c7b6827108ca1514004802b05c6279a015c45f1eda09c42328545001200ac18189e680572914858845f1eda09c423285450a3a00242b2802b04be160416d8963061e046406681d70e96225441c82d50bce07ec09b89530f0a18d403883b10bc6027c0228fd084bf1194231926c842f10a421287d68057117c7b6802b0aae138a015c45f00563db4232854504e2053410b80cd04920b6c20282c502c242c422c849708be3db423184650b2210141a38161148a05140a6850f0a3a002400384590aca450c1bb840908021554196803b0596170483c8f670882076c12f8a1325fa070c561425f91b64bcc452421788be3db4858821704be49ba165c00708b20cb4488890312560c5c8d4425f948a0514015814d08be3db4858850f0a3a00242b2837702321d2c459889512a6097c16a85c7026e18dc31291a710d5085e27185530b5100ae231802b0709035e0b38c348057117c0a68f6d2162143c23285450a3a002400385650b0200ac162830705c6025406b87fb100620443ff87f70fe610ec2d884cd0e8e127410b87ef03b6425452e81c114e9085e138817d08ee12348df880881af09c452280d702f605f400a8477092212347d0821720f21d143a387490d3a127431b82cb10fa23c448a83ad23b50b2e165888110ee0e8407142cb859646fc4714217948a24fc48f88951206254c03e913481af29140a2814d0a1e035c3a988ed123e22cc41c889503b601f410b92f31f760e9210bca5514ae297c0a7818f1ddd035e0a2814d0b8241e43a48f670c6e035c220807d099a0b2c6108c35188e226c410821902c6085c339444190de206452481e903c222244ea883c859701f41d240d791ae228c414887d03b64bca015d0b10b02053422f8f6d0a1e09c423285450a3a15944b180cd237a00ac0a28a4501ae0b2c2e082d920f21d247b38637027601bc0e7844121420b0c18781d71492121446b92f31051292643a92f310310b2e47688b30fd620e4165829d0586097c52489d525da4702524c91f028a254c5248fbb027601bc03e81cf1129035e01590b108be3db4138856501ae23b43f582c3061e07d40f791c190d61f0e0c1889481af117c232854504e2258c066851d0e9500ae0a6845f1eda42c4287827108ca151428e8009000e15943fd880310221f0c3ff87f7059a10ec16185b1061e3d9c01587ef03ea07bc98287f08057075c2e082cd25e6052c01580d70eb607fc40451bda16216040048121022d42c622f8f6d04e211942a2800908c6162416d89e792c61024075474b948a0b643a5494f897612f44a749d1829a27444f34a6d905e23dc42f8a6d11513e867d090b1099a132c4a951bb829a48f28dbc5c70b8a252a8d5c9f70a3146a66ce91a902de059c6f851a9963a467672184b294c7321c5318c84a26b0cd41cc4ee585b6092a6a5c55b1e8d1f6e6a591351dc91f3609983d514ce03543ce44418fd61f3424287da825b110409646cb9a9234ec3658ad2a33739046d28e9919b2459c6fe518795ca2c740b48af4a29347447decfbd01f10756189839503a9307e25091488df72d540d48c1e894f129c37d516f84062dec10f821d16d515ee2bd91c8a2d70fb423a907b880a0d1a72bc4f5077d1a46188834f1cae1a4422845ed8bda41ea4bbc23112ed259613c81048a7f0fcc23a89650b7a14fa8abc41921be44f623091949dd342bc77489da8d9f010c3674fb186c63ec24c3c46d130d41ce0e384df20e63eca89ac16702de32ca7bfcdb9043e362a51ccd59191a0f0c69d49cd82de27624e5cd111a06087c64249c98112050a217c43b1efd10ae215842f084e10a44e5442f885627242178a3888571094215842d139944ce1488588a25f086c1108d34a237284c4cd4f7f8b823dfa287c2bd0a1d428645988a30fee21bc242c2d5090929b60a78d9c81e303c4003840500761164200832f07f6002423283bb04e20534850856325c2093c88d801d14d9446e0a6824f1a962a147a380c51e9a2262850c0f1000e101401d845908020cbc004846507f60eec0a6852f0aaa03b4850911b25fa3d1c44c82391509446e0038459065e007450988f2a227030406188a4a20f07f40be510194e23222868c14d049e)) (q (ReplayFast.packedGroup 6 0xac004800708b2053422f82e7074a0c3412a827104da09ac13780eb049e14740e6852f144a00ec24c84e9038a1212297c46508b2053422f852f224612641ff83730a32166c51c88a51056272c8978a628b37166c2f389e325fa070c56181670fde03443c7452f88ca001c22c84e9090a071401d836f07fe1464297859b0bce4bf40e18eb902d2278a2f3c80101a21ea2297c45908ca14640a68a39114a249c49289cb08f627620e2c52f1c3207147a385b382ce3c3a0e2ca3d236e05342cd81db038607142d980d1101a1fdc404847b1bc208647c145b3a36e05343cc87b90f6a11ec4c58de10e5a086480c459b8fe603443ca452f8a22166c068880d0fe614bc404459b8f721ed43ca852f88f636fc0e18d7a8a233d1c680816d1a1512163f7878f103203442428d0f03863402242c78f103a20cc2328459029a12144f783ff0a3220ac897850519211216698821b22910e9601582e708ca00240038459029a117c124824b01d614bc2038173080603fc1a389f7065e27d428c8499058a20cc40e882b1046266c4f1850513b219bc1aa8cd4858b11642328519000e0cbc16289e31b3a23ca162c7db08b2119428c8007065e0534162889d05b327344cd42c588b2119428c8a872352086c45288ad078611fc75d413988ca002409c80eb02e60e92154c2a9029a4b1461442a9829a07040e38de483c3073c4404139827210740f0425f8afa047a0f0c009023d04e6015857f12760b1409c848514ce1eb40f0827104ea0b620f0c2c5005615fc49d8139090a299c3d684ff2376229c28381bd8806248a09cc80300560b842c2892f086e15fc49d84210aca06f449b827112c622fc16881e1114e0aa412b813883c30ac451d41bd858a200c01582e10b0a24bc21b857f127610842b28511117e299c168825d0f5a078409c829b055228ec45341398b8605142cd87370e7e3eec80c813903ae01bc0de825e83c3170c0a2827504f2229c41682a90b361cdc39f8fbb203204e40ed81e100de22048ee88588a2315fc49d85c305c205140a6824f23d20924136851d0b3a073412a826f105a229c44087ad05520b540ed8f8122c112160a6824f23d214bc2ce82d9926e140c45342c5900600ac2c2892f0afe24ec16c88bf05a210dc210856505890f1e8978c8885b31614497857f12761084170814508ca11640a68565049e47a4124852f0b3a073412a8937114e145c440850305520b5469285c30b36359c39f81c3203222040eb81cc858b18e409b425f861e0744440402b88ca0024231814d0056097c24283c7127e0b1412788bf047608f4290893704e20b64453850f0a22162216cc14d049e22fc11e823b0bcd0b1616283c7127e0b64522802b08ca00242318565019a288c07780eb110209bc220858911ba060c09b88590c6e27543a48933099216ca339c8950a3e22322c0c8ed0a3e239a1e3c48504be0b14522802b029a19cc12787470e8a1fc4403852511121d4c27f88e30b02143446088bd083e254c35783c7018a10243ce49538aca1af420748e3829a093c3a38745100e149444482150ea6119422c84010a35222629287470e8a09c40a692db1131201e0a6824f0e8e1d1413884650012233c11d823d0bce22cc288d1bb0a220eec68e45e78bce34023f8c25f00560534339824f0e8e1d14242846508c6162428787f1119e23b410288b28fe3097c015814d0ce6093c3a3874508c611942c4850f058a002429287530a1a0eec20487c3829a093c45e88990f9a1e740628c8c8ea7053412784650012001c22c8409080a1f34200832f077628e445e467384be00ac004814d144603bc075826f0882092c18183070362102433987530a3e1f0c476475391ce060c446474b8e96086c10e8cde8e9736b464d4629829a425c7bf814d0436425a2f0c8b30a3e22b2242c02b04be17842428629001203ac077826f029a092c1818307081206c4339814d0e96422c727474b829a069c8458d8a8ce721ac28f88628c530f643144625829a1892242c5e104be0b14015814d08be12141278673068e1d1c20287448e8f147c29188ce8e8b256c29288c68ce705341278d2d0ce61f34467851f0812231a242c02b0012053451180ef01d609bc1258303060e12146c487451c8a06c40d3883c8e8b05346ee81c31c8d19ce0a68d2d048637722f0c2c5127e097c015800922861782314c14d001218968a18d2e8bc305341d2824f117e148449b84090f5a033c69743a588ca00240038459029a03ac201840701fe10244fb8923065e27d44538519223620b2165c14d180e30a212fc14d04be00ac8458e5484bf0b1401580090596097c1d285e10502002423283bb148a05342b2824f119e41e43a486370c4a45ca242c45f0909189692f8e12874b00ac1658009046203bc004846507760e92242c407068d0b2e16284850c4a0b2c46788bf116a18a41434635843a1532165c02b00120534165824e8c4b00ac00486250bc317840774625890a0b14015814d0aca093c45f86250c53100c3e64625829a093c3a588ce890b0b140158009046203bc242893f01aa422c6ad44858aca1d2c06780d508061eb2162c02b10220b1424245e7843609f2242c14d049e00248a18484858b0b1440080090597100c07542c5902200ac232800908c605341e083bb05960b142c88485049e17868138440890b) (ReplayFast.packedGroup 6 0x3b415689c9223918a60a686291b1529260a688a7113228f6288852e946f069c25742ad800e0024139826d01da117c23282710a820584184830d036200ac0a68067223a28dc3a982ad0e8a2f0c5d08bb3171e2df411c8686946f09c4182846508b20ddc1c885bf231a0f4428c42ad88ca11640a6856501b60ab428b89e1a2de2dec4f08b92909f38644448d7f02da36fa3b0c30324e11d4e3b08753109d288e2328463021604242c849e79b9638945f4816913b9279670e8dc3168a2f9c0b389dd834a3ba24ebc08d039d26c648188f7099221da3a3c86b10be132441e47458e8e1d1449b498b84364b4a4adce1912b5258600480ed08b2117c24984650a7620cc3c789ef0e8e29a46b0495b86ea36fa3a3c747127e148445f495385ca29422d9c2e90b65252e4a9894b08fa23ea4a9c47b08fe23da4a7d12108be119429d883910661d74416878f13de208c28f80191689238e134914891132bb45a78afe85f3002400382f8901300242be857f0239201e3e4884101821e423a9c7610ea61f223ebc1a7172d1d863eb804d0ec11f5e3ab80510fad1fc64f281a5034e2de23e6c76d040a1dba3e1c35102ce37fa365c46508c6042c36547739d4a0d4459f47618ea61dca31cc94f0c711d6e5d78b9b02ce2a523a9c9b100a61d823a8c1830e7f1d8400c87908e6f07ec4ee4721834e2cfa0f9c1f303991abe00386ae8d9704242c746af84f200dc0bf463990be12dc4334637a1fa1542163c00901da1df43b6875d0eaa034c24240db8012036c2be811c855b22bc44f8841055a1f42146c2c70519189623f8e1c8bbb08d42ee4617829a08e46ca81691cb9180e43880d50fe516ce0f781cc80eb16cc3f980750eb516ce03e80730ec91236138848d220d071663881c110e104e66c1816f1c3900ce0d98844805704e42328009029a117c0e280ef005600cc1a3840902e6150429785850a221d442d983d9032239022d9c14d08ca00240b9852f0a2222dc003845908060cbc204845f1a5e34246a48d3b069e354c24c8c8d02c23c8a2c2c45f08ca10242a0800902e60d1c29785851ab5166e1a888228b0b001c22c8403065e05342c28e752566392a2c2c465001205cc0a6831303223952297cd1d1c260f646fe45118476090c6974033880e00ae22f8033005604ee1b383468057144401581c500660bd423b8139074a0024077845908be161424c849303fa180c09d86030a2200cc01581c505ea04e41d2800901de16cc2cd852e8b67071409c83a5001203bc312459b8476454c446825d838635a209dc161029a148c12e8d371a4e344c6a7854f046a1c847dd859b0f161e8c21e8335027616cc02181c10ca9166e2a7872b0c3e1c848a480fb043600542cd817b04e61fda301c1c50f3a1444463826902721fe421e8585116e00cc22c845f0932124c0fe816100560bd423b83a5001203bc30188bb22a621c42df839d05aa0c14037817b027600548e786328c07053419a8d2d1a0e258434386d28b0b144401581c500660bd423b8139074a00240778565144a180c2be858507fe185c3ce88c7117a232c45a82690546109c31ac5011f99185e68e814d0bcd180e09c81c5074a00cc17a800901de289468e800708c605341c183ff013a0dcc1c385e71a3a1fe43e182150d9634222f3cf7d1ab514460e2803302720e9400480ef0a2115ae0e681cf03e20242288c4650012001c0a68401013a15741dd8c8d045628e4452912f13950bd6232845f0aae1502019c139038a0e9400480ef08ca001c22c845f006609c417a8555141a10141dd832f0a9a28e40bf848510550bd613883a5001203bc232800708b2053422f840505ea0d1c2008d1d065e15340bf84850a22208c5598acc8a9b001c954451182fe121440f878f1046294c11d856b06a23512019c139038a0e9400480ef08ca053422f85410a2200cc0bf881f0fde20cc3c782d10a46097456e8d371a4e344c2cd86170e4203e42a6821b09fe08ac40e459b887a3eec35b813b07be010c0e087048067071409c83a5001203bc019852fa2863472019c0150a22117c23281c50a8204e41d2800901de001c0a6859b006634dc2f3803b006e07ec0be825504e6180c07d861f0e5618dc29788c70c6a226231bc80d0c6a1fda301c14d1a6e1e6410d8c928a5f10f429745e788be11940e28541001203bc09c83a5006628946ad452f8a5e3e622d9d16322a61e52297c2350c0500ce00a851108be11940e2854102720e9400480ef005605342d98a251a5e08ec3fc879d118e207c21e82691f3200cc7f5852e8b670714288859b02720e9400480ef005611940038459029a00ec01b81fb02fa09cc2d98d311a5e415c1dd857d0782145c69a8fe9191116ce11d879d118e22dc44c821b043a1b4c23c84e91185166e00a845f08ca150409c83a5001203bc0158459029a344c6818d0b04761fe43ce88c7103e10f41348f990a92185c6888fbb0a5e07ec0be82730a2e34242be90568a5f1fe43b6916322a621c2288c45f08ca07142a08139074a00240778007029a05842428035007614442978d131a06342c11d88c708f6230c0ff84e88a5f002407783a5090a005422f84650a8205340b481651ac234c411d87f90f3a231c7cc861f0e56154427f821d25b1144600481c501de289468e44859e8e16cc28843a58f9a299c3c541c58272))) (q (q (ReplayFast.packedGroup 6 0x1ca4376488588ca11640a688848af3080404d846508b205342bc8407080a0ffc33788858456089c2d085148cdf16dc0a6809b00561ae40a0824908ca116428c81e50b7e1d122bcc14d013600ac10086b902820924003911d0112019c232845908be15e4506832f0bf30e4493745798cde001c100911d00561ae404480672116026c0048459029a214c2fc8401065e107408e8291044e15e41c887528af3001c01b8067029a279446f85791492272413e8b6e8af31f4c42288b7117a1db41d780c3085200642bc46b98012107439345f980561ae404d88530e8a19bc2058201223a422c003814d00ce00dc442822711be262c4b98d131a6e17e4649497392e62cea4c5c7890f2201343aa497381e633aa46fc9e5171e2a5c0798b7c910b002400384590522262c08e897307a51ae6955802a8cdf08048458409082b10542dbc09b08ca053422f8f6d0b6e09242a0441588061164232840913ee146404d802b10a619bc20a85848cdf11642328519126e22fc3ef8923114e031c28289908403026c015846508b21b2c4cb82010812100c51d86298a3216a220ac14d149218a484b83df844219ba100c02b14460bb404d810902164474004814d0aca08041ff89e723da0e7406680ed066648844bc824b0a3a275c20a818311ba236c1ef88de882b2204442887f07bf10c420f83df082a1afc35c49e7840210140158a2305da026c232814d08be04f412485410b7d27960a687ad0f3a24ce499852e939b052c4e642018056288c176809b132e1b2c88e814d08be0d1c1ce813d04920804176846508be28342df420180560bb40a6809b0492102c09891030402138c17a85be840300ac176809b061e08040bf855d0b5127360a48754840302240468200932f0b0c365498b88ca118c2d09132929f119423189d503f20a542c449338a2224965c782391785246611c8e548ca72654274463587fe073c31a8652922b207488589d091e327248898798915314640f2482988be0d24232800908b2053407691270812100c07f89f513ee126428c82c5105a207441188290f8e20ac19a80c70e96330a429c14d25bd026e04d84072116026c429810304e2116413c845f09320d1c13a84030589214e04d8279105a09bc40f82711066148c0808584906f156c3ae8f5d0f1d1fa60a6801d1b3a27343cc47e3829a2acc23788228f6b226c420818310dd1de697e88db10ae060c43f40178f5220ac00b87788eb7053484583ff0e53272484b46ed915a1e6440e8841114a1f4450982ab0dd91a7e10d8dce8ca70ffc40e886f114a284c4f192fd02d2070c75c8373158518d6890814d093a20ac493887f124a11ec4ec8d7b0382307224ec14d13c64bf44ec8bf302d20dd60e08818854f1e3c40e82a70f8d0ab622c845f0932001c01d814d0f1e207441189ef0eba00644cb41e5801203b422f84650a82079415687b90f321ea43ce850513922642156c2ad118e226445e8505018a33f2156c14d01a6349c8808f6f22261f420f2c00901da24dc45f8923114e14144fe899081c7353c7b792d281b7117c1a4852f029a14440698d4f1a2634dc4c5910081370c3427380db061200ac04d85a90d95026e06d802b0136288c22c846504e209cc28c800904da03b4184802b08be47b41ff81310926440c0bf409b81b609c4182802b08ca117c04d826b0a8216fc511409b84e2448427f8309061a06c4232800708b2146415683ff007607944a58fcf04e209541ba809b0aa224cc47b89150f6a1ca400e83a10d3e038a1bac45f069224dc47d87b912320074593409b86ea23c445188531f2e053c04d437584aa1544394849d0d3e0c3418283a3237e073443b88810f2a007407141e584e209544148815106620bc4f783a303ca18dc18683050996073440c42ad88b2119413885190782448406d8309061a06c40158007029a117c1e8915f07fe04c401d8837008a01ac536838701ee1e3c40a881d13de208c3ae81e500323dcc259821b161903de003803b2242156c07b8b1d167e12947d440f7a2420dd472189f081b70c2418681b104e200ac232800708b2117c15680db04d6447407b91050b5214641e883ff0076126441b84e900ce253c2ad83910ea642a207bd11d01b609ac156830d005615944f284e70eb60ffc18485a9061a06c4138825501ee210445687d1103a22bc45288a9055611ec31a40f784e2448418485a9061a06c412a800713a2442c4e487db002a00d40448487015e033402289e701ee18647ad81250fca1f8c3f485030ca5279e3da879109721ef23adc3090b52001c18681b104e211640a6845f007612642748709106e1d6c2ad899a906f0224835470984e20954419881d0f8e20dc4f7910b0e11279606d826b04e2119422c88090a2d15f62be83848c6b10a431a49c993fa296c3d4475b800e019c42087d1103a22a44578769009a12e43ad4543829a266c07987da81b74474182802b04e2117c232854101b616fc88240db829a0ab4138827f0456001c00480ed060a00ac0a18089006a0c2418681b100ce02341c9845f08ca150406d85130e8a102c1a5854307221d4c5d98b8f16fa2a5c07989f28a870c2418681b104e2001c22c845f2246462c27489c913ca360c6d78dd11b96070c2a149e593ca1d1c0d389e693cb2fac7588041066d27264f28ed6855b0c14015800904da) (ReplayFast.packedGroup 6 0xbd213fc01707f211641fd845f07fa0a34881814d07ee119428a822b093a09fc0bf84930066029c273428d8366005c1fb846507f61164160851514520fe400392cd07fa12742b286cb055a0a341558791108a219c42b88630f92210412d850325fa08ec38742ab802e0fdc1fd82c107fa1b2c15682aa851b0ab414642c1815200cc04484630af90a362db82c0815300cc044845f002e0fe41a2800708b24b341fe83fb07ee021c24e83d508ca053429e828d22ca029405484931f4215341848273026216dc6778cfb199232dc6518cdd19a6110e11d8650815300cc14680a909cd0b060a68cc2851b00cc0448087002e0fe40038459259a0fec24e89b708ca117c29e834508b2124c7d0817f12b6207c41989ef1072148476b41b588b2117c249894b0ee646a2019c03301830ff400b4033806606d416080c105190b060a6822b0a261b2a146d09b000e11642bc832f006e06d417e817f106e0854232814d051a14542c982c1161e2c1c5428ae3034e208c41584a5062e48e217ec45908be4b5497342c1806606d415d8579093a05341138007006e05fc186825509d20b043c7881f106627bc35c8afa8583252c599428da5a206d6019801708ca116414682c31446110c0da8628851b1b2c019c579000e00dc24e801708ca116422f803300ce0bf416084430a360a340fc81b109d20c241fd89eb09310a362db828c88870fdc00b42c185fa001c0198067008a15e424e801713aa0b040d881d703ea0fdc22f8459092e001c01b85b70fb61e3c40f882f10461d7412d83ad21b50bf6003803300ce265415c42ad88ca11640a6851504550a36003803708b2117c1fd8493051a05fc13f42ab8b6e1fc2146c007006e116422f80f709321f6c156403380660fec00b41b585da14b2060c01704e205342878227220a0c0c29640338af2001c01b849d0bfe00cc2ee80f702fe07f4184827308ee06d4337828d11f61e8c45b87d50ee2227402680c10e521c445b6428d893a15e42ff80330bba001c01b80f704e605fc23b81fd061206d4337828d0f721e043f28635115a078c17e428d893a15e400380370aca17fc01985dd01ee0954139817f08ee07f418481b50cde1b4c4e685c505561cfc3aa898b0f32078c14687a1022a1ec422387bf1012110c28187bc8e7f00643ab876901821ca43888b6d034a3252394c14d16de069464b4711847208ec47146d38f3a1db43e9889901821c42155c7290da617144e686b90eaa1e241d782aa8e532b840d28a8c8da7053457181a5151d1ae611c823b228d19be0038037029a2114431884b100e21043c8873f156a2adc55c821d04721b4a2eec007006e2734419881f10461e3c3ae87c70b8a09a400c83af055606cc40a42ab829a0aac0f1804d01462a342ee8a8e806715e4003803708b2117c0b0855b093242a4019863508fe1f543b8804d0366212a31ac7810fca01340d988628a7f231c23f88b6806715e4003803708b2117c0b084990ab642a42ff84d5093a2bac0d280330af2001c01b845908be058424c855b15f62a1424e801707aa11944c6823902b214f46a582ed111214fc09e84a9164e31bc55445ff8af21274003803708b2117c249817f036617fc411878f102a1d744f787c70032013454945ff8366116422f8493000e00dc2ad8fcf150a42a44c5894b15f62cfc0d488630e9a212c42f8845075a08ec87f81a900823bba2dbc9c911e21f422bcc3f9002d110e3de84430f11158e17481cc893b005c1fc801701ce053412782e5049209bc003826b04da4594298842988b2117c24c846507ee0f9c1f184158a320bd6162802b10390a9e3a58e4919823622100c14d04561eb43dc87990f461ef43d38503066a1d2c724412584d23ef48b040f788b2117c0bd817f03fa124a078c015003a006440e876903f605ea04dc4e7092500ae0bf814d0456001c22c832f13361f8c3a5802b11e61fa4415402b829a278c50989d906a6208a00bc201002e469c93740178056005c1ff845908ca10140a6809b0402467c28c911d21160e741b3836106d205fc84186348057005c1ff8405029a026c10082a7233e00ac09e866e802f0a9c100911d013600ac003845f068e005c1e0840101e216dc35c88530282022401b89eb0b7e44144a7926f12c20e1c7ce83d101ed03c688e809f0055005e22f8347223a00ac00b809f827a0e7200bc14d0136080400382a7233e102c22f911d0056119435c81410112092401b89eb013e151417a8555002e1e6445280f11039005e4e480170fb629a43c7409f8402026c1538007223a00ac22f86b9011200dc4f581410816116404f8563092e16fc4a7409f8402026c1538007223a00ac35c8089006e27ac0a68141049201bc8cf840b08ca11642ae851b058e06cc40482c1008a434418783af03ae027c2ff86011eb6186c20a89c90fb604943e344158f3222943e8881d143e3f72153c201013605348cf845f080e0d1c2048201211600ac20a840308b211942048519000e101c197845f027e04f407f91dd13ea1264162882b093a2072100c02b0af204f488e82010739005e0a689c913361f6c00b87c708520a9a100c5790402422c04d846508b2117c1a3915f24420d841b48407080a05fc44285190eb61bb22bcc2012116026c2328459029a117c2bc834722be0d9c1b08369080e10140bf88850a32)) (q (ReplayFast.packedGroup 6 0x15f6395857d18551cae0e081c71be91ca62a992270c6d1c862de84f30b7d1c4605a92648e1f2d7c0d28c1a8e1307bc0bd46fb82de0552376c04114410a8e05c8a6a80ff0a8c03f46e38086410230bc2430c2d1b4e05e91568da3010c83946cf86c22812365ca891cb51ae61cd897c805b0ebc016422d878208b234fc4a50d9d1a4e27b92fe864702f4191466f862631ea329c29325ed18de2758a0a833f12a40cf462d89f218b226fc04309bd188e05a89ac8b430b4c311458780224b2a17bc4692529091e05e8692816f02dc12342f185e20bda2bfc55309d611a428a82bd250503ae05a80ea8aa306cc0fa906485ab0c4479d425b800a11cc7d84067835a4112019c2e905c603a200bc45908ca005c03383f707f614640728032828b001c060c587006d00ce0338465002e0fec22c83f70a2a168428c80c107f20ff40a68033107a089c43b8795000e09cc96a91651032111c00e86368067019c232801707f611641fb85150b4214640a6803304e6089a096c1450f161e8c3d489ab0f7e04b43d241b580be0e42055c25b04d2231a019c033002e0ff40a283f907f6019c27f80c1000e11640a6845f0932459405583e707d225e412781d9036a46dc24e857f0fde20cc3c7881f05aa09a42a880cf0e5a342c0d190188aff18dc0ec801707f20ff41fd8033109e09ec00e857e8c6f1c84575427b829a093c3c5827b0f39162613d87fc836b005c1fd845907f2117c24c846500ce0fdc32985188157005c1fd845907f2117c24c803307fa0514033846507ee145406084ff09c646dc24e80ab0fde205441188330f1e20bc16a81d904d215441d6872d0c6e4064859829f0b1102ae00b83fb07f2116422f849900ce0304271800707fa459423283f70a2a4b344ad81b501561d1a0dac1db002e0fec1fc849d000e0ff48b2845908be1264966857f036a069c6ce457f802e0fec8db803307fa0514033846508b20fdc28a83f909fe1ff447b88fb0f460b5426482690aa2240c396857f20320a7c4694635a3521f0c6ce46299eee089a312c6fb034a069c5b1461f90821e440628856828b05140a4878a845b08b44fd85011159167616e8bf68b1315fc410427b829a121413d80cf08de1ee43d1823d04721892116c50713f5019e0608017000e116422f806707f616248ae859d061a09b4137861f045a45941fb83f90b6e12643ed84e90e11187e2ce83090b51167600b806722ba1194231859d061616a47d5459d8b3a118c2328067061e0b6c8fd4619843e1a7a2cec067002e0534181896307d6092a2c4c01708ca118c0a686d104d627142ce82290a720af42c442a590ae21fc40088bd0f52249c49582a503b20b4429085ff8b8a3e0a2eec00901d21fdc44c88a50f32033c51c45878116073a289c1ef14b205ea033c06724dd026e1fe916480cf4474019800900ce0ddc504406780ce00240198017223a0ff407483fb07ee0fe40038459029a117c02f80370136221407b8837093210a44cd87f7113220743cc80cf1e81026e0198305061a45f42ee4067802e44741fc800900660ff40748587000e11649668391002e0fec1fc80c1000e116422f806703f6026c18285dd014a144a2eec01708ca049c1bb86e2813707ec22c845f013605f22c3c3f707fa0534003822b0b6e0fec1ea845908be459424c84290fb6207c2c389908afb070c629448f87f60ff429e80e925f5030600b83f90181097e11d823d1a45030612f81f7091e15f406090250a99161e13e8ccd198a325c644900f195515f622c801708be15f41fd84928afb097c0fb84e6891f14b40d9825f00ba018400b845908be0fdc1fd83fd091e0bd424c857d0fb626bc2db457d800e116419687c710561e3c411882701860c5c65681c319a5123e003806108b20cb40d0814d149621ec43b887f111a1e5418b80c3193232b455d8cbf003a206486489eb0e2209b4438425f8066097c0dc808f002e0fe400383fd006e11641fd845f05ea126441b848f0af23bf424e457983822aa2247c01707fa0fe4003803705ea20dc22c83fb08be126457d849d002e0fe422c83fb08be001c1fe803705ea126477e425f802e0fe400383fd006e116496683fb07ee06cc022803308be097c2474513813605fa247c007006e068422c845f093220dc2898b1d0622123c296c7611385144e22c845f0932111c0f684e9093b252c4f7448f88b2117c24c8837000e00dc575808f0eca21dc43f879510322aa40f380431f6e3c0a223c877111a11fc40c42f587f20fec22c845f04bf05fc4f584930612274a116c46508c6161c0888588824f0f9c1ce407580ea1ffc3bb807110f9035e06b8aac815700cc004857f04bd02a630c861f1eb61cac09387d10fca123c3ee4033883a02a4019801708ca0024003845908be0fe496683f707f60ff41de827f05ea1c9c05583e9016218bc116897b03f62654249851900561bb217ac007002e00cc054827f08c6017c1c140ab800e005c01980a904fe02ac17a83fd22ca0fec1fb84650012116408e82b7052a09cc31442f5802e00cc786910505da121c1f585be84ff0ff413f42c182f213a2155ccc3078638d213fc0af015a07ec8b240a98066118c04480a90afa09fa146c2391472229410288da84ff005c1fb846507f6116428a83fd07f20a348818a290066022422f8345029a08ac13f80f70932) (q (ReplayFast.packedGroup 6 0xfdc27983f90b520fd229ac17106220c4c22783d50b5614d434b8e9b1cd60fdc74f8ea107f20fd41fd8da50b5211ac74c8549218223f438d87170dbe3c74303832b070e0e3c8758bd08c0f0c441898e6b00222f447928cd88b530c4c1888e6b1b4a005c79b832f06522f440078387035a33645928f250c8617c47e58c5b083a281a29cc005003e0cba29ac4f30a7214d400b9285003e16a410a820f02e2091c18986c31c8116a629a8017250a14e40b883130b52091c6d245a9802e4a1400f84ad09e60c4418992111d3639ac74e81a70b9640b41408e990426135c11588ab1dfa210a018c0310b51172e000844f034e3cd2276c1c30f6105c627f8017062244741c983f7213613b41a08171229a181c5ba85cb17be31343b98e7c89db0fdc84d84ed002e0c441898e6b08da181c82687e282e305c482687d882e305c400b84ad09da119c29a8311062639ec735804f068239f42df92ab1cf20c1c17584d709ca02542be888a82e31a5c0b8479f81e61e7a32bc3f90cad05c6188831302e239ac236904d09da05c400b8313062239ac30387e397a2094618883131cd611b474d844f07f20fec1fb83290a2a3ee41c38593042a26246d2417187ce0fa41fd83f9062212b402784e30fb2427473d8e7d1d0239e426b895511f22534290847f118a20c41368171122e094426682e3111505c61368311095a013c73c8e7b09ae0e6c6268171038e222a3ecc017223a0d0430385f88f97135c3db404f802e11cc828404d8f96013402788508f971f6402887ca8fbb44b48f780e880533e8c7fc809103e200a23eacef307de11741a4466f8cde0e5485d413b88e604ea3e8c41925d1066e255819a8f23461c572879102de37c2299c533229d1f262558f50830b3d4438381851de91e961c487a48f8f084c158820e8f870a2c51947b184861ec481c47bd8486423c3d8d0810a551e9e1108f7e8f4b432c853479182ce2b9235fcaa103822bca033cea30d7e3afc3c88e83141e019a3c8c3111c2a06940208eef1d991afe70a81a50082446431f8ef71d9a4a947984067967a3b1c35f86591e3a019a35fc1a5094a01047668f311c29019e0338e148cf7086c647441383863bac4ed4147828e108c33d86bf086e104a313c26901f505c60f7817c825304a47e2862702e23e523c5c4a50ec3069c2e940cb8b5a032a373c3110dcd1d5e863901682ab43140aa467d8b5e19f22acc559045d012e02589a68e8f13d4394c4710e510a5e00282971eae49bc20e89bb02391c267a4902120691c0e05e90691fea0472368c3952016067a354c4ab04760a2c2704697817a4842326c31120cd19061188f3c805f20640054027804e00bc3cc800a8c2b01847f9461384da1c222bbc2150436088472091e11d3d03763208f1108e237f48428ea080fb010c0e0870280f712ac2bb40798082176a03bc31300ee267c06e86150c2601ec2ea4077862601dc34b833b00fa01e478340779e8a44c403b815e8c23115c22a906c8c172ba460d84d7172e02b404c877f17f50cfe00f8005071e3cdc305837f067e457a305c01f236a116c1be8a16896b161c1c78c6321b900860109245246e11c492980bd1b4a36dc6bc83d9048602ec6c5925d038636f43548f4286330f341f183b68043008405e92b11b35008612d9236803f007c0109244803f02ec00f8021017a362a04bc16d215d007e00f80970042435a04bc021012e02f46db4097812e00843ab846d08d649ac3a38319072612d4797823922fe193464f8dc11e223f9a25ac021017a35e218cc021017a306a04bd03d004302ec04b801f004212d204bc0bb0042025c05e8e4e82a30e3c195409780421d5c2359257034e0084935874707263e9c368809681b303640a88a2b0a0e28c20a8c5050a0628b206cca1b1432140450840cb8942267204bc0bd24ed008604b80d902a2032c010801f248d025e06c81510196025c3a383930c22008430581c3063118463ab846b09c603640a881690196008410e8097040611b487b822b1e3a47f426b88ab230903660a8875708d646c40659199012d032e101875708da11ac00f84530196386c75480b51abe33c44ec82390412199c343861102c2059c5a191970d8e0f5406c40cb82a21d5c23680cb22ce02f467440cb816a02f46ac40978eae11b423580cb02a2025c7698b75017233dc8b38d62812f1d8401080968ec31d5c23587608f130b0c2d447819156135c74c4777871e49ba3b0c0bd1d6d065600086e1032a063478f41518eae11b43b08cb9043a11ac6598cb5003e32bc101822b08a632dc3bb91851e3a1bec55b8365068a0e4c8c081c7256e05445f88b6d02c2406a3b0c757040611b41158761017a38323b0c75708d61d8405e8e0a8ec3086c3bb8b4d0ec11dde3ab846b09c622ac26b8761817a383a3abc0bd0ead1ade35b83da8eb705a43c847578eae032c73e47578ec21e043c5875b0f121ddc06592310f4e1e943ab47a7819602f45ba47a5a2fe02f46f7475b89fe032c05d92310eb647cc3ab47919e0a43da3c5c3930e8d1e2693587818196007c05e8e6a8eef032c8fa4773834e1b423b0c0bb0eb7032c05e8e348eaf02f43ab8239019637ba3abc75708d2032c3ad8e7b1f3639fa3adc0cb1b351d5e06580bd1cf11d1e229874706891d2e0218f388e8f114c8a5473f82da42da396d2750925) (ReplayFast.packedGroup 6 0xe8c23e83570d6a0f12039c1a110da019c41d80d907aa0c44095837707f22484482847d00e64534838847514e63a147448df107de132c3d88d3c80e711f41d18311062618543c3801b06b61a8c3388faf0e16263c50180730512204c0f681d2825704ac0a881a110da44ac4af80671076094406c83110626443c4a4861508421e1c1d88385067a24141fb801b08fa24b41ad869b0d620f142ca8b2307fa00f2095c31100ce20ec0f48151034221b4895895f0b86094406c831306f20dec490894908660e8c0958289112e37d474a8a7d072e1cac1cc81bf0b321ab40b5901882572524895895f1fc607b43f681b3008a04ac47782b3036104ae157842123864714095425181b20c4418982511cdd068618880d90682069c6cd83e103410d0618881a101b209461f08e7a8343036418883130e3639ba06cc3f907ee0362087c1b3102d036606c85c7071e03641c3806702a20c4c227810f08d6411c66c8ea31d3636945e881ad07f6448c2bb845d04a248e42ca8e9e821f0e3c1c3810e8337116c1a2410f80ce0c4c1fd810f1d3606846d2410f87fa0fec033815106810366033831301b20fec0878da50c0e138c0b88db2821f0fec08783fd071e0e1c0338151033606841a0c3e707d21b1c27185b902e23afc5998eb91d7a354c2d68ce301e61f020d0c313089e2f4474c81ad02e2135477e84af109a11fc432419b87f6019c0a883132246126c1a0847121063a8c5e88ea11d3a16e40d685ad10d9043e03383131d36181c27181711d6d03661f083fd07f614e41c3806702a20c4c1c783770cae02fc97483bd2246115c966800f045603647e38817109a1e4c421801d13350366189844f03423bf40b88eab1d4a336c7548da70b2a16a2033c1510336019c1f085d307ee184c1c7837707f2195c05f83fb07fa14e42d183bd08ae4b34007822b021e0c4c0d98fc701b221343b1879300322cb2309c3f707f2066c033832188320c822e9c06703360fe41fb85c7883214e41de846107090cfe19f8eb2898f159c2638912867f3ab42ca8eae8513131c3614253896e2182033c19b0c26019c07ac33f00221dcc005406782a20c4c07a8be300ce36f207ac1b306b2094c2e9816105160a1414480f50b8e46b477492128b8f1d3400544df83863dc21acc7bd03521f5a07ac4df03360ff43099273001e0c4418988610f26171c251814910aa0e6c19e873d109a1d8c1d7801903d62b4c1ac8abf01ea1a747e145d389be066c0a88ecd1aae3b045ee828b035249dc3a6800b001e0ff467387d9166d094e0b0815104a63b1c2e98dbc8947054426384cb10da300c41f425382c2000422782530ba61f440b085d30f0618f420683110002113c0ce865f0e6a128c5ef83f70c26137c0cd904b0366342457483fd193a1f6607987928f07184c0b08001089e0e6c0d982530ba636dc5cb8c1b0352071c424859d107d094e5ed82531b6918f61bf861302c205441c383e724e616e431e89df0f061ef42e987d183522e5a3decbdb034a36d23c1c001089e06747a9877f889e2184436885d10aa159c26384c51d8118f647088e511b223bc26385671d822f7447581a922562122309c3131d3605846d285d30626369426f83f51d360544751816105020c4c0d3828b02a6390431e84f701763b9c109823120f9137e0cd816102a20c4c26f83e91d463a6c6d28613029a390414585d28c270c4c0669247027a3ca479f89a503de184c22680e889bf0fa418984df1b491dee26b8e9c89bf0fa4189877b17a2316c74d816122f606b431f8ef70626137c74e477b83361dcc0088fa28ee7116477f42b9867e3ca20cdc19b05721dcc18883e91a751dce1f082b88ec3073c44b45d38002113c3b042b986260c446f68e6b033634e41f88e7502a239dc0b085b91ce216b40e1889703de0ae20cdc3110626174c0cd83e31cd51dae05e87d08e37069c6cc419b8ba60fb418881511d0639f473d8161000237bc857864b1dee070c0cd8717834e366a2e9c3110626174c73a83e11d01174e0a883110ba63a3c1888e95000205846fd908f0386192c77b83a9034e368a2e9c16106220f542e98e7d0b5a1ef46f746c38996225a2e9c3e10ba51aae4aa84cb1241174e0b0831106260f5473885ad0f7a37b215cd0bf06260c447378001089e069c2e9886d05020a2c15c90691c65184618986aa8b53088491c44f3834e25b223dc1c1258d05c60b8894d11fa11f441a417182e2209423c883082e311fc23d88f882a313cc0b884ad02a213e41f684170b1b463493d905e82a313cc2c692c30d860f9c0b883fb0c0e005c1fc83f707fa14e479f85a9002205422d4c4e3015a16a430888f90f6e1dfc00c8b3b0a922ce22d4cebb18ce2f6459980990b511846308871709ae152476147179d92152475c46c389e616341fd860709c6253400b83f907ee0ff41f485390f761b0c6ab800b19ce003c0798b368d871b0c6a9800b19c6003c0798b328d87135c6aa800b19ca003c0798b348c233b1476584d71d79181e239836308d61cb22c6d11d02e20c4473f84f31cfa39ec1c9834107360cf462683fb07d20f9c69d8e810b1a1cb46f7824323ca16ac20e86108b531dec28285010ed63fdc3c1458d862239f473d84e321e239e229ac2810b1913ce27984f90a6a05c48c6841709e710741898e9b02e23a7c29a918d0c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c28f88cd0a66257a040c07306ee008400d8311062639ac04080bd1faa0efa040c00d0721008600d837700e60e1c189838f010a3a6c5e880811d3200846d28105164a003c1b7810d01b203742018538821b006c1ce4021803601cc1bb838f010a0c4c0408e9917a23a6c1c38021164a3694082c313089e06b40b7877b095d008600d838f001e0dbc01080dd8626002c7e381b30e9900860398377010a0082040c07306ee006c042846b06da0204007903f0802100c1ce80d90e5a008480840d9811200da040c07306ee006c1c7808506260db466c80d917a23a6c1c98387164a0374099808118b6023409e8e9d1a9203cc082810d0812259424d410d8f6e1f042648796820b0c4c84184e7061a3f1c08287928103000404c80810bda17ca06ec36d00e60ddc1c780851412008629c83d1004103661c7837701b2282400d839d05da03640398377003602141bc8313027a4aac2de87211a92005c8c1800b052e466a06cc07306ee006c042831301b233641e88e9f00420bb405d8e41043e007c0048e9b06f2044c74e92ab0b7a1c847b1858f09c63fdc3c0402180360c4c74f8cd9080610041ff83c100e602ec9238e41043e00843d792510f1a183406a866b1fcd0086189801b248e007c0028e9b00e603cc592803b02c23a74939810d09ae3a6439680dd21ee008206cc01f000a0c4c042809d065e3a641b78405080e2c9406c8cd8821b24d4068880a81b30c44189924701e61ebc3d987ab0f7610c420f84110d821acc35d83c50a920f6a042c3cb01b1020e59780f319c1006e1bb80730036020c1b0808481070ddc00d82a300e6020c2b28311021a051c08d813b1a79051e23a84f522d648a208dc13b0aca16e40c083111d0a38dc74485ad047a093c468410d821a0ddc00d82a301060c441c980730236051c6a08acf1a32072439f864b200e3ecc69f414783020c440a38e39163e05441db845d09ea13bc66983471d26101474880f3080e15243dd415186220f041e68e9119a637d410f82390cc9051e0c0856501b21004201814708ea13d491441478aca0c442dc824f028e37e45908cd71c7a08e43cf41478b5a051c4a0852311a1046e1bb8083070e0c441cd8c5318a2046c0a8410d821a046e1cd83110af90436039801b06ee0a8c1cd84770302138c1b49263068e093c22e83b70802073c086401b81060e6c188837700e6046c73e8c4d1bde07241888e7d070e39ec0a88e7906d60d9c8d7816b24e6427c317876710f2006c40d416b862239e41b38e7b1cfa159418982f71cfe168c2ca8947112624f44808951180610c41d6895f06ae16b435b869882a315941c9844f08ee3ecc26b84e30dea250c44586eb180612fc2b3895482370e6c039838f06c240cc0a8816b0a72100c363873d1f91020e1cd837700e6020c1c78361010a046c0b5903302a30e4c00084e302a2319c5ec8eb91c162ccc6d981c90132059c32a415182fe02b40a8819e82d7003c3674151815a05fc0a88b3518d238340b58bda833f2cdc7078bdd18d605ae04c816d0ebd0546000860b09ae48fc418414792ba24e429288c8823701cc1bb808306c202141bc825b0a723f841a384e308020f4422e858d1d8e3b3475f8ed121e23b3a042c3cb0a720ee2041c39b06220ddc1c980730106060415180852116316471f8d471bf6000411c868f0b9e02f495e410d862221e4441888f10e6222c23c85231d1102161cd857c81070e6c1888e7d1d06313408d81c707260004188839b189a113c73e810d0b56134c37f85fb010a04cc3808f4506ee020c08f80bb246238d47978dee821b0c441cd8c4d1cfa0de41bb8393028e020e00b831100020a0414881c7033e196c2fa8083021a018c8928bc5013246ba0a3c58b0586454208dc11b00e60ddc1bc814706223a0c00b839b189a39f41c98151003e160c3884151889e047408c828102664a2a08dc07306ee0de40a3907b02a201cc1bb8379028e0c441cd8c4d1d0639f4000844f1eda3a0408d81191f220a049188e35038e3d820a8c07306ee0de40a383111d0604cc1a384051eda05ac74081510fc21fb428f87e682d725244988311128a3db428f8e8082a30c441cd8c4d1cfa0e4c6f78423062229ec53c8001089e072404285fb0dfe134c2688435081e1af433c84d91cf5051e188839b189a3a0c73e8393089e117423a84731bde3a0453981c902a21644140816b0342051c0998984828f0724000814710262014292868e83430c4473e8c4d1bde07240e787ce82d70c4473e8c4d1bde07240e78886828f0c4453d844f086e051c26d91e31b35054695585bf22a60b9c3fa88870f9e220c362887281b302f41dc4073862205ac06c807307c239f2039c31102d601cc06c815103423a0c2d683e71d0106861f0816b80e603640a88311062639dc7358e710b5a0f8c73a412b90c2128c42a407381b201cc0958311062639ac0a88e77225a39c42de85b905c20fc483b8d391c6649746f6412b82a20f9c2dc4073834221b4039908312a901ce0a880d906220c4c0398e77034221b4895895f025625242b682510b2a39cc26a80010bae196c38c816b1cda135c738416b81b20c441898e6b09de019c1ea917108d239d4293854707ee1452095c151034221b4895895f04a20364188831300e639dc2cb85951cd6019c41d837707f20ecc4908905125a) (ReplayFast.packedGroup 6 0x38d4042823109ee02ec1098f8f0fea033c1fe8796810b019c188844f0e2e14da010c3111d0639f401885b91d0216b43b0400180ce0c440398c4d1bde073c0108475000100861888e831cfa00c474085b9004100061a380311106019c18880850726000405b8d3b080e1e5c06880d30d1d02de1888e830062113c05a80b71c6a0a2c82786410b9d02de05b8fe50d25021600d834908b60e02039c01b24dd019e00d86d280c302f48c790de80af0e4c1bf4053803601cc02984b9097a242a029c01b121e12ec4a840318062014c02b831303863802018c08500c2006c06e833100a6019c1898105006203d4153410580c2021400d80dd066208ac07ac419048e41d40c040dd80a60214086806101ba168c0088067062606cc7e3807281bb0214030801b08da0f3c08d83288063006c45088ab096e12ec01888b0810b014c0824073803621a4129885080a7018403380570036021406e80f500e60e6c1e48053234a0d64095407380c2006c042807281bb006c03d807389be015a029c1b900ae024c26f404d809a1dd43ac80530ec5019e030801b01ba019c0908073206605fa090c01b00c203740ef810f03fa019c18984e508d63ed4194844d02f60f441e5826d04e63a7c5928da519b203b41108d4901e61e6a082c313020a37f206ec06101ba0db427140dd80ae006c06e81210736048c1a383e109bd048e23984e28243066c1c041058386015a06ec4e700c2006c271846b06520374007801103f20f2c08240dd80c2006c06e832d08d6138a06ec06101ba0d8c27140dd80c2006c271908309ce3ed47df80dd017a04161898dfd1d362f445928da5035a059c40b406180ae0c44189810500c206e400d83110afa456c1cd807b08b611541a2809300ce138c0ff848b0929018602b801b00c21324266891702420e6c369812280c30c44030857c8247015c18881c71899018600d831106260184091805706220c4c256810500ae0e6c2dc86aa8247015c00d8311024201ec1f681c31bdd048602b8311062604160e18dec80c3456c86f8e6a80af015c1888e7d08320c4402b83131ce2006c030839f18a5018602b83110e55015e082805706263a741e5806082270fe40c0406186262cac0308e9d0226046e00d83f920b1044e1898ead1d3a36ac0868eb31d5e044c8d18e4682270c4c0308e9d07f244e2030c3131d3a006c19083131b563a7408683c1079e3374089801117aa0c4c75782211d5a0cfc030411386263a741e78eaf003636ac66e822107820cb419f846b0a163a9c38a86450df5043e002801f0659043600d911e820b015c189801b1d3a0f2c9264061a41a3c9202bc10500ae006c03d806080e73f4c229919680af015c0828eb900e6019c08683650d8e10240b8410d820a019c02b8eb901ea3b047078b371b6e2f740d6816d021d041600d808587960d8429c91ff065101ee03d915a80e7015c2714061a59231aa02bc01b08d60d8c239915f0651015622e8fb900aa1452010c5ad112d006e00d8073232200840398311062639ac6f78e7d00ae0d2c73d80610372021494b847314e612041b48b1a810b073c030c0610622008400d8e7b00ae0c4c7358e7d1bde024c62681c906ce29cc27184d7111501861888021010a39ec73e8def00c2070c38b883e810b00841c84081836620fa02bc31100420c4c735801b00e60d0a010c021003601cc02b407b88b64a5a02bc36106850086039801b2322008202ac2bd0b4d00861c783131d362f440d4802106263a6c00d8387089e015c720807b0cb21bac2628055010901ee00083130bae0a2c20e8ea280ab0e3c1898bd100420f4423680571c8210345418a811d360e1c000844f083a3a8c2cb828b0cd216640ce86610cb2197c2f886eb1e221cd42ba80550986082c03d84eb076207ac12b82d30cfa3a8202bc3131d360e1c227810d08da015c2f785f10c7e1bc4262859307a213c4189851b042a055c6d2405786260e3c0868cd9070e006c74d808105022f44039800100ae048c05d8211042a0412086c021081a0e3c1898bd11d36006c1c3844f1d3e107475185a30b2a247426286f30dde177c39a90a70ae2133474e410586262f445418a811d3600042278da50366055c42a885b0c8618fc21c85f11dee1b7c02a90a709860ec4265861081030c4c000844f033a196437584c50b260204042ce9f0b2a44747514081862611b427883d10a3608542e58da480430e3c1898bd11d36006c1c38001089e06a4010911d070a3a8c74e84610102390405d8653023a0a040ce86590dd6131426184d5098e16f43bf89211eea0a22040c01b06260e1423084551d3a44747518e9b071e2f440d483870002113c145819d0cb2197c3758f11098a307c10585930b2a3a6410a8e9f22ea146c75083272112491c06e402186262f440d48001089e048402b85f10cc21bc42eb90a7098a130c189911d1d463a742b684cb1225006e18883130036008403983771cd60604719837901022c640428009003e02e46678d39021a39d4082823d12de0f04332821f079a39ca086c31306222c646678d3901e639bc73584f508ce46842388e711cda138c3e5410586220c4c73b8b19199e34e40798e75047a39c42dc85ad0f822fbc468408580360c4401083131cde39ac1bb80732286395c1df83b91cee39d42778e730b461654200893d12b2)) (q (ReplayFast.packedGroup 6 0x1ee43ce82530f420c1401781b9002e119422c814d0b761efc29083f70f52041413987990a3208142828e64820b116422f849913e61e3c09c8b028107094c138845908be041424c80b7010609660a687db1042207c12880c08107041405b83fd010502de138845f060a005c23285bd0a79020e000808304e2117c22c849904a60c1400b85bb016e095445a881f01820644242425594a63d3456540b784e2117c22c849904a620dc53780f3011212143f78821106620e42908286810709c422f845909320c14232814d0106095429e825908de29bc05b883284b3294c542881e84ab0c140adc0170b7902de0418017029a16ec529883901e602da082c3fd04a609c4182802f002e11940a6845f02fe09cc23b85bd0a7a0fdc082815b04a20bd4091425194e24734880415b8612005c22c827108ca14642d2825304aa231c45a8899119e22f4465829d0a0a15a42138fcc820b020c06088b51136236c062827c8183020c00b8c0f051634a40798cbc8107053468b8af301e632aa017c01708ca053422f80c110ee020c0ad83fd0f2a0944438802f04b20c14138827304a6223443788750b7a081444a853d020900be1fd802e84b3005c0a6817b060e0c2c0fd82990eca21d400c8c0f15e509460a6824f23d214c496b802f90ee0024003845908be00bc24c8447003a2bea0f3c25305b6258a0adc0c100de001c00a83fd01b21e543f980fb051e21c207dc2d1019e25a4821408381060f541c9800702b6058404d83d50726020c0ad81611e86030443b845908be0ff43ca80fb01121fcc1fd80cf0932121207dc01d029209640378017029a023c3b28141075e079c05086010c0a186c07d8239047e2c5c51f830105360a1414c88748183020c1ea8393002e1194003845f1806022c0608f4302b608c40b0803907fa156c52983fb0a79030610c808b04b60ff4042883708322be2042c17f03de0304138817a8107021412d8083010a001c00492b901160ff457b8513106d0866046800904a2047a042c083002e21dc10c808510e20ff43ca828907ce0fec2dc888d112a148465d8d2701e62c0a144cd1b15ee033c00c87f301121d9210cc3fd0106005c003814d01b2440c3ca87f31326377468d8e091aee2ea406781a50cd1020e00480072572020c10c800704b621d41fe803b006e440c0fd8f691f8e20f2129c017029a094a12dc00701160ff401b40838012001c95c808284a70c14184829884a3005c04689a081070fdc1fe83fb010a08640418875116a022c128408387ee096c1fe83fb08b2001c966808504a605fc041808b05ba0a22041c8770f2a21c453282430105094e2328459029a094a12dc3fb010a086400b846508be14f4601900110e9021600b814d049e0f9c04282db05320c244b142198502264c12d8085851e05348f4824f0a620ff400b912d07ee0214148821905c60304144c83703e60a22148c14d049e147443b888d0f2a023c3b2826902820ebc00c89630e2609b4223408580de00240458089016621dc44a87f310fe045c022805f22e621ec0428631074e10941c5428f829a47a4127853107fa147400b912d00de001c06c803b0cfe09b40be888d0f2a22543f9847704d245cc5fe854e84b70ff44c98257000e0fec1fb825b10e222dc3ce808b018200dc3b6913702fe0064144c49d164d096e128808b01121e5406787f284af005c0a68d2d05163542128c465000e11640a6803704a220dc0bf825385fa03044378519054d0946584823915a10866232814d08be14ec29e83eb0cfd08460d2841284170af415641f9880627da0f6c5c5043a086493c41eb80120534814824e81a3002400380d1051d07a61d6847921fd077e20085551472236a0e9c465000e11640a6845f141a150413884050aae1554197854d0456074601585dc8367299c1d287ac834325fc0ae40d191ba03443fd419f851e234c00c876e83370d1c1ce4171829a07443144151829a05420b5c017051635aa0a8d1e923a9051e3ed8ac1157a412455d412b944e22ea091c61f0372060c4b3812191b6031444d411b88b2117c2498007029a00dc0bf849d106e2c32086c1a7034a2ef2082c5211bd10306003845908be1264060851281bb116422f872c816f148469b408590f621fc18b88768103235c48f8569123501ee0038459121901ce153889a80cf001c22c84630969014e27a83bd07ee395a026c4892146393a018c4a9004300042ed401b85ba0732000c07300ce0004189802117a201ec00d8fd100ce000418980311d36427c029401b8036013203dc0670626000400d8031004207c45e883111cd63a6c74e81a900f63ed474c84e521c901ee0109093006101ce01081b28063019c00083131d36019c000831300422f440188da5035a0202010c06706220c4c0008e6b0022006c9378ea31d3601cc74f85a30042165403d83ff08020cb4480895908d63a6489b847912a101ee000806706260c447358e9b003649bc75180731d3e165401085a300220cac79b809d080a0fe4601845308ae3a644ac853b0a923a82039c46d20990086000806706263a6c75180311d3e168c2ca88928003006c000807b22b60e6c22d92f88003073c000806703660082000c031039e1d3c15c8000804300c41ac883e80030c440338073000200841f98def039e019c1888c4d1cf634ec0188e830f86) (ReplayFast.packedGroup 6 0x952016c02b004e09c41368017060a094c22f84650a8216ec3a28273061a05340548179016202240d98c931a6e35c4689821b005902a67f780a1804e09c4015845f068e1164249817f073a094c1848009000e02da04dc009004e1194802402b804e11940049005005500b6145889a8057026c0f3814d23d2093c01680070076117c01384650012116401580a1023e05041248271093214ec09a849d16650286013802d029a026c12791e903ce00ac003803b08be0d1c00b846508b20ddc19692290aae1554067822b133620748ce889c8057001c01d845f068e005c2328009029a20dc04480b3022e04bc91482710aae10042aa8227005622740788798813700b403780070076117c013834708ca026c04481b3014212143c7881f0fde03ec08285410152074a082c027105a208c22f8347029a04142918833015228f2082cd6106a6353a050c027005a026c04481b3011601bc003803b08be0d1c22c814d0932155c0508289015200742f3852e803b20b43d6801d11e902a6232800902e902860d98ad1159627cc565825515ba207c43888bf0ff20f5c13281bf256a3e6204dc02d000e00ec0138393002e119422c814d08be20dc05084990136023c0d981b9180608645668adf0a8a103456c828b094e2b7204dc01708ca053422f81410b7a026a050c837005a01bc003803b004e005c232845f058e02a4047814123e220dc4e680070076005c0a6825523de207c43888b7119e1e7454281db04ca0ebc2e082d701421814180829b05320a0c45a40a9805a001c01d8027002e119422f8c03011a44dc2a281b304aa051c56a409b8a8a157412a822b1fd9020e41b80070076352c5658375153500b622f819b004f005c232800708b2053422f802d004e0fec1fe83f7093200ec04d8a01016218bc183830b03ee47a44ca849d02860a644b385190106169414481051229026e0168027000e0ff401d845f08b20fec24c92cd106e026c89b8083088e005c0548a9f160a2bd407ec043242902a6000814d0d7e07040c88a9a8107005c0a68aa915f6020c586409b906e001c01d845f08b2126400b811b093a2aa457d8083968e1f0c56a402787fa009a036c6391211009e04183f707f6009c0168459000e4b34004814d08be026c07b80150a9a00dc0a28477092609fc0548f8f02860c0c11380fd0e4e0ddc4e9806c81fb116423285190012042c894805f077a0fd43bc833301fa0316091896710fe031443740fd829a09444b388b7117202ac1d386208153000400b808308b20fec04d80f70a9a16e4003802d006e09fc022817708ee051400a83f7004e4b342328009029a054414081bb0606089c28c85a50152044489483bd0bba0a9451c89e325fa0f7c5f980432056330a054c3f707f6002408c85b706ee10ac09680a9015603f20ddc009000e0c3c89f82b502320ddc03641518012045c17786a08137009c016800700120c14186830904a6050c08f81170262026c05882f506ee01aa093c8770f2a00643b2409b8612005c1fb845907f6119413985190b4a0024129811702623ddc1868007259a00dc0bc912900be13a41ce83e112f217744e888910c72235415482051171020e0168126804f05840168459000e4b341ea8393002e1194004814d046205448a0824f23d214c40f3826d023e045c28e817b02fa005423b83e707ee0ff41f18377006e44a42fe85150d4e1de40d082a7113a009c456889f074e09a4389402d8012001c0a6802d23d2079c1fe808304da05ec4b180d9220606ea041c14d005a093c29883fd005e09ac4de8962805f001c01d8428805b001c017809b005e00b400b84650012001c22f8083091a14f41fe85bd01b2440c80081bb86064352041c02f0106116422f83fb07fa124c2a6402f87f600ba0a3c8b7103e11f446140cf802e053457d8b0d168e2b5492e8b40805f0ff4016851d010600bc0dc801708ca11640a6845f0a7a03dc24c80cf026a127457d8b0d168e2b540dd89f30472497445b88c703d2230a09ac01709d20c1c2de40f980022a1400b8afb24062d1a067c45f08b2020c07b849907fa00b401781b9000e4b3441b828901120f9c07c810510461fbc0678f7b14c9041600e8485019e1ff207cc45f08b212643d187b913e61e3c23f8df106a237fa016c083005e01bc22c845f07f60ff41fb825b01ee12640168105028e0a2416780f904f61e3a07cc0f70512117c22c8499029a02ac147882b0fde033c09a86330c3603e406292db10390a3e00e8588851329bc3ce41478002117c22c8499002e095440f853f150a43645a3402d81060fec12d80f707fa00bc0378459000e4b340448837028e0ccc12a881f03b600b212ac14d14a60954579402d916e231c40f802d0ed9051e1fd845f08b203dc24c83f707fa1194004814d07ea0ef408581470b6e0a161058226820b0024082811e84b70ff400380d904b60c0c1fe9103001204c4142425b87fa001c01d80830a9a05dc06c8009061e096c15a82858232041620c8104825b1ea4116812c84b7020c1fe8007007615340bb830f08ee036400a83f707f600bc0dc806f0012045c26e82bb0586259c055828501f6231c44c88bd04b6232a142c009000e20343fb89f9101e096e06286e4820b002400392b907e9020e00480070612094c04183fd016f036488190d4810702dc13883fd0106))) (q (q (ReplayFast.packedGroup 6 0x9c00c83f9002e011c3ce814907fe289445e8051074a47bc4678071116a0b3404688c106ee042c10b87d301860a8409488e8811b15bc7684071802e119422c8115021226e445440519a4e344c0b38adc808f101c00c402b80320fe4023881f080a01443a28071119e009c463814d080e2894015879d074a0524055814300de0224046876d10e2077416b809b002a0dcc1b4852f1b7639540f68899041209cc33391071dce230c7968fda813707740bf89ff08ee230c26483b121fd014600b802b0b75011e013801907f2005c02891ef008e026c038c02d00e1026e512840701a61e3c034813b06d205fa034c14d123214ba028c02700320fe400b805100d2300c0238071080e06ca038c0171a4e35c4255806b80023d42034c001002e180c202888d0a46349c3e48d7080a3009c00c83f9002e101420383a5005a1d1429185bb005620ca016c25d1a4d00ae18283070059009e00c83f9002e119422f8027127e1014015402780320fe42d58027008f10143a2402780320fe4023882d004e119422f85ab0a8a01444978017001204744dc89cf114e0acc15b88591276053c2b38dd8808f009c00c83f90b56011c202874500a3101c497846508be16ac2a288bf002e053402888dd0ade39a471882391ae10146497843508ca117c2d58545117e0b4c00b8109036626844018d27026e22040e185b4808f005c004811d139e094c185802d82f60dcc0be402788ca00641fc845f0b56151445f814d080a1d1420383ff0f5a248c01387df018633345388cba804f119422f85ab0a8a0534088810b11ba06cc40182871a6d00660138019005a026c13c87370152011c03489df016e01ac3be890710b20eac02889b3022a044440187df148a10b4178806f00e20782035c9df08ca117c2a282790e6e0d1c004814d00d6233c48889030f0a21ac1d38051019e0efc49940cf822a044440887eb087a03545238f6a80d7277c232845f0a8a09e439b814d00d614944d981110ea624945d9406b8876170423188b7117221141d38f6b00d61f4a034c069016f02a400c809b04f21cdc01680270812100c3a2837713ee161447a877d127e24dc49188a7125e0ebc0a585c11486107c21a90d280d3011c00c809b08c601a4035c1110705011e00c809b04f21cdc00380b7008e154403540b78152006404d82790e6e00b401384650012001c22c840902e6100c3a28377065e27dc2c2892f0a3223d43be893f11ba248c53083af0e39011e0168465004e117c05485450032026c13c8737068e00240038459029a0cb405b80d907820eec29780cf084a041402387710eda0e9c18b852505a629fc07841058a5e053446789030a220c5c71e82391a89011e232845f0a8a0d1c00483c1077614bc02388b511a60b4c082404782960eac21285c1087617943a4846508be15141a3800907820eec29782cd020a22dc2d0828b008d04161d5814b084a119422f8545029a0c5c204874501e338f42e0843b0bca1d2421785b124ba3512067c02d004e02a400c88b9019e244206cc019005a0364201892a81b302a400c80d9080622f206cc0b7004e02a400c80cf8a4a1612023c0010a4a005c0a68bc31c9639a402386a4816f00b4232802708be02a42a28019013609e439b88bf127e23740de877d11ea0ebc4838459000e0cb42128317016e154442c40b78b82052c00b805103c60a7c5e68ba7179e16bc11940a9803200b422f802708ca0534050c24f081214ea04dc02d004e0064033c465001211640a6845f081205cc20184990a76093c3a28585105a24dc47a89f708fe14644538dc307be33ca016c019004e056c1738409002e119422f802b8a8216e200cc06700320b840ad401980ce079c232802708be15141408019005600b40fd817d013605840508f8f036602cc3a28d651a263044021878a8143000403381e708ca009c22f854505020064015802d03f605f40bd809b002e001c88180d9036602cc3a28d711a262e3c02084ab0d15019e00c802b005a07ec0be817b0136009c0038459029a117c05080a9049e019c05b80d90e5a02ce0a680a9049e06cc003845908021574197822b016502de0fd81430e7a072c0a840a988ca117c9004067860602840168019005607ec0be817b0136117c013801708ca11640a6824f01520514249840b05de050497880670b4e3c641e940a9829a093c18180a1005a006401581fb02fa026c22f8027068e001c22c84010aba0cbc11480a90116320c0d980b38bba28e47b78923117a149449540a985de05041ce40a1805a026c22f8027068e005c243815b05ce074c2dc402d803200ac22f8027002e1194003814d006e05ec18391e923e200640158007006e05ec183814d002e0c2c14c91e903fa075c0bf847713d6021401385bb005a2654054402d800e00dc004802d04aa049c0cf8007006e09544e6829d0ea2240c47a88f709921cc2016c9cd10e222dc3ce88b5119e1db446183af04c20b2414e84c91eb100660158027002e1194003814d08be0c14138826d04a609cc2a085bb0e8a02840f9802d006e1abc23b80a90032095458a8b53051622d200cc127016622dc3ce80190ed902ce4e680b30f5a1d543dc87a103ba02da059c45f08ca1504059801903ba23d447d88d3016f0a747c240b3829a1df43e680d31a6d02a60038037113222743cc87690032) (ReplayFast.packedGroup 6 0x31f407e8ee081bb00b404580df01b20064080813d039e3e8406f802d07f20374271408d802e0234154810501de08ec14590f91c55041600c801711761e7446388cf117a22dc1d080ab0b8a10fc2a585fd0fa5040622f801908ca14f4231900d25f5037e045802d0e8a03dc23284590202037c28c80170416169a06fc0170b4a037c16181e48203005c02e85a281ef022c00483f701ee100c07640f7811600b41fb874508be005c7f884650a7a01c405b814d020235c469b828b113603dc7b74101811600b41fb87450032117c1a480171fe2119429e814d01ee0ffc04f80f125a604046f48d83043a38b2080c14d04a208e473282211b2903e600c845f0692005c0a6852f1bd238c414588dc81ef006422f8349001205341ff83cd080603b404f80f125a6395413e821b1b7503c60a68d4f1c0e08e4725409f8032117c1a4814d113204ac6708e4b043636ba045c0d900e202dc016801708ca001c0a6845f046203dc184826d04de09ac07885a507ee14ec12780cd027a073c1e883ff079a00ec04f8837011503de232814d08be092c4b180e70a7503c600b846508b20c2413585190b4903be473852111d9036600b800900e202dc2fe8116816f005c0a689e8811b2254446852110e1021611e821b113101c600b83030b4d01762328459080646aa016c017005a169a01cc45f00320d1412a812b15a100b6016850d029a143c138800905860adc08b840507f610242aa855d0b6e4b84429854d02fe1f6c12c878e805b005c2d1401980ba00e4016801908be0fec1a3808c80bb1014016404b88be116424b88231362213a01cc409005b117c016803907fa0d1c0254039807202140ff802d000e01c401d82c1003201c4003802d007600e404281ff019a005c232800908b205f40a2847700ba04fc09e85bd061e1cf409780b701da0fdc10585b70a32168c06780d5845a011c45240cf93062ffc0e08cb8816f119422f91410a76254a02ec0850032001c0168071007605140b0845f0d920e4c232800908b2053407580e907aa4b341fb83eb07ca08c452884410606045c51d8519026201743bc87b503420a9a038c085007200b400c8009029a18bc0448a2f0c4603a41fb83e5013601c4054409b84da03da042c02d0032033400b8465000e11640a6809b07fa0fdc01b80b702fe021407b847725aa0c2412985190b4a0bd43da899b008e049c09182f8816f000400c809b07d6005c1f280390b7200b400383fd006e0fa41fb8459259a0f54066839308be126441b91370152082c05b879101aa033c57390bd15e1035657d8b27131a03e47a140cf80022a1400b919d02d223ec4818b051606148486c40b7906e117c22c8499000e00dc41188330f1e1d7440c88390e4a12cc31383af03ba0b5c30e86770bc6028c02281ab035e2052054c45f08b212642328414813700b400c845f068e012c046c6230739022e22f845909322ccc0a684470d7e022c54e81c115c1022e22f845909320d1c00b808b233a05a460788d2811720b4419878f103a20e4343821d0a3e0492025c02d00320e4c2328009000e11640a6845f01fe05cc20181f913ea0cbc28c8499058a20cc415881d13c64bf4153850513360f7c4ec804b19a900e601684650012001c22c814d08be124c04d849d011600e40548347011a05cc20181f9065e1464162882b103a27644f1408d8152022c01680190726188c0758133011902a6000802d000e026c0458039093a116422f84930032005c1fe83eb023620dc5a3898d21b1022e00c80170012022c05483fd07d61f72054c08b0032005c00480a9229e47bc07740a988be005c232922881170064232845f01160fac29d408b800200b404d849d08b2117c2498019002e002400380a90112022c51780b70076188c07483d5259a08c406190b3136218d45a3928f1689030e4278b411d0a166c75340b7893a116422f849308ca002407f8173080607e416290b31d7102a6016845f01520ff40cd40a9803200b404d809f00120534835830704960e741f480ec813f0c34080906a8137116422f802d09260064004817f01fe1b242a6826d013e03a2046c45908be124c00b8007006e046c0bf849d106e2bec5a38aa90af212ac145904e80ff0c1c1858298805b0064004912707fe0534016807184d60a12028c017029a0ac414c402d87f2002400c9127080e188c075813f00a2005c232845f005a094c914844080a3005c232814d08be300c7bb853b049500b622c83ff08ca146400c83f9080e03ac09f8009224e08c4311801708be16f429d885306121694013c027005a011e11689fb0a06249a016c45f08ca14ec22c8519008e00ac01686731101011e22f84650a76116428c88dd0b021e840908cfc805b05340c1802d1bce0704624402d802e0a2c6eb8f8719fd00ae00b814d1cca0a2c7714027914e226c452886f0bc222cc457822d0592109c03f4019802e11940a6845f00320fe4013824f080a48a2013c01907f2119422f8027080a1502013c01907f2005c01384050b721d12013c019080a00ac013801907f200b4512804700d204ec1b4861702720952023cd271a2601440b483731ac100b6023802b02c2009c00c834b0726001c2038a2506e60da401a852f00e200b47a58d4e80e3009c297802b00320fe41d28dbb011205a464181c4808f00ac46382670b8a)) (q (ReplayFast.packedGroup 6 0x3292034c46508b2146c2db8ac480cb009c1fd80eb04e201944b181b30012045c00c801708c615ac04a85bd080a100402380b3070215340bf808300be02b2032c009022e019400c8091004e001c22c8463080a100419781b50701019601383fb01d600bc00b806505ce06cc20080470b72001c202845908020cbc00b814d0aaa077c6b7828b1a6901960e783070012045c00c846300ca02bc03a406580320c1c0138419080a0fec07580b318d613a47d0402f804e100401784ff004e00b400b814d008e08ac03288af19da16546724065804e011c017814d09fe425a017c4ff004e00b400b814d045610040178929114a087c1108d970b2a2742017c02709fe1004023814d04560f0c3d38027005e011e232800907f60eea017c019000e116422f840507f60d1419792d31cd5009e016801908ca001c22c814d08be00bc023823105ca009c0f3824f04921474184826d04d6145c039806901aa0fdc1ff915f093200ec04582010fb612140798543115a227423f806480d3116423285170a3a0064003845f00ee01a41fb83ff22be126401d808b04021214079854325a62cb203bc017029a332c65c8cff194a0a2c47387a11042059c37e406988ca00242db8085021604c41de8069000e1a0a034c07700d2005c03d900905162d4203dc14d1ca501de00b814d1b260a2c6eb4073829a093c232845f228247b429d4069802e02dc7174027802e00bc02382e508be119407380270b7a14ea032c01925a6228c456889d04d20e843894027805e011c073813d046200b400c801708ca001c22c845f23de254c42981cf061a094c1358517004e0ffc24c803b011613a47d0884e808f00bc01680190012118c02380cd027a03b41ea83f707d60fa403d81cf00ca042c1c24065829a11642328515045603542db89bf19be32946658cd519fa110c0674047805e00b4232845908be011c08580690a2e01942a08a0d07c603542db8ce880cb01a4017804702160454016801723de01cc1fb85b700c901ce22c84650a2e006422f83490e8a07941ff82010102027c06988dd126e24ec4538503005501a6017804702160454016801708ca053422f822b055a13fc1e683f722be28348f7874501f201cc2f380f9002e0534034823911ba24ec49f85691cd101ce3ce88c71196233c45a87d3015625d2023c0191e1900be00c8463070a00b400c8465000e1164231814d08be011c1fb890d07f214541a2822b01aa01cc03b85b7022200bc1f583e50702469c04d82e314a200ec054409b829a08ac062402f829a1164232802d008e0fdc28a822b000e24341fc80d500e601dc2db801908c6093c8f4802f0cfe026c04a8037015f0e0402f80ae80ef08c422f8019068a0f5400b8459029a337c65c8cff194a332c66a865109560a2c67884e119d212645ff83e50cfe0252039c001008e0fdc016814d08b2119428a822b01aa00240748073197232440c88cca80e700b402383f707f2030400480e908b2119428a8007121a053411580d508be00641a283d508c616dc088808500e600bc1c091a7018a07bc17581cb036a0242039c14d0456006400b835d0056025403980b7051634d47248c49048601da05bc14d016d030600484650032118c22f900d091d02de1458de6810b04843d04073802e05347338d6f010a375a032c46508be14f40a684590a2a08ac00b806504a2231c46588b5119e2264281856919fd019622c84650a2a005c0a68cb9195632f414589b4808f00040168465029a117c075804700e602dc0d9854101821d140328c93171e34dc68982810082086c87640c188be11942a080170012455408b85bd060604c205bc4650012053422f80d880e700b402380eb0032117c1a4801708ca00240038459029a01cc0f3824f23d2045c29d901d025e0b9c1ff822b04020c3c13684990076022c24287db01a2150c07980c114ee4b4c59391671509022e0a6822b0032117c1a4881d198e0a9a039c02d008e03ac00c845f06921194004814d03661504039811704a645543a28d4f192634dc68983ff04364b6c969407388be11942a081b3005a011c07580190692005c22c814d022204bc03283ff0b7a0c1411385170116095c039408b8032053409592d313960f1c897827c8103006422f8349029a038a032c45f08ca15040d980eb00320d240168017029a1d146a78d711a6e0ffc145808111a60cd446e404781d61194004845908be14541dd808b008e06cc2a080b700ca1d146ad4065829a08ac00c801708c60d741c08f65012a017c2ee807517e6272a023c14d08b2119428a822b00120064231845f03ce093c8f481170a7604bc173830f0702019402f80911eee01d43da804717e6308a045c0eb08ca00240a6845f011603660f3824f022e14ec09882e706120922045c0eb002e119422f81b30a8202dc098811106060afc04540b788be11942a0814d0456002408b81e522aa1d12045c08b0b761d12046c019015a424c04a408b802e05346b88d371a262e3c14581a5108d01c6232814d08be0ff42a0826f01c20922016c01700e216f403880b7005a006400b8465029a117c06c808b0a7a03dc06f83d500f60fe41fe83450202033409e81cf011a037471e8c571cea3a5c749828b0da10376232802d08be022c29e80df01b20ff403880f707f2040409e81cf002e02dc066808d01ba) (q (ReplayFast.packedGroup 6 0x12a409041bb80220e3c86e838308d646ca0dcc1c3095201aa0dac4a5004103a60d280e8821f042c1b7810e828312940a0414d894a069c0b4814d02a504fe252813e8367069407840099c9a2eec0048c40835f2f740048c6a8357004c005415d82d205720cfc4a9038604aa0cdc0271649057625084d7146d05160a2815c8323393c585816709e506161ac802e830704ac553408389520694041815682ff12940d380f082f7086c94e4179810219820bac1c30201033e0d280ce82e708f40284171834e05ae11080aa82b74afc07041518516046a0a6c6450181052e0d381498182177c2eb414789ee400410941438386050a0a2c0810c9d050e0b4806a828302cc78e90fa827f069c06740018002061209cc0010cf504de00090c2800f001c15c413580021b5a03cc00100f104ce00090f28053001c01440cb8002032a098c001246904be000875a80fb000403e412d800240c2095c001204504a60008648824f00042944125800e281a091c0011e71048600086ec823f001c179411b80023be2088c001256d042e0038f3e821300041af41058002173201fc001007d0406000926681ff00047fe40fd800e3d8a07cc001242d03de000927e81e7001c94240f18002472a077c0011de103b60008bfa81d7000437140e9800241ba073c0010c1103960008f0281c7000482e40e18002464a06fc001230103760038f5e81b7000489d40d98002442206ac0012155034e000873281a3001c7c540cf80021d0a066c0010b91031600085d0818700042ea40c180021b8205bc0010db902ce00087068163000436d40af80021142056c0011e9d000e00080028157000431d40a9800e3f5a050c0071f45027e0008f14813b001c794400b800e002a04dc0011e2502360008f2a8117001c23340878dee4262042c0010dc219140b3815500e9020e7998f30810300042ec407f80023c6a03dc215245501de11d804680cb05a4032407582ce0192039c0010516010c902407180023b6a036c001032101a6003847109d6154c7eb903705f60c1413682730a7a45d42bd85bc80cf154c2ac406580023ffa02fc00102ce3d3c3838ee71e3a05744bb874080bb0004340924a80a30004877404b878242d2023c0011e4d00ee00085088073000486c402f80023bba016c355090100ae77b8f450e11009e0038fa4803b071c000874a80330f2c1c840178aae0dcc2494009834a112a003c01d005e03fc01c801908be00ac1a48027003a005c2328009000e1164231814d0812150401d804723da16ec0b98403080e0174016830305c227dc1978a49022e0e041538131234e017c095877900ea08ec1654047805600e400e84090e8a00b6015845f08ca00e400e84090a8200b40a68403080e01744fb80d50102027c71682391cc900ee015845f08ca00e400e84090a82009c01680170012001c22c814d02e2100c0b98517080e03541ae8067065e1d142ce80f9013e0a34732403980560074232814d08be00e4050802f01fe007201cc01d04de00bc0a682e701fe0922017c01d08060074203802b001211941dd801908be0d2400e802d08b210240fc89f509321454017402b87fa0072013c01d07fa0074203801d0812009c00e801908ca00240a6845f0056150429d826f05ce092409e8ff91dda045c126812f01fe0232015c019007200ac0a08094805700e417182eb005500e600e8039005609bc42981ea80571d140154039802e16ea015c02d200600e4013801d08ca116401d88dd126e100c28a89230a0200aa01dd0030b0a007201cc01908be0d2448d893b11fe232c01d8956804f00e4013403b866a148c0784027804e094c00e8019002e025404982df0e6e00ec03891ee8077094c232845f0a7611048018066807300e400c82dd0ac615aa017c2c50115009e204801d805a0064003802704e200bc025801d091a00e40bd817d092206dc01d91031ed20fec200855d013a155c311804723760e44220806d13a2292476e403b804e0fec01d8019004e0074246804b0b3a09c401c817d005e0b8416f82db1f4203ac0d9855d1acd00ee0258027003a006424684630b3a005c0a68299056a00ec08a83848077006422f801708ca00240a680eb0232079c8e981b30a8a3e846b48d6b1a4634cc3548c0c8073005c0a6807e803b012c017802704e200b400c800708b2117c032834500760fec2008047065e00e402880eb012a079c00e85550aae46ec0e840518072001c01d801705ba2684028811100e500e6003803b002e042408a89b900e50076004802707f6012c138844101da1004023800700ca00ec22f8019068a3e3c0d98039106e007414480b10a5e07c44f9899501b501962028026809700642318385005e009c138802d003205341fd8065021610142008047009620a442985550aae08ac2a6817f00e5012e032810b000e009c2008405005e00b40258c83010e03942d98037106e01a2025c027005e01940858007080210141388019002e0534025854d007615742ab848d045647bc2db8fa119f1012e0168027005e0fec032810b0032118c2008381000e101422c832f04e2012c0bd89eb03f645a2025c0070802101422c832f0032117c1a48271002e0534039822b132a467c2aa855d09d247bc1278fa10096259c061884f0d9629a40b5882080e7119422c851b0b6e01a40458cb902ce) (ReplayFast.packedGroup 6 0x2e4c3d28d8e8147042c57180a31b1d06366d28d8b1b6e36cc0d08d9b069e06fc574816d031906fe0d08d9b069e02ec0138b970386072a0d0c0bb02162ba40b68353031b06346da40f5871e03d20cecd73017e35e20cac31b015d06460388c3c827706940ce412980ee3bb497d834880ef068403b40979b9e370404b8aee80ef065403b4127973205b4545411d9e3a04c2061d2910185044e111820e80ef01dc0f9839b0ed61064089834481d316b427640d5a1ea0302069c16d00d501de09d80768137379c5d28cab1f1a35ca03bc19100ee026c6998d171a6202f407c8f45012e2b340138b83037a340a04dc0770136396471c8e631bca090c05e81fd1cc20e345888027177e03a46c8409b80ee026c25480f71cba04a49128d94813707cc03b8de91bc207f46f3854903fe37ac06a83d50736464203bc09b00ee348c6b4823b007207fc6b54077813601dc6a28d61095207f46b680b3192606fc689407780ee02f404d8d191a3e12a40fe8d250a9207fc694828b01a6035420683d507720efc1e0845d212242d204dc09b023a38a411c803903fe3b8208ec25f00da07fc01c8e2a813707f4036809b03e637e4927868907361dac36990b90689026e07b823d095207cc01c809b1c3e38bc1cd8f79024d026e05e908b08360f5411e84a901f2026c05b866d05021c7c08e878903f107fe0f9839b12e107f605e876b083248bc1ff92ee83f7433465f41f9847a422429a852a83ef16b42af41f388321dac05e83e10ac246420f5c4ab02a107a614584ab00fd02fe20c80be83cb481c8bb41e1895600820efc2390071068620c81a0832b02f40ca41d1843632da00ec28b0039072611d8038838b0a2c04641c19a16371492e8dbe82770f8409d4103862a040a07ac01101e901562298054837f088434241a185461f5200bc471002d065627a8a1480c31064030419389ea0c620c8c3230da5039e02180e681a7034c693418da15e1ba4829418b949a293c33a4187976e009c58341839772009c5844177968a009c5f3417582d200040c68193219103a602080e882bf003405285ea82bb05a409a4137834e0782099c4010e59040e1558e52806f040401b4029827a00a2080c1670002064c0c6905a81fb00fc886808101ca062c258403f8c9a065201bc0210266061c382401982ae3ccc2eb4009801202f49088008800b13e420b8005003e447c00c890d076d002600480371b6644741c98db71b6a070c06f4037820200fc00481d11b4a01d46cd911d24de00dc1c9838720aa2ba203ac46b06da161a01fc1010012306c07e81c1007e36cc88e926f07260e3c6da8d9b094a01d409b8da480eb428c03a8db6807f002460d8043038203f408084ad0376366c01f8da5223a49bc1c9838720aa2ba406e815c820300240818db7038612a420e80fd172e01040808d09205e046a0aec1011a11040e00481c481fb00240ee8d8a81b312a403c40a386a6036203ac027005a2ba201fc009244236dc68481c902010026004803f223a49bc20e839307360e1c0f580a3071e018c03a80fd1cfa39ec51a8e790386495207ec0fd214a41545998eb91aa63adc01381c3047247ac0af86630d1903f674c8e9d02ba3a6a03ac41d24de018c1c7911d03d60e1c1cd8393006e03f473d8d3b00ea2c6a07ec17520aa060a01bc41d095a009c052800d06e6007c01b901b01fa102408181770e5a0a5422e85912556454c047418380da2b4a0bac06d1a9103165e281bd1cf9028e20e81eb001200fc06280b50145048654881bd166d0316504813d0147028c0368b888147010409c8c8d02ea339a041c041010500fe004926f083a07740f58e510952070c0518e35071e00fa051c41d223a49bc0f581dd073639047288387072612b482a90a5161639340518063001a0dcc6978c75203603f40b081a11ca9028e0e184a9007f04845dd40098d2e002401f80a3223a49bc1c98387071e31a462684a5018a316c82a8aa701ba06fa062d0a318d6009c26f81828147002401f926f071e028c73d81a70382010c1d486591e3a1a3466840a3801244741c9803f008a12b40f281e90322010c0e0810100fa077c04080c5066e3c040b1864f0bee0d3421e8e8d014643a20f2d0a3004e44741c9841d008607947ef807c83d305fc74d419186a2059c18d864f088900fe01f81dd188100fe0ee817f1c9d00260f4841d03d6002401f8c4d0322065c0dfc06d181506465af8041037d00fe0f48009083a07ac25681c1007e2f6c34f865b0cb23b9c78e90cf1d1a1a345bb914501fa2f8201fc1e9007e002620e81eb03ba12b471a800918822eec23580fd034a393c72a84a5032214dc0cb82430bcd07ae05e918883d30c542fc41e7a0aa2b2208fce451612391c0d381e680c70284031811e81b305b406c41e782ce411433190ae83cb070409192bd03bd078e25280c083c3129405541dd8176077203ac239094a01d20cbc0b5021500fe02081a5007e0704327866102be065c10280e483bf010c0e08c090189077614b800a829306a40a441db894a371a079c47501e5075e8538dca83a70d4418d402f9f8e00ba0e8c473229900ae058802b0181073e0e180472042048a0e5c7a51b69071660d8b97038200fc33090a71b69068612183d90341028e05183dd0d7618020dec1c3037904b61ca812c837f1c3c0998aa6837b))))) (q (q (q (ReplayFast.packedGroup 6 0x49a012c1250027042400980771aee36c46c4802524ba018c683401b8036007c085401b86ca1ae482540138026006a012cd891b6235dc0778c188037037c6c54013808e03b41cd80130036362c0338dbc803702d40508ff91dda07c401280330399004e6c580ed002602d485180a6802703b4051839b0016004c00d806780ce3422051c39b1b2e368c6c292b321463454051800a81db04246d240478212048c05a80ed0292001c02341499b1235dc92e92a28247042408580ed02460e6c00380d3008f011c145814924ba2e440348d7c81a7034c7fc41239b1235dc14581c30246010404e8b9481db36c40038ba3008203b46e6417989ea004405e83cb1301014e05e805282a30e748064109805202f40848125801235e2084c029017a36dc01480bb1b1636f49228067a4ba35e2014c067242200a2018c34f018500a60188c8100521d5c6104029805200c40338c810212014e20c80528213367c6e8802102a22bb403183511f5a343a070c351018702b477d8339211a42d2031c0630249029e6828d871b4649746ba409f8832029a018c09f00ce030c01840a7a60206041e083d5014d030e20c818107aa4c041e084a9014f02cc0568f0b1df6015e18f804b86760e1c02b40318062027c25480670096009c05380791725029e05384190186014c0c240c382da1184277900d21be0e4c1c3862b190a34444e583c302120c7a053c419242234546cb8ba30082029c6ec84f5077a0f0416a8dcc814f4afc3359089047a0f6414092bb0185012e0338419242200c404f84a9014e012c5718d0306a23eb40708d948097019c018809f09520a2c025818509ea05e20c2cd1324ba360a0bcc06702db10648ca404b8096118480690df07260e1c31581e6809710641df83d5009607dc81d411786a20652053c4191a2a2bc41a884a9014e3764070c4f50097012c1de40a7814e479a018c0e102da009c08b803082db03840138067024b106409240e180ce038420c83e50301038604f8067005205e49088419024e05b4070828b003a304c61281c31e4105e603181aa82db365c60a81d51b2903865788c2701c2373204fc067005202fc9088d870952368c14584191932027c6d08119879a4bba031c41900c60f94030406780ce04640ed90e102a301040138b9c82330464033412d8082009c5cb4119804e046208bc04300822d52033c0671b6d028e00d801280cf00a408b815103ba080c25483331b362ba46848dbd06a235e405181c301d236ec03383d5025a11c42a9863722b2051a033c47109ee1c3411882ff028e1f1c03341519b1635e4684800924ba36f20a4c4a91a022dfc68a81c30082054208bc0950052045c00d83931b3604f41188ae9248635e209ec13d20fe400a08bc0a10052004a070c3510cdd029e34a80e0812b12a40388c1a8037028409e80951dda0164053801b022d04b66dc805d1939049e1f88e5682370a2c034c4a500d101260208048823312a4057818d172d037e6de801d1835025e2ae872c808f363c0238b9280eb04c42ca84c0805306140148d7f1b22002464080091ba60a2c07f8f17173a0ed404e406980820522014c029012e35f40238b91071e00441988d78808f01040764029812e00240148dcd0386002404c8ba3071e00441988dbc8053061404b80df0516011c0e1806900ea00a2034c041024500a604b925d0516011c0e18b7f016a065c2e7823b003a06745aa802900d1037e0df8d8a813301040bc40478666028c00480991b8a002425481b9008e3c5c0b6823917462bc406e8d1481330ccc051925d0516070c25480991a1a027408d8b9a81330ccc051925d0386002425480990232065c0e080df1e2e0e4c5bf8f09071e14b437c4119a4ba070c09381c102322b22093c0b5013a049a08dc0410235049e0e181b903d6010409340998666028c92e828b0012025c2368099032e07040968c048133070c04c8c1d153a04661a984808133070c25483951e9204b4330809915d5025e0c280971afe072c6c84097830a025c6b98d81192a12a404f828b1b0a3f646bc4097812e06140eb8009095207cc08c8ca9043e014478b823917464a2404e4119838612a4145925d023202d414584a9013e07ac020809d16d507ce0e180090952375c145925d023202d40918041013a2e7a0ebcd8f038612a406085df214e01d45c940978666028c04b8d7f0397328c30c80091902374c065d29f0181025e0658d7901960ccc0518009012e36f4254828b24ba04640cb81cb0fb606e20e5c28b0952027a04bc4a91bae0a2c92e80f902323d140cb8096819712a419980a3019632546c0809f05163f646c240cb895200240658dc503723c5c0b68ba3017a009c57840cb838612a4145925d019613d408c80b907e2401208ccc85013e3442065c119019632846e5821f040d032e04f8c9f0196329a08ccdc11b92032c6ea40298152028409e809d064a00a491d837d1fa204620dfc0bd0832407a0d0c5532001061605d809d017e36dc05f818481d30f640744185972e35e4020818482f305e4853419d9b0637440e1819d013a2e820cec041010219840eb418d80824afa051c0a3031a12946be418d814600246404113848a044a04cc6950bf63e4c874834b0132161c5cc40d3a1263bb2051c19d031a02fc6c48d8d1b2202f40518d87069e070c0698ae3004e) (ReplayFast.packedGroup 6 0x40e4118813d15a5017603c80bb01663c742788055001213c427f80ad1dce02c47aa8ef717b22f8c5ee81c3037242b40b281630462084c140814503322f840d381a30b5a090436c818b0ae61ce42cf40158052042400a80af0176015c02e806f08c2045c0138aa702fe2cd2037c0af00ae02ec01581c080bb02bc02b807900e22d7a01ec0af00ae02ec0158082802b00a4084809f015a3b9c05d8015004e00f423084f7022e01bc057831b069a045c00480b31e3a02c48038b3d157e290459c805d1676008c8668f8904420f0c01d81c30b5a09040d181f2807b027c00a80bb004e02b47738085007a01be8568b36807b02ec04280b31e3a015404f8015004e02bc34a82310426083c3e38293042a08bc0ab830d04ee069c0e68a1d007a2d2456b80f7169500f6004814708e22cca00ac0bb013e035c037801508ba118422b84f7007a1a440589007015e1a5405681c3037a421c7d4838707020e4c19d84d3010e14945f3406f815a3b9c856803d81663c7406f4015813e005405d831507a601bc11890e10426083c3e3804100020a4c117908702c2056418682751f5242d40e689a9070e0d2c07d803d13da0454044837e81af0c540d5408396be020c63540a98226002459b8b330386154c0548471028e40dc118834b0e1a0f5409240578d121a5420c818126020f541e08056810708448628082808f08fc2ff40298052011c0c88071008e00a461f8c450006050478b803702d22d6455091111885011e014801900e2314400181a703c619147a280bb00062fd40ab8f89042a31548b68231215a314a00cc02900e200646308c5f0006011c0a081bd02ce2d748888aa4808f000c0a68c5c803302ec00180090032011c87081f102ea0e3c6398fb50376075c558404781d2011c22e846109e206ec0598f1d08d6000c312904520c20dc4099903e808f03a400180b3015a011c0428f1d1dce035c5b191111555035e00181a70282055c10a820f046242b45b2911101ad03a6633800302ea438202ac16902aa019200cc0550006002407a8c7f03e22d9c108801918f1015602a84fd000603d40238b6280ab13f400181a703c6011c3228f4502ae085490e8231215a03d45b2402981d2033c01480551c6a393c0da8041235a0e3c087810481d302ec014c0e900520474719803700f2061a08ec11d0216047a08ec10b013a01e401b8a8e820b39445858167215e191c78e8236805303a40148d8881d30154074811d0209051623881a0823b39f40e181bd178a009c0958b1a820b07e4074c055019e02740858009020a036407484f1023a3b32074c0d900822cdc0b380e8823b047406f41059522059c0a08bda81d3025c810814481bf3b246738f8d17b9015605e816b01be064c02a8e3d1c66002471f8e3901d2018c69540558012041402a40df8326037c6c38e3b018219140a4818702ce07ea0a4d1151b0d037e0c9810b01be01840608645039e06948228148839f2a3c4f08740832705ac27e8009032607e40e7802703fe070c06081bd1e8a2f3481c80631709073e0fc84fd03fa13f40428b2101ee018c567419389fa08020b5c193017a08140048207004e07e40b58027001213d40ff800908324c041e081cf00822f2c5e78b7124662f1a103c2050012081c71f8d871c762c1c65f813102ce1f12103c41907c606020e5c1cb176d081605e84f5040310641e583bc83ff3a540238bc883fb021458f41f9805236620fbc4f520ee41a429882250b4e145200cc2310031024e0b081b91ca10246013839b014a024404981070cb9064e20c8192809b0134013405d9d92017467341f38e5e133a0f8c0432541017674e805d166d07b605d802681870d440614005800a0f2c3164093873645e404982e91385079e1f887468297052c08b404f895a013a0f2c04300822d6a0edc1c3255d075e230808483ab31cc1458c428397059c09a404985160122092c4eb0e5101262528048822713ac089404d80ee0132045c26303d9000e092808b000635fa0cec0031b9d022e004819c80ab13bc23683cf0116015420283fb23b1030e25580c2838f342403b8d068033487400c9076838331b4634802317f1006610a8281034e00620cecc8100e1065e10d864c82d738ec5db8e3f197e0694255816a832b2fcc0ab418d80f22d620c2cb13161e2c5c9208ab882f3154c27785150afe169a0adc04302b505be2358178827712ac09d414b893e118407041499332055a09bc21d026d028625580a0819712ac0654061871e091c77f806082770a2c0a5412d82de0d5405780c101661a2432286cd21c5049e03b80b8824b000c6104123821236aa082c46d079e407c975837b07f20ca2076c077019d037e0848d8881a7054c16c8156819f04240018daa8173000c6db40a78e76078a051c28b0956025a050c28b0131011e2558046812f010404b4035814a003401a4099808204ea04bc1a501a9025675986d519b9019e0f28f88808f0104067402d88d2025a012c03919d9004e1a98e5e8007000c05f80128007004c0ee8095000632046bc81c301da004c05d8025025a0082012c39b1b362ba46da802d1b660d9c83840038006306c0e38013017602745cb80991b69000e0098dbd0176042c04e8b97008235e40e181cf0006041427b87011dce36ec7fd90390726034c6844013804a1a5c00940338172)) (q (ReplayFast.packedGroup 6 0x382205bce15001a02746fd8027016e2c1205ec0771c2901b60368006817703bc0034027801a009a04dc007013502d600680b6813b003404e400b801a002a057c28b012e2ebc36a8b6c801b02f40064025808600cc00f400d801a001c057800d016a08e40048024815f02d4006823900a202d4006800901a900366588d790176377c10d80af1c26003409c8baa815f02bc05a40b981da02e206ac1df1b7902d605a80d480a3086c02840d581aa02f46ae800901ad035606a924481af02f468e40d59d0e48b4069c21b019503460208027174d033605d813e819335dc05e8419227a02f420c90df0d2e01846578119070e38246f68e01008e0f0c88b9176818b35e403b8d76818749a404240c1800e3772052cbbf014a2e2a023ce27002b03046fb80471c2201dc05e8e05016e005458040c1808a3842023c0d9176100660238018816f011c0a540b3808e035204bc047012d02c6023812c815f011c0b94099808e026203ac04700e902b602380e080cb011c03240ab808e42d2000c047000102a6023812a814b011c07f409f808e03c2049c04701c50146023805080ff011c03f4091808e02da047c0470161023602381988113011c04640458d2e01140308bb0808b011c7118e2f008a01040d4841901aa0a0414587031bcd021e0d389c08043011c03f80b300423c740c48f88810b011c0604083803e0206021804a80d7011c035407d83ca015203cc047221901c6020804a80df3c74034c0470165007e00f8c2e80cf011c057405f808e1a42003c047000d01760238203000d015e0238c77000630dc5ff80a7000d013e02380aa803f000c023804f18721a5c61d8c33015a1c640598f1d017a106402b83bf07aa30d40d391c70462007c0ab90131851015e03b846102a1015602390e0809f02f45f880470d2e30ec0278315013a2d5c02080cd01023c7433080031f1a028404b8c37243630a414083cf03ee4baa027c04f153e01dc61684f50d2e30ec0618c2a809f01540018c33034e013c615869718762fc40338c3708d20f340bc4055809e30ac6188077185a13d4018404f8006003c4c38c3718662fc40238170809b011c26b81a90712439a002c4ad03760012018c0470061012e0108047894a12a42f480091c4100f65d48041036a380201dc0691c01005e25581c5002d00d60048ed8805705d40f040178956001a006c00d002e38840158fe11be500ae37380331865005e0068fe1001a00ac00b8043006630d200bc1a7002d00ae0069263005600ce23a83e7252d00ae01581a7094a03ac6158033006a30dc55791a301e630ea01ac04f18761b545f84033825a30c2015c07715f1005e0e880e480231064019400d802e003401584a9004602cc78e801115fa32d4307816f1c2d004600881a7017a05bc4c380d28057388465b86d50eee38aa00bc00d004613d400b8e01195e1b54014c6971c11005e01180291c4237d457f8cb7002e1b541a8821b1c561c8c18e4029804612a406080bd0052029c10d864d1be500a665680e1156d008e706801b814e32c2006c00d003e005400d401f97e2029c619401b9c1e039c7064017834e3882006c0dd001a002c00f80a50046006c04781070cba420c00b401b80460034005801f00360734182815f24e6005a011c00d00160294014808f020e1974011830d03ea057a011c1b10612008a014c01b039a0c14011c17d02bd006e18681ef02bd005600680d0800f006c0148007002a01dc728819f037a2c2c0268bba8037006c014801500e201dc635819f037a02ec553802716bd006e00a801b0052001c03b80bb004e008c0b3819f02823b02011c0c10bbe191455f8b35166e069c01181c302ae06644b58b38803700540148007003601dc1cd81b7005605740de8eb8805700a400a807717ba050c5ec401b80ee01e45488167241d001e01580070322006c00a803b001a024200dc02b000e00a45db81a5003603c461e401b8056001c00a8029176e057471b801b24fa2c1a00dc0290056072c003c015000e00f400a801b00520434060864500f24114547402b802a00a401d81ed00ee031403b8a0f003600ac01a81b318cd00ae0b481af13ba00aa01dc015005201dc01d8e7d033e2c6a01dc0150052001c03b803b02ce067c09a8bdc807701dc090403580ee2f145078bd8805701f45af4029824e005601480151c82033c0608645005602f472281a7208a060a015c0cf002a00a40de8e468053005401480cf017600ac886800102ce02fc0cd402b802a01e45e891ad09fa05b200ac029002a04240158047006a01c46204035a21a00040b0803b015e012c00680a5203600d406e834b08122fb485a831b04ea0f047e0404b806e2c2a023c029005613bc0578695017a106497783bf07820f540258fa88057042400a80290056011c0d38071188900ae01580af0d12015408190b524460d2c5858093203501560158009017a009c0a58184805700ac01e404781663c740788194807b01c40c6402b805600ee03c8bba805702b477380b31e3a02bc344860d00c601e45e08b6f13c22e0c5df90cd20c60f0c7c4803b019203dc85681630346011a00ac1090052005402a84f1015e02ec02b805f005600f405d8027154d00f6278803c80ab00540148109013e13c40568ee701663c7405d805f00aa017405d802701522cdc59d81c3215a) (ReplayFast.packedGroup 5 0x3400980d902623c7408480270062069c01540319be603d46f1402b80de32cc7cf8ab680270034010805d000e070c084803b00d6002403f808502d2036c0ea400d8212008400b802b008e06fc2778df11be6004c57a800d006203346ed40319be6069c07580448057008400b8007038600ec0158031003a07ac0ba8c4e806300247478e8b08f63162015c007037e015c02180bb0069008601881bf00423b540238007033a00ac0ba80348043042401080691e3a069c7c48cb719de405400340219c42001c084802119e900c600b8e8514fa37d400381090076015200bc079040600c40848697002e020401d81d500a6017a00bc0171c3d01e6003803100f202d40138afa80f301c40188be500f200ec0ad8b6080f3001c5d64073934601ec04c406d804e2a92032c08500f23d14326818f0891017e04b8089006e035a02ac16900ca01ac0428069046a15f432286cd069e2a640a9848303b2022a00bc28b00fe011c27780ad010a032c2ef821b0142005c5b64029854e032a00cc203062a01dc00c80c4802f009c55b4005801e018c0148109000a015401f821d010a065c7a280810012003c02b81e7180208ec00b90ad18fd011601d801e800b003c031805f021200140408045154615f460b80010e0901160048203037e015c5f98021006e032c56340058212007c03681bf000a011403980b680db007c6fa801d01b1017e01d80d5001e037403e403b80c6003e0078029805200ec5c88d7d0236036201dc0af01b100a601380288063017c2308030805300a4084803b0052018434b80b7012202d4788817b195900ee34b80b715c22adc36a8afc805301dc0648077175201dc014828b007500a603b8028801f01b40074035801233fc0978034801f1a5c07080df001e038c08480b515be07a456d40e38d2e038c6948d191a42046c0308b8081c71a5c06f800f0212038c56f819f1ad5038e070828b00fe025c6a180611719038606f800f037e038468c8acf006e0422070c4ef01be003c34b80e10212038c01b8ade81c7037c084800f015a021403c8ad90bbe1934000828b0386053c04640e189de037c00780ad1595037e03b81c70d2e35446a686d5191502960b380a38002012a007c00f0406348c0048d6b051601c401380a4801f01dc00781c7004e1a5c5c380a31aa1036634b80b6801f009c005800f0212036410d811101fa2e1206ccc87037a2da2068c07700ba37b2060c0770181014611d8050812701a478e81ad07120b540ab85070125022e11d808a80df01bc7c4400d801a0342018c00d006102b600680ac81af00340bb40d5801a042a05bc0b700e22ed205bc0b7017a))) (q (q (ReplayFast.packedGroup 4 0x34c5b9400f808e13c4066400d834e001c145813b0072078c00085df000b05640464003817e00340018005001e004c03880108027004c0078003001a00145794013801a02d4006800f0006001400981bf1bb5004e0078003001a00146ed8003001a00140348f1d00c2026a008c0271749003e0068003000a001a006c077001a3ab470180070246002404a400d801e01dc00680c90d2e01dc003802701da067c59881c9165d003e03b800f1c022ea40d480410166036414580bf0181003e03b80071f8e003c04f80110082018c5ae401180ee00ba006c00d01820044007400d80ba01dc01e805d00ee0322001c01300ba003403b8e03002e004c02e8077001a000c0df80150032069c0378cae802f004c03b800d00063ab46d4809d17a6023c07c8ef70c8a01ca009c077001a004c7568ea5010a3d1470081c3219e36a2009c077001a000c0df80c1002603b409b804700123ad2009c0c1037e01dc01440038006001c0068077018203446ff8e031c02004c5d4804d07821064980401380ee001c064400380761a5c0068077000639c40618c60800700340098077011e007477b8c4b18ba317c0248b5d00da02c4001401380ee39dc0618c64801b004c041803b00420034009810901b2005c043806f005632d426b8074805702fc6f04017802e) (ReplayFast.packedGroup 3 0x1c005c0b900063834001800f001637ba007c04b0006010404e8baa8017000c0058ddf0006006a005c003001613c427d8047016e4904658400b8006003c5d581a70022009c57c8e0f2416382c23980cd0006383c021801f1962009400592c3254e0e6c70981290b7202f41a585ad00b2016c05589c7018e013a008c0670006003c5d5800d0d2a0334021801f03ba32c401380b724822be402381d306a2116c19c8e0f07aa482c70581250a5e188c203802c801f00440208093001d004600180231bbd00360018dfd0022033c05280091662003459440118022001c0018dfc8023000c6fe8003004e00246d2807117ae)) (q (ReplayFast.packedGroup 2 0xc0088abf014e2cd2009c009000e000c008803300262cf459b801d154d004e05c8003001600cc0ed80a88023009c05c800b0146001600380b9001601c404285df0cda012c0088065007e001410640118012001c05c80d5179e05ec5b8400f8516021400080cb0072177c002c14f00090026004800a800f) (q (ReplayFast.packedGroup 1 0xc00080270009000e05c800b0012000c0808ac68007001c05c80090006029c76f80070172014400540038172002c0018013006e0032001c0070172) (ReplayFast.packedGroup 0 0x2580070172002c00780b90016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29923 : (runProg 6 (evenMask 217) (s29923,get4 s29923 0) p29923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h83 h85 h101 h108 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29923 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4226,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1250,Z5314,Z1250,Z1250⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7051 u74 74),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3394,(R (R Z7600 u83 83) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R Z322 u3 3),Z4398,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1466,(R Z6573 u41 41),Z1466,Z1466⟩,⟨(R (R Z2651 u50 50) u51 51),Z7170,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3632,(R Z7752 u41 41),Z3632,Z3632⟩⟩,⟨⟨(R u108 Z601 108),Z4583,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u32 Z1642 32),(R Z6815 u83 83),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2958,(R (R Z7307 u82 82) u83 83),Z2958,Z2958⟩,Z3825⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4775,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),(R Z6919 u83 83),(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z3141,(R (R Z7498 u82 82) u83 83),Z3141,Z3141⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4270,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1327,Z5467,Z1327,Z1327⟩,⟨(R u48 Z2351 48),(R (R Z7091 u82 82) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R (R Z7623 u83 83) u118 118) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z378,Z4435,Z378,Z378⟩,⟨(R u32 Z1522 32),Z6737,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u49 Z2682 49),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3658,(R Z7780 u41 41),Z3658,Z3658⟩⟩,⟨⟨Z671,Z4647,Z671,Z671⟩,⟨Z1749,Z6846,Z1749,Z1749⟩,⟨Z3006,(R (R Z7327 u83 83) u118 118),Z3006,Z3006⟩,Z3858⟩,⟨⟨Z1095,Z4924,Z1095,Z1095⟩,⟨(R u48 Z2035 48),(R Z6957 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3191,(R Z7528 u82 82),Z3191,Z3191⟩,Z4078⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4318,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1378,(R Z6001 u41 41),Z1378,Z1378⟩,⟨(R u48 Z2411 48),(R Z7121 u41 41),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3493,(R Z7698 u41 41),Z3493,Z3493⟩⟩,⟨⟨Z471,Z4494,Z471,Z471⟩,⟨(R u96 Z1560 96),(R Z6758 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2756 u50 50),(R Z7239 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3737,(R (R (R Z7823 u41 41) u118 118) u119 119),Z3737,Z3737⟩⟩,⟨⟨(R u77 Z764 77),Z4691,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1808,(R Z6870 u119 119),Z1808,Z1808⟩,⟨Z3049,(R Z7358 u119 119),Z3049,Z3049⟩,Z3880⟩,⟨⟨(R u21 Z1160 21),Z5070,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2136,Z6989,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7554 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4119⟩⟩,⟨⟨⟨Z289,Z4355,Z289,Z289⟩,⟨(R u32 Z1425 32),(R (R Z6205 u41 41) u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u113 Z2515 113),(R Z7141 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,(R Z7727 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z544,Z4535,Z544,Z544⟩,⟨(R u96 Z1602 96),(R (R Z6793 u82 82) u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2866,(R Z7263 u74 74),Z2866,Z2866⟩,⟨Z3774,(R Z7851 u119 119),Z3774,Z3774⟩⟩,⟨⟨Z989,Z4733,Z989,Z989⟩,⟨(R u108 Z1846 108),Z6895,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u108 Z3098 108),Z7386,(R u108 Z3098 108),(R u108 Z3098 108)⟩,Z3990⟩,⟨⟨(R u32 Z1212 32),Z5215,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u108 Z2217 108),(R Z7020 u41 41),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3333,(R Z7582 u83 83),Z3333,Z3333⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5432,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7058,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3412,(R Z7604 u83 83),Z3412,Z3412⟩⟩,⟨⟨Z335,Z4406,Z335,Z335⟩,⟨(R u21 Z1481 21),(R Z6641 u41 41),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2670,(R Z7177 u74 74),Z2670,Z2670⟩,⟨Z3639,Z7757,Z3639,Z3639⟩⟩,⟨⟨(R u77 Z647 77),Z4606,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1648 96),Z6830,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7313 u41 41) u82 82),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3830⟩,⟨⟨(R u21 Z1050 21),Z4800,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1943,(R Z6925 u41 41),Z1943,Z1943⟩,⟨Z3153,(R Z7513 u82 82),Z3153,Z3153⟩,Z4050⟩⟩,⟨⟨⟨Z180,Z4282,Z180,Z180⟩,⟨(R Z1355 u82 82),Z5483,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 Z2361 48),(R Z7096 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R (R Z7628 u83 83) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z385,Z4454,Z385,Z385⟩,⟨(R u32 Z1532 32),Z6742,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R Z7214 u74 74) u82 82),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3680,Z7784,Z3680,Z3680⟩⟩,⟨⟨(R Z694 u13 13),Z4666,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1759 u97 97),(R Z6851 u118 118),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7331 u83 83),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3862⟩,⟨⟨(R u21 Z1105 21),Z4972,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2044 48),(R Z6962 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R Z7534 u82 82) u118 118),(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩,Z4094⟩⟩,⟨⟨⟨Z256,Z4327,Z256,Z256⟩,⟨(R Z1407 u83 83),(R Z6045 u82 82),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u48 Z2464 48),Z7125,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4503,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1574 32),(R Z6765 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2796,(R (R Z7244 u74 74) u119 119),Z2796,Z2796⟩,⟨Z3758,(R (R Z7827 u41 41) u119 119),Z3758,Z3758⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4707,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6874 u118 118) u119 119),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z3054,(R Z7363 u41 41),Z3054,Z3054⟩,Z3885⟩,⟨⟨Z1167,Z5158,Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R Z6997 u119 119),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3317,(R (R Z7558 u82 82) u118 118),Z3317,Z3317⟩,Z4130⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4363,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1432 32),(R (R Z6349 u82 82) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2550 113),(R (R Z7153 u41 41) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3559,Z7732,Z3559,Z3559⟩⟩,⟨⟨(R Z559 u67 67),Z4546,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1606 96),(R (R Z6799 u41 41) u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R Z7275 u41 41) u74 74),(R (R (R Z2892 u104 104) u118 118) u128 128),(R (R (R Z2892 u104 104) u118 118) u128 128)⟩,Z3800⟩,⟨⟨Z993,Z4740,Z993,Z993⟩,⟨(R u108 Z1853 108),(R Z6901 u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3109,(R Z7393 u119 119),Z3109,Z3109⟩,Z3998⟩,⟨⟨(R u32 Z1219 32),Z5225,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u108 Z2224 108),(R Z7029 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3351,(R Z7586 u83 83),Z3351,Z3351⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4250,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1305,Z5436,Z1305,Z1305⟩,⟨(R (R (R Z2317 u13 13) u37 37) u41 41),Z7066,(R (R (R Z2317 u13 13) u37 37) u41 41),(R (R (R Z2317 u13 13) u37 37) u41 41)⟩,⟨Z3424,(R (R Z7615 u41 41) u83 83),Z3424,Z3424⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4414,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u77 Z1502 77),(R Z6724 u41 41),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2674,(R Z7185 u74 74),Z2674,Z2674⟩,⟨Z3645,(R Z7763 u119 119),Z3645,Z3645⟩⟩,⟨⟨(R u77 Z654 77),Z4618,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6835 u119 119),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2988,(R Z7317 u82 82),Z2988,Z2988⟩,Z3847⟩,⟨⟨(R u21 Z1057 21),Z4808,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z6946 u82 82) u83 83),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3157,(R (R Z7518 u82 82) u119 119),Z3157,Z3157⟩,Z4062⟩⟩,⟨⟨⟨Z185,Z4299,Z185,Z185⟩,⟨Z1360,Z5506,Z1360,Z1360⟩,⟨(R u48 Z2402 48),(R Z7101 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R Z7632 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4463,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1546 96),Z6747,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2742,(R (R (R Z7220 u41 41) u74 74) u83 83),Z2742,Z2742⟩,⟨Z3708,(R Z7792 u119 119),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4675,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R Z1763 u97 97),Z6855,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z3035,Z7347,Z3035,Z3035⟩,Z3868⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5059,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2050 48),(R Z6968 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3234,(R Z7538 u82 82),Z3234,Z3234⟩,Z4102⟩⟩,⟨⟨⟨Z263,Z4335,Z263,Z263⟩,⟨(R Z1411 u83 83),(R Z6081 u118 118),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z7132 u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3506,(R (R Z7714 u41 41) u119 119),Z3506,Z3506⟩⟩,⟨⟨Z519,Z4511,Z519,Z519⟩,⟨(R u32 Z1578 32),Z6770,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2810 u51 51),(R (R Z7250 u41 41) u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3762,(R Z7832 u41 41),Z3762,Z3762⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4715,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z6882,Z1822,Z1822⟩,⟨(R Z3078 u44 44),Z7369,(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z3927⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5194,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u108 Z2176 108),(R Z7002 u41 41),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3321,(R (R Z7562 u82 82) u119 119),Z3321,Z3321⟩,Z4138⟩⟩,⟨⟨⟨Z308,Z4374,Z308,Z308⟩,⟨(R u96 Z1446 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2603 113),Z7161,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3613,(R Z7737 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z565,Z4558,Z565,Z565⟩,⟨(R u32 Z1627 32),(R Z6805 u82 82),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2928 113),(R Z7280 u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3816⟩,⟨⟨Z1008,Z4761,Z1008,Z1008⟩,⟨Z1860,(R Z6907 u74 74),Z1860,Z1860⟩,⟨(R Z3126 u57 57),Z7397,(R Z3126 u57 57),(R Z3126 u57 57)⟩,Z4010⟩,⟨⟨(R u96 Z1235 96),Z5237,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2231,(R (R Z7040 u74 74) u83 83),Z2231,Z2231⟩,⟨Z3378,(R Z7591 u83 83),Z3378,Z3378⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨Z159,Z4258,Z159,Z159⟩,⟨Z1312,Z5440,Z1312,Z1312⟩,⟨(R u101 (R u77 Z2339 77) 101),(R Z7086 u82 82),(R u101 (R u77 Z2339 77) 101),(R u101 (R u77 Z2339 77) 101)⟩,⟨Z3433,(R (R Z7619 u83 83) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z354,Z4422,Z354,Z354⟩,⟨(R Z1514 u85 85),(R Z6731 u74 74),(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2678,(R (R Z7205 u74 74) u82 82),Z2678,Z2678⟩,⟨Z3652,(R Z7776 u41 41),Z3652,Z3652⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4638,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R Z1733 u50 50),Z6839,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2996,(R Z7322 u83 83),Z2996,Z2996⟩,Z3852⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4906,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2002,(R Z6953 u82 82),Z2002,Z2002⟩,⟨Z3167,(R Z7522 u82 82),Z3167,Z3167⟩,Z4070⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4310,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1374,Z5800,Z1374,Z1374⟩,⟨(R u48 Z2406 48),(R Z7105 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R Z7693 u119 119),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z447 65),Z4478,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1556 96),(R Z6753 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2749,(R (R Z7224 u74 74) u83 83),Z2749,Z2749⟩,⟨Z3718,(R (R Z7819 u41 41) u119 119),Z3718,Z3718⟩⟩,⟨⟨(R Z748 u13 13),Z4683,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6866 u41 41),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3044,Z7353,Z3044,Z3044⟩,Z3874⟩,⟨⟨Z1148,Z5065,Z1148,Z1148⟩,⟨(R Z2131 u97 97),Z6983,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z7549 u41 41) u82 82),(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,Z4110⟩⟩,⟨⟨⟨Z284,Z4346,Z284,Z284⟩,⟨(R u32 Z1418 32),Z6129,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u113 Z2510 113),Z7136,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3517,(R Z7719 u119 119),Z3517,Z3517⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4523,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6775 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2843,(R (R Z7258 u41 41) u74 74),Z2843,Z2843⟩,⟨Z3767,Z7841,Z3767,Z3767⟩⟩,⟨⟨Z941,Z4723,Z941,Z941⟩,⟨(R Z1840 u44 44),Z6890,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3087,(R Z7380 u41 41),Z3087,Z3087⟩,Z3979⟩,⟨⟨(R u32 Z1203 32),Z5202,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2209,(R Z7016 u41 41),Z2209,Z2209⟩,⟨Z3325,(R Z7566 u82 82),Z3325,Z3325⟩,Z4155⟩⟩,⟨⟨⟨Z315,Z4383,Z315,Z315⟩,⟨(R u96 Z1456 96),(R Z6541 u41 41),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2645,(R Z7166 u118 118),Z2645,Z2645⟩,⟨Z3617,(R Z7748 u41 41),Z3617,Z3617⟩⟩,⟨⟨(R Z588 u44 44),Z4575,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1634 32),(R (R Z6811 u41 41) u83 83),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2936 113),(R (R Z7287 u74 74) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3821⟩,⟨⟨Z1035,Z4770,Z1035,Z1035⟩,⟨(R u101 Z1900 101),(R (R Z6912 u74 74) u118 118),(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z3132,(R (R (R Z7494 u41 41) u82 82) u83 83),Z3132,Z3132⟩,Z4022⟩,⟨⟨(R u96 Z1242 96),Z5258,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R Z7046 u41 41) u74 74),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨Z3386,(R Z7595 u83 83),Z3386,Z3386⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4230,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1254,Z5416,Z1254,Z1254⟩,⟨(R u112 (R u108 Z2281 108) 112),(R Z7052 u74 74),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3395,(R (R Z7601 u83 83) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R Z323 u3 3),Z4399,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u21 Z1471 21),(R Z6575 u41 41),(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7171,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3633,(R Z7753 u41 41),Z3633,Z3633⟩⟩,⟨⟨(R u108 Z611 108),Z4586,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 Z1643 96),(R Z6816 u83 83),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2959,(R Z7309 u82 82),Z2959,Z2959⟩,Z3826⟩,⟨⟨(R u21 Z1044 21),Z4777,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),Z6921,(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z3144,(R (R Z7499 u82 82) u83 83),Z3144,Z3144⟩,Z4043⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4274,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1337,Z5468,Z1337,Z1337⟩,⟨(R u48 Z2352 48),(R Z7092 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R (R Z7624 u83 83) u118 118),Z3451,Z3451⟩⟩,⟨⟨Z379,Z4438,Z379,Z379⟩,⟨(R u32 Z1523 32),Z6738,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u49 Z2686 49),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3660,(R Z7781 u41 41),Z3660,Z3660⟩⟩,⟨⟨Z689,Z4650,Z689,Z689⟩,⟨Z1751,Z6847,Z1751,Z1751⟩,⟨Z3009,(R (R Z7328 u83 83) u119 119),Z3009,Z3009⟩,Z3859⟩,⟨⟨(R u21 Z1100 21),Z4926,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2038 48),(R Z6958 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z7530 u82 82),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩,Z4082⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4319,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1380,Z6005,Z1380,Z1380⟩,⟨(R u48 Z2456 48),Z7122,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩,⟨⟨Z472,Z4498,Z472,Z472⟩,⟨(R u96 Z1561 96),(R (R Z6760 u74 74) u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2757 u50 50),(R (R Z7241 u41 41) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3739,(R (R Z7824 u41 41) u118 118),Z3739,Z3739⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4695,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6871,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z3050,Z7359,Z3050,Z3050⟩,Z3881⟩,⟨⟨(R u21 Z1161 21),Z5072,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2156,Z6990,Z2156,Z2156⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7555 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4122⟩⟩,⟨⟨⟨Z291,Z4358,Z291,Z291⟩,⟨(R u32 Z1426 32),(R (R Z6207 u41 41) u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u113 Z2517 113),Z7142,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3525,(R Z7728 u119 119),Z3525,Z3525⟩⟩,⟨⟨Z548,Z4538,Z548,Z548⟩,⟨(R u96 Z1603 96),(R Z6795 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R (R Z2887 u104 104) u118 118) u119 119) u128 128),(R (R Z7272 u41 41) u74 74),(R (R (R (R Z2887 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2887 u104 104) u118 118) u119 119) u128 128)⟩,⟨Z3793,Z7852,Z3793,Z3793⟩⟩,⟨⟨Z990,Z4734,Z990,Z990⟩,⟨Z1847,(R Z6896 u118 118),Z1847,Z1847⟩,⟨(R Z3100 u128 128),(R Z7389 u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z3991⟩,⟨⟨(R u32 Z1215 32),Z5217,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u108 Z2218 108),(R Z7021 u41 41),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3335,(R (R Z7583 u83 83) u118 118),Z3335,Z3335⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4239,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5433,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u108 Z2292 108),(R Z7061 u41 41),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨Z3417,(R (R Z7612 u41 41) u83 83),Z3417,Z3417⟩⟩,⟨⟨Z336,Z4407,Z336,Z336⟩,⟨(R u21 Z1484 21),(R Z6717 u82 82),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2671,(R Z7179 u74 74),Z2671,Z2671⟩,⟨Z3641,Z7758,Z3641,Z3641⟩⟩,⟨⟨(R u77 Z648 77),Z4607,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1649 96),(R Z6832 u41 41),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7314 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3831⟩,⟨⟨(R u21 Z1051 21),Z4802,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1946 u37 37),(R Z6928 u119 119),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z3154,(R (R Z7515 u41 41) u82 82),Z3154,Z3154⟩,Z4054⟩⟩,⟨⟨⟨Z181,Z4286,Z181,Z181⟩,⟨(R (R Z1357 u74 74) u82 82),Z5491,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R u48 Z2362 48),(R Z7097 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R (R Z7629 u83 83) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z391,Z4455,Z391,Z391⟩,⟨(R u32 Z1533 32),(R Z6743 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7216 u74 74) u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3684,Z7786,Z3684,Z3684⟩⟩,⟨⟨(R Z695 u13 13),Z4670,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1760 u97 97),(R Z6852 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7343,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3863⟩,⟨⟨Z1112,Z5055,Z1112,Z1112⟩,⟨(R u48 Z2045 48),(R (R Z6964 u41 41) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3211,(R (R Z7535 u82 82) u119 119),Z3211,Z3211⟩,Z4095⟩⟩,⟨⟨⟨Z257,Z4330,Z257,Z257⟩,⟨(R Z1408 u83 83),Z6065,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2469 48),Z7128,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4506,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1575 32),(R Z6766 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2797,(R Z7245 u74 74),Z2797,Z2797⟩,⟨Z3759,(R (R Z7828 u41 41) u119 119),Z3759,Z3759⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4710,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R Z6876 u118 118),Z1818,Z1818⟩,⟨(R Z3073 u44 44),Z7364,(R Z3073 u44 44),(R Z3073 u44 44)⟩,Z3886⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5163,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u108 Z2164 108),Z6998,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3318,(R (R Z7559 u82 82) u118 118),Z3318,Z3318⟩,Z4131⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4366,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1440 96),(R Z6365 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2551 113),(R (R Z7154 u41 41) u119 119),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3560,(R Z7734 u41 41),Z3560,Z3560⟩⟩,⟨⟨(R Z560 u67 67),Z4547,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1607 96),(R Z6800 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2921 113),(R (R Z7276 u41 41) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3810⟩,⟨⟨Z998,Z4751,Z998,Z998⟩,⟨Z1854,(R (R Z6903 u74 74) u82 82),Z1854,Z1854⟩,⟨Z3114,(R Z7394 u119 119),Z3114,Z3114⟩,Z3999⟩,⟨⟨(R u32 Z1221 32),Z5226,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u108 Z2225 108),(R Z7032 u119 119),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3352,(R Z7587 u83 83),Z3352,Z3352⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4251,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1306,Z5437,Z1306,Z1306⟩,⟨(R (R Z2318 u13 13) u41 41),(R (R Z7082 u82 82) u83 83),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3427,(R (R Z7616 u41 41) u83 83),Z3427,Z3427⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4415,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u77 Z1504 77),Z6725,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2675,(R Z7186 u74 74),Z2675,Z2675⟩,⟨Z3647,(R Z7764 u119 119),Z3647,Z3647⟩⟩,⟨⟨(R u77 Z656 77),Z4631,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6836,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2991,(R Z7318 u82 82),Z2991,Z2991⟩,Z3848⟩,⟨⟨(R u21 Z1058 21),Z4809,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z1977,(R Z6948 u82 82),Z1977,Z1977⟩,⟨Z3158,(R Z7519 u82 82),Z3158,Z3158⟩,Z4063⟩⟩,⟨⟨⟨Z186,Z4302,Z186,Z186⟩,⟨Z1369,Z5514,Z1369,Z1369⟩,⟨(R u48 Z2403 48),(R (R Z7102 u83 83) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,Z7688,Z3463,Z3463⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4466,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1547 96),(R Z6748 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2743,(R (R Z7221 u74 74) u83 83),Z2743,Z2743⟩,⟨Z3710,(R Z7793 u119 119),Z3710,Z3710⟩⟩,⟨⟨Z724,Z4678,Z724,Z724⟩,⟨Z1765,(R Z6863 u41 41),Z1765,Z1765⟩,⟨Z3038,(R Z7349 u119 119),Z3038,Z3038⟩,Z3869⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5062,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2110,(R Z6969 u83 83),Z2110,Z2110⟩,⟨Z3235,(R (R Z7546 u41 41) u82 82),Z3235,Z3235⟩,Z4103⟩⟩,⟨⟨⟨Z267,Z4338,Z267,Z267⟩,⟨(R Z1412 u83 83),Z6105,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u113 Z2506 113),(R Z7133 u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R Z7715 u41 41),Z3510,Z3510⟩⟩,⟨⟨Z522,Z4514,Z522,Z522⟩,⟨(R u32 Z1579 32),(R Z6772 u41 41),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2813 u51 51),(R (R Z7253 u74 74) u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3763,(R Z7834 u118 118),Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4718,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z6883,Z1828,Z1828⟩,⟨Z3080,(R Z7377 u41 41),Z3080,Z3080⟩,Z3971⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5197,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7004 u118 118),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3322,(R (R Z7563 u82 82) u119 119),Z3322,Z3322⟩,Z4142⟩⟩,⟨⟨⟨Z309,Z4375,Z309,Z309⟩,⟨(R u96 Z1450 96),(R Z6425 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2604 113),Z7162,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3614,Z7738,Z3614,Z3614⟩⟩,⟨⟨Z567,Z4562,Z567,Z567⟩,⟨(R u32 Z1629 32),(R Z6807 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2930 113),(R Z7281 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3817⟩,⟨⟨Z1014,Z4765,Z1014,Z1014⟩,⟨(R u108 Z1864 108),(R Z6908 u74 74),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3127 u57 57),(R (R Z7490 u82 82) u83 83),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4014⟩,⟨⟨(R u96 Z1236 96),Z5239,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2235,(R Z7042 u74 74),Z2235,Z2235⟩,⟨Z3382,(R (R Z7592 u83 83) u118 118),Z3382,Z3382⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨Z160,Z4259,Z160,Z160⟩,⟨Z1315,Z5441,Z1315,Z1315⟩,⟨(R u77 Z2340 77),(R (R Z7088 u41 41) u82 82),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3434,(R Z7620 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z365,Z4426,Z365,Z365⟩,⟨Z1519,Z6732,Z1519,Z1519⟩,⟨Z2679,(R (R Z7206 u74 74) u82 82),Z2679,Z2679⟩,⟨Z3653,(R (R Z7777 u41 41) u118 118),Z3653,Z3653⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4642,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6841 u41 41),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2997,(R Z7323 u83 83),Z2997,Z2997⟩,Z3853⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4921,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 Z2016 101),(R (R Z6954 u82 82) u118 118),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3181,(R (R Z7524 u41 41) u82 82),Z3181,Z3181⟩,Z4071⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4311,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1375,(R Z5973 u82 82),Z1375,Z1375⟩,⟨(R u48 Z2407 48),(R Z7106 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,Z7694,Z3488,Z3488⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4482,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u96 Z1557 96),(R Z6754 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2750,(R (R Z7225 u74 74) u83 83),Z2750,Z2750⟩,⟨Z3719,(R Z7820 u41 41),Z3719,Z3719⟩⟩,⟨⟨Z749,Z4686,Z749,Z749⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6867 u41 41),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z3046,(R Z7355 u41 41),Z3046,Z3046⟩,Z3875⟩,⟨⟨(R u21 Z1149 21),Z5066,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2133 u97 97),(R Z6985 u41 41),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7550 u41 41) u82 82),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4111⟩⟩,⟨⟨⟨Z285,Z4347,Z285,Z285⟩,⟨(R u32 Z1419 32),Z6133,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u113 Z2511 113),(R Z7138 u41 41),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,Z7720,Z3519,Z3519⟩⟩,⟨⟨(R Z537 u3 3),Z4526,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1599 96),Z6776,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2846,(R Z7259 u74 74),Z2846,Z2846⟩,⟨Z3769,(R (R Z7845 u118 118) u119 119),Z3769,Z3769⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4726,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1841,Z6891,Z1841,Z1841⟩,⟨(R u108 Z3088 108),(R Z7381 u41 41),(R u108 Z3088 108),(R u108 Z3088 108)⟩,Z3982⟩,⟨⟨(R u32 Z1206 32),Z5209,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2210 u41 41) u44 44),(R (R Z7017 u41 41) u118 118),(R (R Z2210 u41 41) u44 44),(R (R Z2210 u41 41) u44 44)⟩,⟨Z3326,(R Z7578 u83 83),Z3326,Z3326⟩,Z4158⟩⟩,⟨⟨⟨Z316,Z4386,Z316,Z316⟩,⟨(R u96 Z1457 96),(R Z6543 u41 41),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2646,(R Z7167 u119 119),Z2646,Z2646⟩,⟨Z3618,(R (R Z7749 u41 41) u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z590 u44 44),Z4578,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1637 32),(R Z6812 u83 83),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u113 Z2937 113),(R (R Z7288 u74 74) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3822⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4771,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u101 Z1905 101),(R Z6914 u74 74),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z3133,(R (R Z7495 u82 82) u83 83),Z3133,Z3133⟩,Z4023⟩,⟨⟨(R u96 Z1244 96),Z5259,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z7048 u74 74) u118 118),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3388,(R Z7596 u83 83),Z3388,Z3388⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1255,Z5418,Z1255,Z1255⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z7054 u82 82),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3397,(R Z7602 u83 83),Z3397,Z3397⟩⟩,⟨⟨(R Z326 u3 3),Z4402,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u21 Z1475 21),(R Z6585 u119 119),(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2659,(R (R Z7174 u74 74) u82 82),Z2659,Z2659⟩,⟨Z3635,(R Z7755 u119 119),Z3635,Z3635⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4587,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u96 Z1644 96),(R Z6817 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2962,(R Z7310 u82 82),Z2962,Z2962⟩,Z3828⟩,⟨⟨(R u21 Z1045 21),Z4779,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),Z6922,(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z3147,(R (R Z7500 u82 82) u83 83),Z3147,Z3147⟩,Z4046⟩⟩,⟨⟨⟨Z178,Z4275,Z178,Z178⟩,⟨Z1340,Z5469,Z1340,Z1340⟩,⟨(R u48 Z2359 48),(R Z7093 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,(R (R Z7625 u83 83) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z380,Z4442,Z380,Z380⟩,⟨(R u32 Z1530 32),Z6739,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z7212 u74 74) u82 82),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3672,(R Z7782 u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z692 u13 13),Z4658,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1753,(R Z6849 u41 41),Z1753,Z1753⟩,⟨Z3018,(R Z7329 u83 83),Z3018,Z3018⟩,Z3860⟩,⟨⟨(R u21 Z1101 21),Z4953,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2039 48),(R Z6960 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7532 u41 41) u82 82),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4086⟩⟩,⟨⟨⟨Z247,Z4322,Z247,Z247⟩,⟨Z1390,Z6029,Z1390,Z1390⟩,⟨(R u48 Z2460 48),(R Z7123 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3496,(R Z7700 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z475,Z4499,Z475,Z475⟩,⟨Z1572,(R Z6761 u74 74),Z1572,Z1572⟩,⟨(R Z2759 u50 50),(R Z7242 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3741,(R (R Z7825 u41 41) u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4699,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6872,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z3051,Z7360,Z3051,Z3051⟩,Z3883⟩,⟨⟨(R u21 Z1163 21),Z5089,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2157 u41 41) u44 44),(R Z6994 u41 41),(R (R Z2157 u41 41) u44 44),(R (R Z2157 u41 41) u44 44)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7556 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4123⟩⟩,⟨⟨⟨Z293,Z4359,Z293,Z293⟩,⟨(R u32 Z1430 32),(R Z6209 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u113 Z2519 113),Z7144,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3553,Z7730,Z3553,Z3553⟩⟩,⟨⟨Z550,Z4539,Z550,Z550⟩,⟨(R u96 Z1604 96),(R Z6796 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R (R Z7273 u41 41) u74 74) u118 118),(R (R (R Z2888 u118 118) u119 119) u128 128),(R (R (R Z2888 u118 118) u119 119) u128 128)⟩,Z3794⟩,⟨⟨Z991,Z4736,Z991,Z991⟩,⟨Z1848,(R Z6897 u119 119),Z1848,Z1848⟩,⟨Z3105,(R Z7390 u118 118),Z3105,Z3105⟩,Z3994⟩,⟨⟨(R u32 Z1216 32),Z5219,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u108 Z2219 108),(R Z7023 u119 119),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3337,(R (R Z7584 u83 83) u119 119),Z3337,Z3337⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4242,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5434,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2295,(R Z7064 u119 119),Z2295,Z2295⟩,⟨Z3418,(R (R (R Z7613 u41 41) u83 83) u118 118),Z3418,Z3418⟩⟩,⟨⟨Z346,Z4410,Z346,Z346⟩,⟨(R Z1489 u13 13),(R Z6718 u83 83),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2672,(R (R Z7181 u41 41) u74 74),Z2672,Z2672⟩,⟨Z3642,(R (R Z7759 u118 118) u119 119),Z3642,Z3642⟩⟩,⟨⟨(R u77 Z650 77),Z4614,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1652 96),Z6833,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2984,(R (R Z7315 u82 82) u118 118),Z2984,Z2984⟩,Z3832⟩,⟨⟨(R u21 Z1052 21),Z4803,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z1948 u37 37),Z6929,(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z3155,(R Z7516 u82 82),Z3155,Z3155⟩,Z4055⟩⟩,⟨⟨⟨Z182,Z4290,Z182,Z182⟩,⟨(R (R Z1358 u74 74) u82 82),Z5492,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R u48 Z2363 48),(R Z7098 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3458,(R Z7630 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4458,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1534 32),(R Z6744 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 (R u101 Z2724 101) 113),(R (R Z7217 u74 74) u83 83),(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3688,(R (R Z7787 u118 118) u119 119),Z3688,Z3688⟩⟩,⟨⟨Z697,Z4671,Z697,Z697⟩,⟨(R Z1761 u97 97),Z6853,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z3031,Z7344,Z3031,Z3031⟩,Z3864⟩,⟨⟨Z1114,Z5057,Z1114,Z1114⟩,⟨(R u48 Z2047 48),(R Z6965 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3222,(R Z7536 u82 82),Z3222,Z3222⟩,Z4098⟩⟩,⟨⟨⟨Z261,Z4331,Z261,Z261⟩,⟨Z1409,(R Z6073 u41 41),Z1409,Z1409⟩,⟨(R u48 (R Z2471 u44 44) 48),(R Z7130 u41 41),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,⟨Z3503,(R Z7712 u41 41),Z3503,Z3503⟩⟩,⟨⟨Z512,Z4507,Z512,Z512⟩,⟨(R u32 Z1576 32),Z6768,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2807,(R Z7246 u74 74),Z2807,Z2807⟩,⟨Z3760,(R (R Z7829 u41 41) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4711,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,(R Z6877 u118 118),Z1819,Z1819⟩,⟨(R Z3075 u44 44),(R Z7365 u118 118),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z3915⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5176,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u108 Z2165 108),Z6999,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3319,(R (R Z7560 u82 82) u118 118),Z3319,Z3319⟩,Z4134⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4367,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1444 96),(R (R Z6373 u41 41) u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2556 113),(R Z7155 u41 41),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,Z7735,Z3561,Z3561⟩⟩,⟨⟨(R Z562 u67 67),Z4550,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z6802 u82 82) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2924 113),(R (R Z7277 u41 41) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3813⟩,⟨⟨Z999,Z4752,Z999,Z999⟩,⟨(R u108 Z1858 108),(R (R Z6904 u74 74) u83 83),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z3115,Z7395,Z3115,Z3115⟩,Z4002⟩,⟨⟨(R u96 Z1229 96),Z5228,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2229,(R Z7037 u74 74),Z2229,Z2229⟩,⟨Z3372,(R Z7588 u83 83),Z3372,Z3372⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨Z141,Z4254,Z141,Z141⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R (R Z2319 u13 13) u37 37),(R Z7084 u82 82),(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3430,(R (R Z7617 u41 41) u83 83),Z3430,Z3430⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4418,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u77 Z1508 77),(R Z6726 u118 118),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2676,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2676,Z2676⟩,⟨Z3649,(R Z7765 u119 119),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z660 77),Z4634,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1712,Z6837,Z1712,Z1712⟩,⟨Z2993,(R Z7319 u82 82),Z2993,Z2993⟩,Z3849⟩,⟨⟨(R u21 Z1062 21),Z4810,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1996,(R Z6950 u82 82),Z1996,Z1996⟩,⟨Z3163,(R Z7520 u82 82),Z3163,Z3163⟩,Z4066⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4303,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1371,Z5636,Z1371,Z1371⟩,⟨(R u48 Z2404 48),(R (R Z7103 u83 83) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z7690 u41 41),Z3464,Z3464⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4470,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1548 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2744,(R (R (R Z7222 u74 74) u83 83) u118 118),Z2744,Z2744⟩,⟨Z3712,Z7795,Z3712,Z3712⟩⟩,⟨⟨(R Z745 u13 13),Z4679,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1770,(R (R Z6864 u41 41) u118 118),Z1770,Z1770⟩,⟨Z3042,Z7350,Z3042,Z3042⟩,Z3870⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5063,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2116,(R Z6970 u83 83),Z2116,Z2116⟩,⟨Z3236,(R (R (R Z7547 u41 41) u82 82) u118 118),Z3236,Z3236⟩,Z4106⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4339,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1413,(R Z6115 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2507 113),Z7134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3514,(R Z7716 u41 41),Z3514,Z3514⟩⟩,⟨⟨Z531,Z4518,Z531,Z531⟩,⟨(R u32 Z1580 32),Z6773,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2840,(R Z7254 u74 74),Z2840,Z2840⟩,⟨Z3764,(R Z7837 u119 119),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4719,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z6887 u82 82),Z1834,Z1834⟩,⟨(R u108 Z3081 108),(R (R Z7378 u41 41) u118 118),(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z3974⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5198,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2189,(R Z7005 u119 119),Z2189,Z2189⟩,⟨Z3323,(R Z7564 u82 82),Z3323,Z3323⟩,Z4150⟩⟩,⟨⟨⟨Z310,Z4378,Z310,Z310⟩,⟨(R u96 Z1451 96),(R (R Z6433 u83 83) u119 119),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2615 113),(R (R Z7163 u118 118) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3615,Z7739,Z3615,Z3615⟩⟩,⟨⟨Z568,Z4566,Z568,Z568⟩,⟨(R u32 Z1630 32),(R Z6808 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2933 113),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3818⟩,⟨⟨Z1015,Z4768,Z1015,Z1015⟩,⟨(R Z1867 u104 104),(R (R Z6910 u41 41) u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z3130 u57 57),(R (R Z7491 u82 82) u83 83),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4015⟩,⟨⟨(R u96 Z1238 96),Z5241,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2241 u111 111),(R Z7043 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3384,(R (R Z7593 u83 83) u119 119),Z3384,Z3384⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨Z161,Z4262,Z161,Z161⟩,⟨Z1316,Z5442,Z1316,Z1316⟩,⟨(R u101 (R u77 Z2341 77) 101),(R Z7089 u82 82),(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨Z3436,(R Z7621 u83 83),Z3436,Z3436⟩⟩,⟨⟨Z366,Z4430,Z366,Z366⟩,⟨(R u32 Z1520 32),(R Z6734 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2680,(R (R (R Z7208 u41 41) u74 74) u82 82),Z2680,Z2680⟩,⟨Z3654,(R (R Z7778 u41 41) u119 119),Z3654,Z3654⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4643,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6842,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2999,(R (R Z7325 u41 41) u83 83),Z2999,Z2999⟩,Z3854⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4922,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R Z6955 u82 82) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z3182,(R Z7525 u82 82),Z3182,Z3182⟩,Z4074⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4314,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1376,(R Z5977 u83 83),Z1376,Z1376⟩,⟨(R u48 Z2408 48),Z7118,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,Z7695,Z3489,Z3489⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4486,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1558 96),(R Z6755 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2754,(R (R Z7226 u74 74) u83 83),Z2754,Z2754⟩,⟨Z3733,(R Z7821 u41 41),Z3733,Z3733⟩⟩,⟨⟨(R u77 Z761 77),Z4687,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1796,(R Z6868 u41 41),Z1796,Z1796⟩,⟨Z3047,Z7356,Z3047,Z3047⟩,Z3878⟩,⟨⟨(R u21 Z1151 21),Z5067,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2134 u97 97),(R Z6987 u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z7551 u41 41) u82 82),(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,Z4114⟩⟩,⟨⟨⟨Z287,Z4351,Z287,Z287⟩,⟨(R u32 Z1420 32),(R Z6153 u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u113 Z2512 113),Z7139,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,Z7721,Z3521,Z3521⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4530,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1600 96),Z6777,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2864,(R (R Z7261 u74 74) u119 119),Z2864,Z2864⟩,⟨Z3771,(R Z7846 u118 118),Z3771,Z3771⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4727,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1843 u44 44),Z6892,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u108 Z3092 108),(R Z7382 u41 41),(R u108 Z3092 108),(R u108 Z3092 108)⟩,Z3986⟩,⟨⟨(R u32 Z1209 32),Z5212,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2212 u41 41) u44 44),(R (R Z7018 u41 41) u119 119),(R (R Z2212 u41 41) u44 44),(R (R Z2212 u41 41) u44 44)⟩,⟨Z3327,(R Z7579 u83 83),Z3327,Z3327⟩,Z4162⟩⟩,⟨⟨⟨Z320,Z4390,Z320,Z320⟩,⟨(R u96 Z1458 96),(R Z6553 u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2647,(R Z7168 u119 119),Z2647,Z2647⟩,⟨Z3619,(R (R Z7750 u41 41) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R Z591 u44 44),Z4579,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1638 32),(R (R Z6813 u83 83) u118 118),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2939 113),(R Z7290 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3823⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4773,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u101 Z1911 101),(R Z6915 u74 74),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z3134,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3134,Z3134⟩,Z4026⟩,⟨⟨(R u96 Z1245 96),Z5261,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z7049 u74 74) u119 119),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨Z3392,(R (R Z7598 u41 41) u83 83),Z3392,Z3392⟩,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4234,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5431,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 (R u108 Z2286 108) 112),Z7057,(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3399,(R Z7603 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨(R u21 Z1477 21),(R Z6629 u41 41),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2665,(R (R Z7175 u74 74) u83 83),Z2665,Z2665⟩,⟨Z3637,Z7756,Z3637,Z3637⟩⟩,⟨⟨(R u77 Z645 77),Z4598,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1645 96),Z6829,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2965,(R Z7311 u82 82),Z2965,Z2965⟩,Z3829⟩,⟨⟨(R u21 Z1046 21),Z4782,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1924,Z6923,Z1924,Z1924⟩,⟨Z3152,(R Z7512 u82 82),Z3152,Z3152⟩,Z4047⟩⟩,⟨⟨⟨Z179,Z4278,Z179,Z179⟩,⟨(R (R Z1354 u74 74) u82 82),Z5470,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R u48 Z2360 48),(R Z7094 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R (R Z7627 u83 83) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z382,Z4446,Z382,Z382⟩,⟨(R u32 Z1531 32),(R Z6741 u41 41),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u49 Z2692 49),(R (R Z7213 u74 74) u82 82),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3677,(R Z7783 u119 119),Z3677,Z3677⟩⟩,⟨⟨(R Z693 u13 13),Z4662,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1756,Z6850,Z1756,Z1756⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7330 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3861⟩,⟨⟨(R u21 Z1102 21),Z4959,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2041 48),(R Z6961 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7533 u82 82),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩,Z4090⟩⟩,⟨⟨⟨Z251,Z4326,Z251,Z251⟩,⟨Z1402,Z6039,Z1402,Z1402⟩,⟨(R u48 Z2463 48),(R Z7124 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3498,(R Z7701 u119 119),Z3498,Z3498⟩⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨(R u32 Z1573 32),(R Z6763 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2795,(R (R Z7243 u74 74) u118 118),Z2795,Z2795⟩,⟨Z3756,(R (R Z7826 u41 41) u118 118),Z3756,Z3756⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4703,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6873,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z3052,Z7361,Z3052,Z3052⟩,Z3884⟩,⟨⟨(R u21 Z1164 21),Z5101,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2159 u41 41) u44 44),(R Z6996 u118 118),(R (R Z2159 u41 41) u44 44),(R (R Z2159 u41 41) u44 44)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7557 u82 82) u118 118) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4126⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4362,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1431 32),Z6257,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z7152 u41 41),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3555,Z7731,Z3555,Z3555⟩⟩,⟨⟨Z557,Z4542,Z557,Z557⟩,⟨(R u96 Z1605 96),(R Z6797 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),(R (R (R Z7274 u41 41) u74 74) u119 119),(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128),(R (R (R (R Z2890 u104 104) u118 118) u119 119) u128 128)⟩,Z3799⟩,⟨⟨Z992,Z4737,Z992,Z992⟩,⟨(R u108 Z1852 108),Z6900,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3108,(R Z7392 u119 119),Z3108,Z3108⟩,Z3995⟩,⟨⟨(R u32 Z1218 32),Z5222,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u108 Z2223 108),Z7025,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3339,(R Z7585 u83 83),Z3339,Z3339⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,Z5435,Z1304,Z1304⟩,⟨(R (R Z2316 u37 37) u41 41),Z7065,(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,⟨Z3420,(R (R (R Z7614 u41 41) u83 83) u119 119),Z3420,Z3420⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4411,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u77 Z1498 77),Z6720,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2673,(R (R Z7184 u74 74) u119 119),Z2673,Z2673⟩,⟨Z3644,(R Z7762 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u77 Z651 77),Z4615,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6834 u118 118),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2985,(R (R Z7316 u82 82) u119 119),Z2985,Z2985⟩,Z3842⟩,⟨⟨(R u21 Z1056 21),Z4807,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u101 Z1957 101),Z6930,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z3156,(R (R Z7517 u82 82) u118 118),Z3156,Z3156⟩,Z4058⟩⟩,⟨⟨⟨Z184,Z4298,Z184,Z184⟩,⟨(R (R Z1359 u74 74) u82 82),Z5499,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2364 48),(R (R Z7100 u41 41) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7631 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4462,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1535 32),Z6745,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2738,(R (R Z7218 u74 74) u83 83),Z2738,Z2738⟩,⟨Z3707,(R Z7791 u119 119),Z3707,Z3707⟩⟩,⟨⟨(R u77 Z705 77),Z4674,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R Z1762 u97 97),Z6854,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z3032,(R Z7346 u41 41),Z3032,Z3032⟩,Z3866⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5058,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2048 48),(R (R Z6966 u83 83) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3223,(R Z7537 u82 82),Z3223,Z3223⟩,Z4099⟩⟩,⟨⟨⟨Z262,Z4334,Z262,Z262⟩,⟨(R Z1410 u83 83),(R Z6075 u41 41),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u49 Z2500 49),Z7131,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3505,(R (R Z7713 u41 41) u118 118),Z3505,Z3505⟩⟩,⟨⟨Z518,Z4510,Z518,Z518⟩,⟨(R u32 Z1577 32),Z6769,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2809 u51 51),(R Z7248 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3761,(R Z7831 u41 41),Z3761,Z3761⟩⟩,⟨⟨Z894,Z4714,Z894,Z894⟩,⟨Z1821,(R Z6878 u119 119),Z1821,Z1821⟩,⟨(R Z3077 u44 44),Z7368,(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z3919⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5193,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z2170,Z7000,Z2170,Z2170⟩,⟨Z3320,(R (R Z7561 u82 82) u119 119),Z3320,Z3320⟩,Z4135⟩⟩,⟨⟨⟨Z300,Z4370,Z300,Z300⟩,⟨(R u96 Z1445 96),(R Z6377 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z7157 u41 41),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3591,(R Z7736 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z564 u67 67),Z4551,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1624,(R Z6803 u82 82),Z1624,Z1624⟩,⟨(R u113 Z2927 113),(R (R Z7279 u74 74) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3814⟩,⟨⟨Z1005,Z4758,Z1005,Z1005⟩,⟨(R u108 Z1859 108),(R Z6906 u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3121,Z7396,Z3121,Z3121⟩,Z4006⟩,⟨⟨(R u96 Z1232 96),Z5236,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2230,(R (R Z7039 u74 74) u82 82),Z2230,Z2230⟩,⟨Z3375,(R (R Z7590 u41 41) u83 83),Z3375,Z3375⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨Z158,Z4255,Z158,Z158⟩,⟨Z1309,Z5439,Z1309,Z1309⟩,⟨(R u101 Z2338 101),(R Z7085 u82 82),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3432,(R (R Z7618 u83 83) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z353,Z4419,Z353,Z353⟩,⟨(R u77 Z1511 77),Z6729,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2677,(R (R Z7204 u74 74) u82 82),Z2677,Z2677⟩,⟨Z3651,Z7768,Z3651,Z3651⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4635,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1723,Z6838,Z1723,Z1723⟩,⟨Z2994,(R Z7321 u83 83),Z2994,Z2994⟩,Z3850⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4904,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1998 u37 37),(R (R Z6952 u41 41) u82 82),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z3166,(R Z7521 u82 82),Z3166,Z3166⟩,Z4067⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4306,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1372,Z5666,Z1372,Z1372⟩,⟨(R u48 Z2405 48),(R Z7104 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,Z7691,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1549 96),(R (R Z6751 u74 74) u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2748,(R (R (R Z7223 u74 74) u83 83) u119 119),Z2748,Z2748⟩,⟨Z3716,(R (R Z7818 u41 41) u118 118),Z3716,Z3716⟩⟩,⟨⟨(R Z747 u13 13),Z4682,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6865 u41 41) u119 119),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z3043,Z7351,Z3043,Z3043⟩,Z3873⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5064,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R Z2130 u97 97),Z6982,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3250,(R (R (R Z7548 u41 41) u82 82) u119 119),Z3250,Z3250⟩,Z4107⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4342,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1414 32),(R Z6119 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2508 113),Z7135,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3515,(R Z7718 u118 118),Z3515,Z3515⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4522,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1581 32),(R Z6774 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2841,(R Z7255 u74 74),Z2841,Z2841⟩,⟨Z3765,(R Z7838 u119 119),Z3765,Z3765⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4722,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1839 u44 44),(R Z6888 u83 83),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u108 Z3086 108),(R (R Z7379 u41 41) u119 119),(R u108 Z3086 108),(R u108 Z3086 108)⟩,Z3978⟩,⟨⟨Z1201,Z5200,Z1201,Z1201⟩,⟨Z2206,Z7008,Z2206,Z2206⟩,⟨Z3324,(R Z7565 u82 82),Z3324,Z3324⟩,Z4154⟩⟩,⟨⟨⟨Z314,Z4382,Z314,Z314⟩,⟨(R u96 Z1452 96),Z6509,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2628,(R Z7164 u118 118),Z2628,Z2628⟩,⟨Z3616,Z7740,Z3616,Z3616⟩⟩,⟨⟨Z586,Z4574,Z586,Z586⟩,⟨(R u32 Z1633 32),(R Z6809 u83 83),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2934 113),(R (R Z7284 u74 74) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3820⟩,⟨⟨Z1034,Z4769,Z1034,Z1034⟩,⟨(R u101 Z1899 101),(R Z6911 u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z3131 u57 57),(R (R Z7492 u82 82) u83 83),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4018⟩,⟨⟨(R u96 Z1241 96),Z5248,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7044 u74 74),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3385,(R Z7594 u83 83),Z3385,Z3385⟩,Z4202⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4266,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1317,Z5454,Z1317,Z1317⟩,⟨(R u48 Z2349 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3437,(R Z7622 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z377,Z4434,Z377,Z377⟩,⟨(R u32 Z1521 32),(R Z6735 u83 83),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2681,(R (R Z7209 u74 74) u82 82),Z2681,Z2681⟩,⟨Z3656,(R Z7779 u41 41),Z3656,Z3656⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4646,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6844 u119 119),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z3005,(R Z7326 u83 83),Z3005,Z3005⟩,Z3855⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4923,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2032 48),(R Z6956 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3184,(R (R Z7527 u82 82) u119 119),Z3184,Z3184⟩,Z4075⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4315,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1377,Z5987,Z1377,Z1377⟩,⟨(R u48 Z2409 48),Z7119,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,Z7696,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z452 65),Z4490,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1559 96),(R (R Z6757 u41 41) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2755 u50 50),(R Z7238 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3735,(R Z7822 u41 41),Z3735,Z3735⟩⟩,⟨⟨(R u77 Z762 77),Z4690,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1797,(R Z6869 u118 118),Z1797,Z1797⟩,⟨Z3048,(R Z7357 u118 118),Z3048,Z3048⟩,Z3879⟩,⟨⟨(R u21 Z1159 21),Z5069,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R Z2135 u97 97),(R Z6988 u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R Z7553 u82 82) u119 119),(R (R (R Z3262 u111 111) u119 119) u128 128),(R (R (R Z3262 u111 111) u119 119) u128 128)⟩,Z4118⟩⟩,⟨⟨⟨Z288,Z4354,Z288,Z288⟩,⟨(R u32 Z1424 32),(R Z6155 u119 119),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2514 113),(R Z7140 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3522,(R Z7724 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z541,Z4534,Z541,Z541⟩,⟨(R u96 Z1601 96),Z6778,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2865,(R Z7262 u74 74),Z2865,Z2865⟩,⟨Z3773,(R Z7848 u118 118),Z3773,Z3773⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4731,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u44 44),(R Z6894 u41 41),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u108 Z3094 108),Z7385,(R u108 Z3094 108),(R u108 Z3094 108)⟩,Z3987⟩,⟨⟨(R u32 Z1210 32),Z5213,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2214 u44 44),(R Z7019 u41 41),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3328,(R (R Z7581 u41 41) u83 83),Z3328,Z3328⟩,Z4166⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4394,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1463,Z6561,Z1463,Z1463⟩,⟨Z2648,(R Z7169 u119 119),Z2648,Z2648⟩,⟨Z3620,(R Z7751 u41 41),Z3620,Z3620⟩⟩,⟨⟨(R u108 Z600 108),Z4582,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u32 Z1639 32),(R (R Z6814 u83 83) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2946,(R Z7291 u74 74),Z2946,Z2946⟩,Z3824⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4774,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z6918 u82 82),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z3135,(R (R (R Z7497 u82 82) u83 83) u119 119),Z3135,Z3135⟩,Z4035⟩,⟨⟨(R u96 Z1247 96),Z5271,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R Z7050 u74 74),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨Z3393,(R Z7599 u83 83),Z3393,Z3393⟩,Z4222⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29923 ok29923)
