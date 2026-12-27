import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s36498 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3416479) (lf 738675003700232212) (lf 286731)) (node (lf 1318945) (lf 819754091852234787) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 9150566937645734903848) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 738678859641421846) (lf 778329) (lf 778329))) (node (node (lf 42334217674763) (lf 3457321) (lf 115458787917846) (lf 42334217674763)) (node (lf 128104447402121) (lf 7379454313390888255504) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328513094859710474) (lf 7896125297933001785398) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8855486620552901755048) (lf 1157560355305472038) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 3260771) (lf 7748524313849688014884) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 9150296715071022415900) (lf 11879653521) (lf 11879653521)) (node (lf 133605092909203) (lf 9298140910026889052236) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 8559928836122088685576) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738707979) (lf 819734300642795536) (lf 15570141288) (lf 50031738707979)) (node (lf 12819325083) (lf 8043591150937750011934) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 141296639574028) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 7748371178268217606156) (lf 13946306040904549089338) (lf 13946306040904549089338)))) (node (node (node (lf 10134610055) (lf 3326221) (lf 1098968476816801812) (lf 10134610055)) (node (lf 1315079681447600162) (lf 1144014369366392867) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1468220762757857351) (lf 9298077842039919706156) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 141297311383574) (lf 1777873) (lf 1777873))) (node (node (lf 112711552966797) (lf 3408193) (lf 738675006250450970) (lf 112711552966797)) (node (lf 1523886) (lf 8043699229632225706000) (lf 1523886) (lf 1523886)) (node (lf 13960323212) (lf 9371909859828724056118) (lf 13960323212) (lf 13960323212)) (node (lf 13429788193594314408012) (lf 2105452) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 30238650343447) (lf 3457393) (lf 108862791794726) (lf 30238650343447)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 1098999269854716114) (lf 9298140915524447191126) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923153974) (lf 90169080578056) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 981886983952629915) (lf 810731499300347928) (lf 9224317901636362715206) (lf 981886983952629915)) (node (lf 12685107381) (lf 9297996769550045495326) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 1157562552583929868) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 68727732019293) (lf 945832893065281548) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 92918464454791) (lf 3326231) (lf 16375513108) (lf 92918464454791)) (node (lf 10846928735012546469922) (lf 954876383787122766) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5973286983) (lf 8855401021365870575662) (lf 5973286983) (lf 5973286983)) (node (lf 15638241445) (lf 1157540563290570778) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448981879765196810) (lf 3293511) (lf 134150754304026) (lf 9961448981879765196810)) (node (lf 1360121175547961358) (lf 8043492068447412797464) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 999913480378695822) (lf 8043735281518988918842) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139653413453998) (lf 115459526115402) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 118209782145171) (lf 3473785) (lf 1044926379994988582) (lf 118209782145171)) (node (lf 855785096552431766) (lf 9297996768450533867548) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 135804250415303) (lf 9372081032898448162936) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 137448081276936) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572230797) (lf 954870333855924252) (lf 9003056058540317540434) (lf 121506572230797)) (node (lf 4228309023) (lf 9371927861033094037534) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 945833995731091470) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 9076491716680959082510) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 7379382255801213173892) (lf 3408159) (lf 135247849947156) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 1135039060579942512) (lf 31338833174565) (lf 31338833174565)) (node (lf 972891882211819656) (lf 8043735278220454035508) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129453998121) (lf 1157560355171254308) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9346855575561) (lf 3342675) (lf 9224480007033692536858) (lf 9346855575561)) (node (lf 3288719405) (lf 9371864807339775852568) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 9150503904843137646664) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 1157560359734657128) (lf 16846315731) (lf 16846315731))) (node (node (lf 119307280507017) (lf 3359103) (lf 127556637229126) (lf 119307280507017)) (node (lf 12416639129) (lf 9298239962830412316700) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 738678858701897736) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 747674506507747340) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86440483642843358226989070) (lf 954870334661230632) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516157) (lf 9297996775047603634216) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 91270269943828) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 945833992576909326) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 84667361607700) (lf 1597573)) (node (lf 270353) (lf 963877534721294388) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9298275998224501112872) (lf 2105521) (lf 2105521)) (node (lf 729169) (lf 10066599958) (lf 729169) (lf 729169))) (node (node (lf 42334217805837) (lf 3391789) (lf 135249997512726) (lf 42334217805837)) (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162635) (lf 9371864823832450269238) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255283307) (lf 13288874054) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161207443) (lf 3211625) (lf 1044925280483360804) (lf 14161207443)) (node (lf 1482805) (lf 7379454319987958022172) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 9372026965513663807564) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298276040563618513108) (lf 891787497707831304) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10404369013426501148682) (lf 927820693310300176) (lf 16375513196) (lf 10404369013426501148682)) (node (lf 1126004373065261210) (lf 7896026205547059920926) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072694859) (lf 1157509776025010188) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578660539) (lf 747674508923813900) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 13355901063) (lf 3375377) (lf 91264431472660) (lf 13355901063)) (node (lf 99517145063557) (lf 981894683016511560) (lf 99517145063557) (lf 99517145063557)) (node (lf 179226167328839) (lf 9298140892434703007788) (lf 179226167328839) (lf 179226167328839)) (node (lf 1712289) (lf 1125988427595989014) (lf 1712289) (lf 1712289))) (node (node (lf 918828892453732493) (lf 3522881) (lf 9224110711864247484442) (lf 918828892453732493)) (node (lf 59926403915789) (lf 9150548910053085855760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 9150666024534118629430) (lf 1695823) (lf 1695823)) (node (lf 17114734823) (lf 16778535034) (lf 17114734823) (lf 17114734823))) (node (node (lf 1252047977422454807) (lf 3178869) (lf 11140956198) (lf 1252047977422454807)) (node (lf 65425170161703) (lf 7527091322972686172188) (lf 65425170161703) (lf 65425170161703)) (node (lf 134155184283858) (lf 9372026971011221946454) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204444672215) (lf 9076536749378697986056) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 927825091356811288) (lf 1098987168515063878) (lf 15944730714125)) (node (lf 12685058221) (lf 9150485867354883948574) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331868826) (lf 1157507577135939598) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419804) (lf 5682272792713718054926) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110512261111943) (lf 3490073) (lf 127550328750100) (lf 110512261111943)) (node (lf 100617059377319) (lf 981901273039798307) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 9372026949020989390894) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1157559254988521498) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 3162443) (lf 8560181047596826542106) (lf 113809185431687)) (node (lf 1450159) (lf 7379508360984463310872) (lf 1450159) (lf 1450159)) (node (lf 5436465169) (lf 9298122885732774887482) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188991536) (lf 141303619682378) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 8560235097389424853030) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 7822338307344378200092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 17247862817) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 74774039052296) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8117414157133615939724) (lf 810734797835231262) (lf 1126034055449444460) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 7527046293573482151976) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 141296774512654) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893577273406) (lf 91268994875406) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 7379454317793767399556) (lf 3178789) (lf 693636813235109910) (lf 7379454317793767399556)) (node (lf 26940786647049) (lf 7379382255796850196496) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874766045320) (lf 8855419039062914973748) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361843598065704) (lf 11141390374) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 44533509398537) (lf 3539287) (lf 747687705345048612) (lf 44533509398537)) (node (lf 3288702993) (lf 6198817663272125448220) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 8855401035659521736776) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 141303619682412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972878685320454294) (lf 3473791) (lf 137452242026566) (lf 972878685320454294)) (node (lf 16711622837) (lf 6420223629252828135454) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 141296371580936) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979499) (lf 82472767504396) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 86441664369572614550765582) (lf 954870334929666092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 499769) (lf 7896107275837910876200) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 10805133332) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 9002956941965119864846) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 106662426886276) (lf 3293449) (lf 1098962979258581012) (lf 106662426886276)) (node (lf 1319057) (lf 1144021519816441908) (lf 1319057) (lf 1319057)) (node (lf 1728707) (lf 7822239236948668891180) (lf 1728707) (lf 1728707)) (node (lf 1827033) (lf 1157533965952270358) (lf 1827033) (lf 1827033))) (node (node (lf 86321394720901) (lf 3506479) (lf 1107967979624677398) (lf 86321394720901)) (node (lf 8560118009301034123428) (lf 9371765723749927010320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59929625469003) (lf 7896161326730020814902) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712141) (lf 1318986) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190542357) (lf 3195245) (lf 8560235096289913225252) (lf 46731190542357)) (node (lf 93091568025198314593222676) (lf 8043555121041219354652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 9150666037728258162766) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 675614715862499336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 102814874558611) (lf 981891930814890000) (lf 137455329034356) (lf 102814874558611)) (node (lf 4094124061) (lf 7379535385880762466334) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 891801246301208588) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501002938) (lf 108861046964236) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 22541666230281) (lf 3490065) (lf 1098969576328445972) (lf 22541666230281)) (node (lf 125906229436549) (lf 954875284275494988) (lf 125906229436549) (lf 125906229436549)) (node (lf 118211393151111) (lf 7896026214343152943150) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892581) (lf 1157516374034399258) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204107) (lf 3227973) (lf 8560036932408750424090) (lf 17043571204107)) (node (lf 11879686309) (lf 6862891440528599253016) (lf 11879686309) (lf 11879686309)) (node (lf 52232104501263) (lf 9372062982216054931510) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114652879) (lf 1157540566243360838) (lf 17114652879) (lf 17114652879))) (node (node (lf 100615582834835) (lf 3211639) (lf 891803990651093030) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 9371765730346996776988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003847) (lf 9298239996915272777818) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 747672312182259720) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069837) (lf 981891931351760920) (lf 1098993765584617546) (lf 51129237069837)) (node (lf 16980091053) (lf 9371864810638310735902) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 1157515273717448718) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 6051225688587089690638) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 92919001325701) (lf 3277083) (lf 137447141359636) (lf 92919001325701)) (node (lf 127004935774343) (lf 1135023667417153620) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 7896026217641687826484) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892551) (lf 17248321572) (lf 1892551) (lf 1892551))) (node (node (lf 113811198697607) (lf 3293515) (lf 1107970178647932954) (lf 113811198697607)) (node (lf 1433767) (lf 7896026202248525037592) (lf 1433767) (lf 1433767)) (node (lf 7583965257) (lf 9298140900131284402234) (lf 7583965257) (lf 7583965257)) (node (lf 16175145169) (lf 1157552661676752978) (lf 16175145169) (lf 16175145169))) (node (node (lf 7896026205551422750854) (lf 3309947) (lf 9224317884044176670758) (lf 7896026205551422750854)) (node (lf 8120639543) (lf 9371864809538799108124) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 725156514947497992) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 9002956938666584981512) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 34636696870935) (lf 918821190502735902) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325179) (lf 9371729708147047514152) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 1157560353694859278) (lf 14832738461) (lf 14832738461)) (node (lf 17114783935) (lf 108861181181966) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1812062219) (lf 3309861) (lf 91269531746326) (lf 1812062219)) (node (lf 89464347826477860678565896) (lf 6862891436130552741904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 58829979623499) (lf 8043618185729653817398) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388489) (lf 91270270238758) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82209907429036952849072136) (lf 3440993) (lf 11006459940) (lf 82209907429036952849072136)) (node (lf 7583703057) (lf 6862900449926877265948) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 9298276015816687157320) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 141304022384748) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 17044376608779) (lf 113262784528419) (lf 16375513162) (lf 17044376608779)) (node (lf 9150418326558640242840) (lf 6862963501421172195358) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384969) (lf 88519813726216) (lf 14564384969) (lf 14564384969)) (node (lf 68727732002875) (lf 84671790792716) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 122606218076303) (lf 810743593928343587) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564857) (lf 8855355982071061905448) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 141302814277652) (lf 14967070879) (lf 14967070879)) (node (lf 3227907) (lf 1125977980356362254) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 9597689991) (lf 3195149) (lf 11006148628) (lf 9597689991)) (node (lf 29140078370853) (lf 963877534855512118) (lf 29140078370853) (lf 29140078370853)) (node (lf 21743960136) (lf 8043618180232095678508) (lf 21743960136) (lf 21743960136)) (node (lf 1810649) (lf 1157540563022135318) (lf 1810649) (lf 1810649))) (node (node (lf 112711552868493) (lf 3424567) (lf 9224480004834669281302) (lf 112711552868493)) (node (lf 12483674284) (lf 8043681215233716191248) (lf 12483674284) (lf 12483674284)) (node (lf 7315628109) (lf 8043744286519220420662) (lf 7315628109) (lf 7315628109)) (node (lf 68727060930637) (lf 17248698450) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678521868309) (lf 3342701) (lf 9224317882944665042980) (lf 1243039678521868309)) (node (lf 134153036562613) (lf 7379481341585722294300) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327672045589) (lf 9150666041026793046100) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827109511223) (lf 7305604282303086018568) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073901723) (lf 1143993478645309456) (lf 1107994367903744070) (lf 120409073901723)) (node (lf 8389107765) (lf 7896044219945569435678) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 1157552656979132428) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 9396125708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188972293469110281) (lf 3293461) (lf 606228) (lf 1188972293469110281)) (node (lf 1026919682362613892) (lf 1117004865827602467) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466154191170060422) (lf 9371783754641110941742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 17248239642) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750411) (lf 3162439) (lf 10335371290) (lf 25840603750411)) (node (lf 12684992653) (lf 6198817661073102192664) (lf 12684992653) (lf 12684992653)) (node (lf 14027448463) (lf 8855355991966666555450) (lf 14027448463) (lf 14027448463)) (node (lf 139654084739278) (lf 1157559257941311558) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 118207768879239) (lf 3375481) (lf 9002902911963730853926) (lf 118207768879239)) (node (lf 105015642742935) (lf 7896044218846057807900) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907479) (lf 9372081016405773746266) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957968363702) (lf 127552476479496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663781805736280084) (lf 878288799225069596) (lf 1108013059601662026) (lf 85837127663781805736280084)) (node (lf 4228341807) (lf 9150548917749667250206) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 17248141326) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 7748326143371455447054) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110511187435657) (lf 3440925) (lf 1099005860212703252) (lf 110511187435657)) (node (lf 1035927981128999046) (lf 1117012567442522202) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128106595147913) (lf 8043618184630142189620) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1157552658589745188) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190414786694) (lf 3195219) (lf 9076843004048964386842) (lf 927837190414786694)) (node (lf 105015105872015) (lf 7527172385566955733016) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 9298276008120105762874) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1157560358258262098) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 9076897053841562697766) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 8855419025868775440412) (lf 8120639529) (lf 8120639529)) (node (lf 9076770979996205891734) (lf 88519813005320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238713) (lf 5682236762817187397644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431771) (lf 963877533244899358) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 141297310679060) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 9530343438) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1155085) (lf 3260711) (lf 747680008763654166) (lf 1155085)) (node (lf 128104447402149) (lf 6862900443329807499280) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081278475) (lf 7896107283534492270646) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789159081) (lf 1157552658723962918) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 3539297) (lf 134151425392676) (lf 97316510998665)) (node (lf 16174686383) (lf 7822131141761518780444) (lf 16174686383) (lf 16174686383)) (node (lf 133605092925651) (lf 9298113888429124780108) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 6124949611188743929864) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50029725442059) (lf 756683904920084496) (lf 14093746258) (lf 50029725442059)) (node (lf 1414197357230645274) (lf 8043564129339985739806) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 16711885013) (lf 1125988426656464904) (lf 16711885013) (lf 16711885013)) (node (lf 69827243499579) (lf 8559982881516640485388) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191075032088930599054) (lf 963865983540641827) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548473) (lf 9150512894450206359592) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 141303753916436) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 82468338319380) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 17314365450) (lf 3449251) (lf 747682203089190932) (lf 17314365450)) (node (lf 270367) (lf 878301994975412276) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9298140890235679752232) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 1157515274254319638) (lf 778321) (lf 778321))) (node (node (lf 24740957921293) (lf 3506473) (lf 127553416003606) (lf 24740957921293)) (node (lf 97318121808009) (lf 7379481334988652527632) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519691929477130) (lf 8043699250522946633782) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 9150634525732254580904) (lf 1125991177113255974) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7674638256168252850312) (lf 3309923) (lf 9002902910864219226148) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 9297870667660967264284) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 9371927886321861476428) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664461493) (lf 693629111150739464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10404224882845128286218) (lf 837748699420712976) (lf 134155988795496) (lf 10404224882845128286218)) (node (lf 16845889723) (lf 6863008537417445982238) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978131) (lf 725162012774154252) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204713140411) (lf 8560027917512914272268) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 11208351879) (lf 3162383) (lf 1107975676205760532) (lf 11208351879)) (node (lf 99517413531813) (lf 1144021519950659638) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 9371864818334892130348) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105561) (lf 1098966829831716886) (lf 2105561) (lf 2105561))) (node (node (lf 774704907479523460) (lf 3440961) (lf 7748371185964799000602) (lf 774704907479523460)) (node (lf 1417261) (lf 9298077826646756917264) (lf 1417261) (lf 1417261)) (node (lf 120960239378572) (lf 8855419040162426601526) (lf 120960239378572) (lf 120960239378572)) (node (lf 13429788193594314407980) (lf 17248977012) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 47830836387863) (lf 3482023) (lf 11140677670) (lf 47830836387863)) (node (lf 31339772698647) (lf 9371756723147742019612) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960776315090) (lf 9371927891819419615318) (lf 120960776315090) (lf 120960776315090)) (node (lf 1684412239320891446) (lf 7305649318299359805448) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 981886983818403986) (lf 878300893584719896) (lf 1044943972449714246) (lf 981886983818403986)) (node (lf 12685107373) (lf 9371783745845017919518) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 88520215658510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732019261) (lf 1044912086343827468) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 110510650499207) (lf 3408153) (lf 16509747220) (lf 110510650499207)) (node (lf 1324083581899038754) (lf 963883575726948387) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 7047028807) (lf 9150548926545760272430) (lf 7047028807) (lf 7047028807)) (node (lf 16443547813) (lf 1157552657918656538) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863934074890) (lf 3342663) (lf 135250265948186) (lf 9961593105863934074890)) (node (lf 11142112670088899641358) (lf 7379454317788934766616) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465229) (lf 8855392020763685584954) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 141301337702474) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 3506553) (lf 91266713468966) (lf 118208171532423)) (node (lf 1107989974287311014) (lf 9371783744745506291740) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441649815) (lf 88520216551438) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 891787497976676360) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 981891931620196380) (lf 1098993765584830546) (lf 121508719730843)) (node (lf 8523341879) (lf 9298239963929923944478) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1044923633766301710) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577470046) (lf 9224065669270903930894) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 7379454313395251101828) (lf 3440927) (lf 1108019656671526932) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 1144046259834699888) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747592) (lf 8855392017465150701620) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500509225) (lf 1125990077601628196) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 3424597) (lf 91270471270436) (lf 26939175854093)) (node (lf 3288719401) (lf 9298239960631389061144) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 9371864833728054919240) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 1126027460996972648) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007049) (lf 3383707) (lf 13288439878) (lf 119309428007049)) (node (lf 16711622839) (lf 9372026939125384740892) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 10805641224) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 9395404812) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664234464075638292494) (lf 981891932425502760) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516153) (lf 9371783751342576058408) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 141298384551956) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 1044913185855455246) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 945840589646282772) (lf 1204359)) (node (lf 1319071) (lf 981891933230809140) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9372062974519473537064) (lf 2105505) (lf 2105505)) (node (lf 1056857) (lf 10805755926) (lf 1056857) (lf 1056857))) (node (node (lf 9887797112474236461066) (lf 3457325) (lf 137449020801046) (lf 9887797112474236461066)) (node (lf 128104984289417) (lf 7822239221555506102288) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 7896134305132256542774) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 13288611910) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161240211) (lf 3309929) (lf 90167201841188) (lf 14161240211)) (node (lf 64324987297813) (lf 8043537106642709839900) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 9298276018015710412876) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 74771756908552) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 87421711769747) (lf 954842291477176336) (lf 16509747308) (lf 87421711769747)) (node (lf 1548349) (lf 8043600158137004769310) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 747686058225090572) (lf 50033349713947) (lf 50033349713947)) (node (lf 138005018534075) (lf 8560036924712169029644) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13356032135) (lf 3408145) (lf 945847186716147732) (lf 13356032135)) (node (lf 125905424130181) (lf 1117002666804314147) (lf 125905424130181) (lf 125905424130181)) (node (lf 118211393167559) (lf 9372026947921477763116) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 738678859909857306) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453707908) (lf 3547567) (lf 91269800181786) (lf 918828892453707908)) (node (lf 11068316686594672459788) (lf 9372026932528314974224) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 44535523139599) (lf 9298239977124063477814) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734799) (lf 17249026170) (lf 17114734799) (lf 17114734799))) (node (node (lf 1252047979033067543) (lf 3277173) (lf 134151559610406) (lf 1252047979033067543)) (node (lf 65424633159703) (lf 7822239228152575868956) (lf 65424633159703) (lf 65424633159703)) (node (lf 134155184308437) (lf 9298276023513268551766) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204444672183) (lf 91268592222216) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 954846689523687448) (lf 1107994367904022598) (lf 33537051025429)) (node (lf 12685058205) (lf 8043699237328807100446) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 725164211931660302) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 6051207674188580175886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 84122371432581) (lf 3522841) (lf 7248363540) (lf 84122371432581)) (node (lf 96218610196615) (lf 981901280086278228) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 9372062977818008420398) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1157562553523453978) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938927759) (lf 3195211) (lf 891797395863027738) (lf 96217938927759)) (node (lf 11879702695) (lf 9297969744653746339864) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 9371909862027747311674) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188794928) (lf 141303753916490) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7896026205551489900690) (lf 3219847) (lf 945847188461338662) (lf 7896026205551489900690)) (node (lf 1107989974220062870) (lf 7896125283639350624284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 118211661586583) (lf 141303753916449) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 1098953083654324232) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224588) (lf 878300893987373086) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325111) (lf 8043564134837543878696) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 1098966829294845966) (lf 16980353237) (lf 16980353237)) (node (lf 14093889002893308837950) (lf 747675608435441678) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 1006739467) (lf 3195173) (lf 90170020102166) (lf 1006739467)) (node (lf 57727112224777) (lf 7600743184681767469072) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 11141128230) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 82208726765350394861289480) (lf 3318163) (lf 9076545771971115532324) (lf 82208726765350394861289480)) (node (lf 7583703085) (lf 6346391615862070296604) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 135250735710316) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 14093533258) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 6862945487022662680606) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 945844441561317384) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979483) (lf 675616914885754892) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 87421577519247) (lf 981891932693938220) (lf 87421577519247) (lf 87421577519247)) (node (lf 466993) (lf 8043681228427855724584) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 115459526115348) (lf 14967070935) (lf 14967070935)) (node (lf 3187075) (lf 1044913186124136462) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 9463472261) (lf 3326217) (lf 1107970178647539732) (lf 9463472261)) (node (lf 303139) (lf 918834384642424867) (lf 303139) (lf 303139)) (node (lf 5704884297) (lf 7896026213243641315372) (lf 5704884297) (lf 5704884297)) (node (lf 1827025) (lf 88520752971798) (lf 1827025) (lf 1827025))) (node (node (lf 95117487743109) (lf 3391797) (lf 9002956946363166375958) (lf 95117487743109)) (node (lf 8560118009301034123400) (lf 8043618164838932889616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928551710733) (lf 8855392018564662329398) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 1056842) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801155093) (lf 3244397) (lf 945846088949710884) (lf 46732801155093)) (node (lf 134702591025317) (lf 9371720694350722990108) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852466261) (lf 9372026966613175435342) (lf 7852466261) (lf 7852466261)) (node (lf 9298276040562678857908) (lf 6051225685288554807304) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407060603027) (lf 1080943082922598416) (lf 137455463252086) (lf 120407060603027)) (node (lf 8389107771) (lf 7527109338470707314718) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 88520081883148) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663316666) (lf 9395847180) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 40133852274697) (lf 3522833) (lf 1107976775717404692) (lf 40133852274697)) (node (lf 810742502202318980) (lf 963882476215304227) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8486466157489772093634) (lf 9150404811357684154414) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990885) (lf 10335035418) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3260741) (lf 747682207786909722) (lf 25840603766799)) (node (lf 11879686285) (lf 7379400274593406222360) (lf 11879686285) (lf 11879686285)) (node (lf 12322848423588720623686) (lf 9372080996614564446262) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114652847) (lf 1157552660871446598) (lf 17114652847) (lf 17114652847))) (node (node (lf 118207768879251) (lf 3252619) (lf 7748524314949199642662) (lf 118207768879251)) (node (lf 101717107859607) (lf 7379535384781250838556) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 9372026973210245202010) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 108860778528776) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537050976269) (lf 1116976278524944408) (lf 1108000964973576266) (lf 33537050976269)) (node (lf 16980091037) (lf 8043708244528061857822) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 747686058359308302) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245789) (lf 84671925010446) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 110511187370117) (lf 3326235) (lf 1044950569250865172) (lf 110511187370117)) (node (lf 819750800968704134) (lf 981902379597906006) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912455614601) (lf 8043600170231632674868) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892519) (lf 90170758610980) (lf 1892519) (lf 1892519))) (node (node (lf 113811198828687) (lf 3342667) (lf 945840591391571994) (lf 113811198828687)) (node (lf 12819226767) (lf 9371765728147973521432) (lf 12819226767) (lf 12819226767)) (node (lf 5436416017) (lf 9371927876426256826426) (lf 5436416017) (lf 5436416017)) (node (lf 16175145137) (lf 115459526328402) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 3375485) (lf 9003056034351061729318) (lf 1253401)) (node (lf 3825639449) (lf 8043708243428550230044) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1157502079175065608) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 9076842994153359736840) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52228882915351) (lf 927828389891694622) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292335) (lf 7379508369780556333096) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 1125988427059118094) (lf 16980353181) (lf 16980353181)) (node (lf 140204310257855) (lf 9530064910) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 5033287691) (lf 3326245) (lf 7305658333195195957270) (lf 5033287691)) (node (lf 97318121824421) (lf 7379400270195359711248) (lf 97318121824421) (lf 97318121824421)) (node (lf 50032947060747) (lf 9297996782744185028662) (lf 50032947060747) (lf 50032947060747)) (node (lf 128108474212521) (lf 141298384846886) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849055752) (lf 3473761) (lf 115459727441956) (lf 82209907429036952849055752)) (node (lf 11879702701) (lf 7379409283991684235292) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 9372062992111659581512) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 1157562559563251828) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 32437673631771) (lf 684626310546522128) (lf 16509747274) (lf 32437673631771)) (node (lf 1531963) (lf 7527046288075924013086) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 141296371859464) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 7305604284502109274124) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014031999119) (lf 819750793317302307) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564849) (lf 9298077839840896450600) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 10805411860) (lf 14967038159) (lf 14967038159)) (node (lf 3252619) (lf 738672804676943892) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 10134560903) (lf 3244301) (lf 891802890870751252) (lf 10134560903)) (node (lf 10773132750418941878306) (lf 981891933365026870) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 21743960140) (lf 8043699245025388494892) (lf 21743960140) (lf 21743960140)) (node (lf 1810641) (lf 1044923634303172630) (lf 1810641) (lf 1810641))) (node (node (lf 95118293049477) (lf 3359035) (lf 6125057707475405668378) (lf 95118293049477)) (node (lf 12483674284) (lf 9150485859658302554128) (lf 12483674284) (lf 12483674284)) (node (lf 7315496973) (lf 8855401025763917086774) (lf 7315496973) (lf 7315496973)) (node (lf 68727060930605) (lf 15570575464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039680132481045) (lf 3285391) (lf 9076843009546522525732) (lf 1243039680132481045)) (node (lf 134152768102564) (lf 8043564128240474112028) (lf 134152768102564) (lf 134152768102564)) (node (lf 7852433429) (lf 9372026969911710318676) (lf 7852433429) (lf 7852433429)) (node (lf 66528440148023) (lf 693629114372014088) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073868947) (lf 702645107102547992) (lf 945864780647383110) (lf 120409073868947)) (node (lf 4094009373) (lf 8043618172535514284062) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 141296640294924) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732084845) (lf 134149814779916) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1188989886728896521) (lf 3326229) (lf 14093533204) (lf 1188989886728896521)) (node (lf 1026919682631049348) (lf 1135019264605519907) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466157489704943750) (lf 8855337970971087274030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 891801247240732698) (lf 1990851) (lf 1990851))) (node (node (lf 43432789794827) (lf 3211591) (lf 115459056353306) (lf 43432789794827)) (node (lf 846773498580074636) (lf 6862900447727854010392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14966972615) (lf 9298077849736501100602) (lf 14966972615) (lf 14966972615)) (node (lf 139654084739246) (lf 1157560357452955718) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 118209782161559) (lf 3408249) (lf 9076689888258703278118) (lf 118209782161559)) (node (lf 135802505322663) (lf 8043618171436002656284) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 9298276037806919712880) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968232630) (lf 9127690248) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 1126027458379579466) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 8855419026968287068190) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 891801246435426318) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 8559982882616152113166) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110512261177481) (lf 3473693) (lf 1108013059601661972) (lf 110512261177481)) (node (lf 1035927981531652230) (lf 1135026965952036954) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 7822338320538517733428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 90170758889508) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354318991) (lf 3227987) (lf 1098962979259252762) (lf 927837191354318991)) (node (lf 12819226791) (lf 7822320290746845429784) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 9372062984415078187066) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 1157562557281550418) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 3473789) (lf 9224480013630762303526) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061472918) (lf 141296371138568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 6124958620587021942796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696838159) (lf 981891931754414110) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 88521021014036) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 134149948997646) (lf 1056893) (lf 1056893)))) (node (node (node (lf 15944059559947) (lf 3309863) (lf 9076545764274534137878) (lf 15944059559947)) (node (lf 97318121824393) (lf 7379409277394614468624) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829979607051) (lf 8855337975369133785142) (lf 58829979607051) (lf 58829979607051)) (node (lf 136904835670185) (lf 91270270517286) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 3162467) (lf 135250937036836) (lf 114908697043081)) (node (lf 11879686313) (lf 7895918118056491204636) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 9371900864724097204300) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028021) (lf 76974940848136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738724379) (lf 774698303698001936) (lf 134154512400466) (lf 50031738724379)) (node (lf 12685107355) (lf 6715425577628246376478) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 725157614727577612) (lf 14564368537) (lf 14564368537)) (node (lf 67627146502203) (lf 693631315676971020) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8191210140627843104918) (lf 981891932828155950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548465) (lf 8855401018067335692328) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 137449758998548) (lf 14966972575) (lf 14966972575)) (node (lf 3318163) (lf 82470620020756) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 10334978068) (lf 1106053)) (node (lf 270365) (lf 918833285130780707) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9371927866530652176424) (lf 2105529) (lf 2105529)) (node (lf 761945) (lf 747686058896179222) (lf 761945) (lf 761945))) (node (node (lf 42333143965709) (lf 3522857) (lf 10067214358) (lf 42333143965709)) (node (lf 101716168319113) (lf 8043564121643404345360) (lf 101716168319113) (lf 101716168319113)) (node (lf 12175328519692063694858) (lf 9150503894947532996662) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9150666052579047833768) (lf 1157562554328760358) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7674638256168252833928) (lf 3342691) (lf 9076689887159191650340) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 9371657643955939688476) (lf 16174686353) (lf 16174686353)) (node (lf 8929188018558074372242) (lf 9150666036628746534988) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 747672307484491784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10404368998033204142090) (lf 900799095143424016) (lf 135255500439656) (lf 10404368998033204142090)) (node (lf 138001528610971) (lf 7379517371482252951582) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 1157507577001721868) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067032763) (lf 738667311950757900) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 11140382740) (lf 13355835527)) (node (lf 95119098552453) (lf 981891933633462330) (lf 95119098552453) (lf 95119098552453)) (node (lf 179225630408775) (lf 9150512896649229615148) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777825) (lf 1157559254720086038) (lf 1777825) (lf 1777825))) (node (node (lf 918820095555379332) (lf 3473729) (lf 738675008532152346) (lf 918820095555379332)) (node (lf 59926672416805) (lf 9371864802941729341456) (lf 59926672416805) (lf 59926672416805)) (node (lf 14765629580) (lf 9298140897932261146678) (lf 14765629580) (lf 14765629580)) (node (lf 13429734148749316948012) (lf 16510099574) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 47832447000599) (lf 3506545) (lf 115459861659686) (lf 47832447000599)) (node (lf 65424767508519) (lf 6863008536317934354460) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 9150666042126304673878) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537855774774) (lf 7748371176069194350600) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952621714) (lf 900803493189935128) (lf 9076843028238220197958) (lf 981886983952621714)) (node (lf 12685107357) (lf 7896107270340352737310) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967399051418) (lf 141296773791758) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 68727329366109) (lf 9076842996352382992396) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 92919001325703) (lf 3424537) (lf 16778215444) (lf 92919001325703)) (node (lf 1324087979945549858) (lf 981897974504865827) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 4899528713) (lf 9371909855430677545006) (lf 4899528713) (lf 4899528713)) (node (lf 134155989721252) (lf 88521021685786) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 9961593105864873598986) (lf 3490121) (lf 137449289236506) (lf 9961593105864873598986)) (node (lf 11879702695) (lf 7379472332187444281368) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 8043744288718243676218) (lf 5436465225) (lf 5436465225)) (node (lf 62129722695761) (lf 127554154201162) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 3539321) (lf 1107976775717699622) (lf 118209782210711)) (node (lf 1107989974287310998) (lf 8043681221830785957916) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415255) (lf 10805583892) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 9224263824355973709832) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 846764701413228684) (lf 1134992876326117404) (lf 1126015363751706706) (lf 846764701413228684)) (node (lf 4228243487) (lf 9372026940224896368670) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1157552657113350158) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893577470014) (lf 90169483231246) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 7379454317793297612932) (lf 3490079) (lf 1126035154961088532) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 1144052856904466556) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874296258696) (lf 9150539922645040398388) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1621361844068098120) (lf 1157562554194542628) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 44531361898509) (lf 3359063) (lf 7305658340891777351716) (lf 44531361898509)) (node (lf 3288719377) (lf 9372026936926361485336) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 8855365006862502707272) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 1157562558757945448) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 828750302635278472) (lf 3408255) (lf 134153707094086) (lf 828750302635278472)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 1157533965012746248) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 76970780164108) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 86441664369572614550798358) (lf 918828887084204067) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 7527172394363048755240) (lf 516145) (lf 516145)) (node (lf 8523604047) (lf 1318932) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 78072573935630) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1044919782924828692) (lf 1597575)) (node (lf 1319069) (lf 1116999922052169780) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9372080988917983051816) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 10067386390) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9887797121270329483274) (lf 3359023) (lf 1044917583901966358) (lf 9887797121270329483274)) (node (lf 128105521160329) (lf 7896026197850478526480) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315497035) (lf 8855364996966898057270) (lf 7315497035) (lf 7315497035)) (node (lf 8255266891) (lf 17248600134) (lf 8255266891) (lf 8255266891))) (node (node (lf 115459056910483) (lf 3342697) (lf 1107975676206071844) (lf 115459056910483)) (node (lf 11363716799950966136868) (lf 9371702679952213475356) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7852433491) (lf 9372062994310682837068) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618382004) (lf 1125974681820758024) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008792731) (lf 963849490866135056) (lf 16778215532) (lf 102815008792731)) (node (lf 4094124085) (lf 9150404802561591132190) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 10805673996) (lf 67626072694811) (lf 67626072694811)) (node (lf 1144052860663513306) (lf 747674511205515276) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 7305658333200028598407) (lf 3440913) (lf 1044926379994693652) (lf 7305658333200028598407)) (node (lf 99517413499013) (lf 1135017065582231587) (lf 99517413499013) (lf 99517413499013)) (node (lf 113812943986823) (lf 9372080991117006307372) (lf 113812943986823) (lf 113812943986823)) (node (lf 876579) (lf 1157515274522755098) (lf 876579) (lf 876579))) (node (node (lf 7527046286980976582788) (lf 3178821) (lf 747682205505208346) (lf 7527046286980976582788)) (node (lf 11068532865974057410572) (lf 9372080975723843518480) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 9372026953419035902006) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734767) (lf 141300532330566) (lf 17114734767) (lf 17114734767))) (node (node (lf 1252047979033116695) (lf 3309941) (lf 135251071254566) (lf 1252047979033116695)) (node (lf 11437260579666835849238) (lf 7896026204447548293148) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 7748380183268449107976) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 51129237069845) (lf 954870333587488792) (lf 9224471024023693590598) (lf 51129237069845)) (node (lf 16980091061) (lf 8855355976573503766558) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 1157509776159227918) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 82472901722126) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92918464454789) (lf 3195163) (lf 134148203823124) (lf 92918464454789)) (node (lf 127005338443943) (lf 1080980471888609364) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047028745) (lf 9372080992216517935150) (lf 7047028745) (lf 7047028745)) (node (lf 15638257831) (lf 747687708901818404) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198713999) (lf 3244363) (lf 1044919782925221914) (lf 113811198713999)) (node (lf 12819226791) (lf 7379517368183718068248) (lf 12819226791) (lf 12819226791)) (node (lf 7583965261) (lf 8855419042361449857082) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 137449758998602) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7896026202252887867526) (lf 3244411) (lf 9002956955159259398182) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8043699236229295472668) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 141304022384673) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 1107960283043282952) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1302559) (lf 878304192522305566) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 8855220874082240544808) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1157559254183215118) (lf 14832803997) (lf 14832803997)) (node (lf 17114816759) (lf 7748380186566983991310) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1812045835) (lf 3227941) (lf 738672807227195414) (lf 1812045835)) (node (lf 57727649128457) (lf 8043465042451602014224) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829174317131) (lf 9372080995515052818484) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108608430249) (lf 17248337958) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 9224119724561060380708) (lf 82209907356971112272592904)) (node (lf 3288670225) (lf 6420178592157042720796) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 8855419050058031251528) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 141303753916524) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 972878685320454280) (lf 3539327) (lf 15570108490) (lf 972878685320454280)) (node (lf 16711622825) (lf 7379454321087469649950) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 1157540562082611208) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979451) (lf 6051225687487578062860) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014032031895) (lf 1080958476085461027) (lf 105014032031895) (lf 105014032031895)) (node (lf 96718788214909369626001440) (lf 9298059825442386935848) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 141301337702420) (lf 14967070927) (lf 14967070927)) (node (lf 3195139) (lf 9076842997451894620174) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 11074084997) (lf 3490059) (lf 1125984577425457172) (lf 11074084997)) (node (lf 319523) (lf 927841584031383587) (lf 319523) (lf 319523)) (node (lf 178126521466952) (lf 9150404810258172526636) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105567) (lf 141297311105046) (lf 2105567) (lf 2105567))) (node (node (lf 95118293082253) (lf 3424565) (lf 9076743922658138800150) (lf 95118293082253)) (node (lf 8560118009301034107016) (lf 7822320286348798918672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7315529805) (lf 9298113876334496874550) (lf 7315529805) (lf 7315529805)) (node (lf 68726792478765) (lf 2105418) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 46732801187861) (lf 3260781) (lf 9002956954059747770404) (lf 46732801187861)) (node (lf 103366442524836) (lf 6715398554930970476572) (lf 103366442524836) (lf 103366442524836)) (node (lf 7852499029) (lf 9372062995410194464846) (lf 7852499029) (lf 7852499029)) (node (lf 2023543) (lf 6125012661583527231496) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 1116971880478433296) (lf 1044943972181033030) (lf 120409073885339)) (node (lf 4094074925) (lf 7600896314765679738910) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 945844441829752844) (lf 138003542139035) (lf 138003542139035)) (node (lf 1135045111048782010) (lf 115458116829196) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 40134926016521) (lf 3178773) (lf 1125991174495322132) (lf 40134926016521)) (node (lf 1026919682631073957) (lf 981896874993221667) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7896134315035445444742) (lf 8043618181331607306286) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876163) (lf 10805788698) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3293509) (lf 9224119719063502241818) (lf 43432789811215)) (node (lf 12684992677) (lf 7526974227183351070744) (lf 12684992677) (lf 12684992677)) (node (lf 12322848423588720590862) (lf 8043681238323460374586) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 15503843503) (lf 108862456561734) (lf 15503843503) (lf 15503843503))) (node (node (lf 100615985504407) (lf 3277175) (lf 8560181054193896308774) (lf 100615985504407)) (node (lf 135802102669479) (lf 7600896313666168111132) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003799) (lf 9298276025712291807322) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805189939383) (lf 9127411720) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237020685) (lf 1134990677302861848) (lf 1126015363751493706) (lf 51129237020685)) (node (lf 1564735) (lf 8043735266125826129950) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1157516373229092878) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609606975676) (lf 7305604285601620901902) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 110512261111941) (lf 3375389) (lf 115455969345556) (lf 110512261111941)) (node (lf 1035927981531660455) (lf 1080981565829988387) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906183) (lf 9297978767246163886132) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 945846092506480676) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206245908614) (lf 3359055) (lf 9002956948562189631514) (lf 783713206245908614)) (node (lf 1564847) (lf 7379535382582227583000) (lf 1564847) (lf 1564847)) (node (lf 7583965201) (lf 9298239979323086733370) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011328954544) (lf 141301337915474) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 13745439023113) (lf 3391869) (lf 9076843010646034153510) (lf 13745439023113)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 725157614459142152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456441) (lf 1107960283043561480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696870927) (lf 954870333990141982) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 7379517376979811090472) (lf 12819292319) (lf 12819292319)) (node (lf 9298154428528259072156) (lf 1157562552718147598) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099733975230) (lf 115458251046926) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 5033385995) (lf 3162407) (lf 747680006481952790) (lf 5033385995)) (node (lf 101716168335525) (lf 8043483056850111528976) (lf 101716168335525) (lf 101716168335525)) (node (lf 58829040082955) (lf 9371783759039157452854) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803273) (lf 1157540564095877158) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79724190736521) (lf 3490145) (lf 127554355527716) (lf 79724190736521)) (node (lf 11879702697) (lf 7526983236581629083676) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 9372081006510169096264) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 1157562559697469558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50029859676187) (lf 702640709056036880) (lf 16778215498) (lf 50029859676187)) (node (lf 67624059232283) (lf 8043555122140730982430) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 1157559253780561928) (lf 14564384921) (lf 14564384921)) (node (lf 69827243630683) (lf 693631313395269644) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 122606218043535) (lf 918829986595848227) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 9371864816135868874792) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 17247862804) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 747680004065902612) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 11208302727) (lf 3260685) (lf 90164919828500) (lf 11208302727)) (node (lf 1315075283132653602) (lf 1116992771199516707) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 1157552657650221078) (lf 2105565) (lf 2105565))) (node (node (lf 112710479093893) (lf 3350935) (lf 90170288537626) (lf 112710479093893)) (node (lf 1425580) (lf 9298059812248247402512) (lf 1425580) (lf 1425580)) (node (lf 14765654221) (lf 9150548930943806783542) (lf 14765654221) (lf 14765654221)) (node (lf 62129722466349) (lf 17248878696) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1243039680132513813) (lf 3408241) (lf 1107975676206350372) (lf 1243039680132513813)) (node (lf 134153036538020) (lf 6862999529118679597084) (lf 134153036538020) (lf 134153036538020)) (node (lf 102762974726248130400632852) (lf 9372081013107238862932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 8559982879317617229832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759250) (lf 711652306357305368) (lf 9002956972751445442630) (lf 837756402579759250)) (node (lf 8389107757) (lf 8855274911780210950174) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855771) (lf 1157559254048997388) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084829) (lf 135249326424076) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1188989886728962057) (lf 3211543) (lf 15570108436) (lf 1188989886728962057)) (node (lf 1368103) (lf 1144026463994478627) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9150485876150976970798) (lf 1646665) (lf 1646665)) (node (lf 133056343867586) (lf 88521021407258) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 43433863536651) (lf 3227975) (lf 127553684439066) (lf 43433863536651)) (node (lf 1433647) (lf 7379409281792660979736) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 9371864826031473524794) (lf 13893165199) (lf 13893165199)) (node (lf 131956832059566) (lf 1126008769299300422) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 100615985488019) (lf 3424633) (lf 9224263840848648126502) (lf 100615985488019)) (node (lf 135802505322647) (lf 8855274910680699322396) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 9372063014101892137072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 134149546344456) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736230924) (lf 918841536836894748) (lf 1108019656671526986) (lf 85837127663781805736230924)) (node (lf 8523341883) (lf 9150566932148176764958) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 88520216100878) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 693632415188598798) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261243017) (lf 3490077) (lf 1126027458379579412) (lf 110512261243017)) (node (lf 1384489) (lf 1117024662070427760) (lf 1384489) (lf 1384489)) (node (lf 128107668906121) (lf 9298077846437966217268) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 141298250907684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 927837191354310790) (lf 3277139) (lf 1107970178648211482) (lf 927837191354310790)) (node (lf 11745419407) (lf 7896107267041817853976) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 9372080998813587701818) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 141302814310504) (lf 16846348531) (lf 16846348531))) (node (node (lf 84628054252200188107194376) (lf 3506557) (lf 13288161350) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 9298140883638609985564) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 725162012505718792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360920) (lf 78074720927756) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52228882882575) (lf 1116979577059827742) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 90170758299668) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 135249460641806) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42332338626571) (lf 3326247) (lf 108861718052886) (lf 42332338626571)) (node (lf 101716168335497) (lf 7526983229984559317008) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519692063703115) (lf 9150485880549023481910) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9150666052579048063176) (lf 141298385125414) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114910844559497) (lf 3195235) (lf 137449960325156) (lf 114910844559497)) (node (lf 11879686289) (lf 8043492070646436053020) (lf 11879686289) (lf 11879686289)) (node (lf 133605361361107) (lf 9298122895628379537484) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 5682236760618164142088) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 50029859659787) (lf 783705503086960656) (lf 135254024044626) (lf 50029859659787)) (node (lf 16845873339) (lf 6862999530218191224862) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 1157503178955145228) (lf 14564270233) (lf 14564270233)) (node (lf 13946306041455445885018) (lf 9002704739286475030540) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 8191210140627843104910) (lf 1116988373152940067) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9150548923247225389096) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 725164212468531222) (lf 17114587295) (lf 17114587295)) (node (lf 3326211) (lf 1098960780235292692) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 891797393312530452) (lf 1204357)) (node (lf 270361) (lf 954870335466537012) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 9372026945722454507560) (lf 1450145) (lf 1450145)) (node (lf 761937) (lf 1157516373765963798) (lf 761937) (lf 761937))) (node (node (lf 42334217707533) (lf 3375405) (lf 134150485868566) (lf 42334217707533)) (node (lf 128105521160357) (lf 7379508356586416799760) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9298077847537477845046) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 13288128545) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403111059) (lf 3178857) (lf 945846087204814884) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 6862945485923151052828) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8929206032956583854226) (lf 9298239989218691383372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 134705544077493) (lf 9126969352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10404369013426366930954) (lf 918813493921341456) (lf 137454523727976) (lf 10404369013426366930954)) (node (lf 16845856923) (lf 7600878300367170224158) (lf 16845856923) (lf 16845856923)) (node (lf 67626341195803) (lf 725164211797442572) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578857147) (lf 91268860657676) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 11208417415) (lf 3244303) (lf 891803990382395412) (lf 11208417415)) (node (lf 125905692598437) (lf 918844280247222307) (lf 125905692598437) (lf 125905692598437)) (node (lf 179226167279687) (lf 8855419034664868462636) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105553) (lf 1157560354231730198) (lf 2105553) (lf 2105553))) (node (node (lf 918828891648401540) (lf 3506497) (lf 9002749782979330211866) (lf 918828891648401540)) (node (lf 59927477723173) (lf 8043708236831480463376) (lf 59927477723173) (lf 59927477723173)) (node (lf 120960239378572) (lf 9371927874227233570870) (lf 120960239378572) (lf 120960239378572)) (node (lf 13429788191944845393964) (lf 17248993398) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 47832447049751) (lf 3539313) (lf 127554489745446) (lf 47832447049751)) (node (lf 34638307581975) (lf 7379517370382741323804) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915848402) (lf 9298239994716249522262) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204444672243) (lf 8560027915313891016712) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1286173) (lf 918817891967852568) (lf 9224416980828165046342) (lf 1286173)) (node (lf 16980091067) (lf 8043681222930297585694) (lf 16980091067) (lf 16980091067)) (node (lf 1126020867820241050) (lf 725162012908371982) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329366077) (lf 9529622542) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110511187370119) (lf 3473689) (lf 1098987168514752532) (lf 110511187370119)) (node (lf 1324087980348203042) (lf 963886881576763476) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 57729796874311) (lf 9150666020136072118318) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 141297579819034) (lf 1908967) (lf 1908967))) (node (node (lf 96216999387271) (lf 3539273) (lf 7748524308352129875994) (lf 96216999387271)) (node (lf 11879702671) (lf 7379481339386699038744) (lf 11879702671) (lf 11879702671)) (node (lf 7583965263) (lf 8855401027962940342330) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 141302814277706) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 3162491) (lf 1125991174495617062) (lf 6715326495144419672198)) (node (lf 1107986675685179542) (lf 9371846795140289593372) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631495) (lf 17247584289) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393817) (lf 1044909887320571912) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 990895282853224602) (lf 783713199668355102) (lf 9224471030620763357266) (lf 990895282853224602)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 88520216379406) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 738668411462385678) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7379454317793767399558) (lf 3522847) (lf 84672461881366) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 5829855753602429288464) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 9298113875234985246772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621357445551554600) (lf 11140382753) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 26939175854089) (lf 3424599) (lf 747687703063347236) (lf 26939175854089)) (node (lf 7583703087) (lf 9372080980121890029592) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 9150512912042392404040) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 134151224066156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 972865490711134344) (lf 3441023) (lf 135253218738246) (lf 972865490711134344)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 88519813447688) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 76973061865484) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798350) (lf 927836086473162787) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1056831) (lf 7600959370658021179432) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 2105364) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 1125977980356083726) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 84669643309076) (lf 1597587)) (node (lf 1319065) (lf 1135014320561684532) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 17248206870) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121271134789642) (lf 3440943) (lf 1098960780235718678) (lf 9887797121271134789642)) (node (lf 6789194545579406164104) (lf 9150404794865009737744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5167996941) (lf 9150512902146787754038) (lf 5167996941) (lf 5167996941)) (node (lf 68727060930667) (lf 606241) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004497941) (lf 3178861) (lf 1125990074983989284) (lf 29139004497941)) (node (lf 11363716799950966136852) (lf 7527046286976412385308) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5704933397) (lf 9372081008709192351820) (lf 5704933397) (lf 5704933397)) (node (lf 9150688575524852891828) (lf 82472499068936) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194837147) (lf 981863889644052496) (lf 135256305746036) (lf 120407194837147)) (node (lf 4094124077) (lf 9371765731446508404766) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 17248124940) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052860663513274) (lf 9076545758776975998988) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1122313) (lf 3457297) (lf 91266713174036) (lf 1122313)) (node (lf 125906229502117) (lf 927853678659469347) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 7379508373079091216430) (lf 118210990497927) (lf 118210990497927)) (node (lf 23757406242) (lf 747686059164614682) (lf 23757406242) (lf 23757406242))) (node (node (lf 1171471) (lf 3195205) (lf 7748380193164053757978) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 5829873772398985314328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232104534031) (lf 9298276005921082507318) (lf 52232104534031) (lf 52232104534031)) (node (lf 16174932143) (lf 945864784204152902) (lf 16174932143) (lf 16174932143))) (node (node (lf 87421443301523) (lf 3342709) (lf 137450094542886) (lf 87421443301523)) (node (lf 11437512784544570728470) (lf 8043600157037493141532) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48934106587159) (lf 9150666044325327929434) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421687) (lf 8560036922513145774088) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 33537051025421) (lf 963877532842246168) (lf 9224480031222948347974) (lf 33537051025421)) (node (lf 12684992669) (lf 9298077834343338311710) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 738678859104550926) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672121417788) (lf 675618014397382670) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110510650499205) (lf 3244315) (lf 135247849668628) (lf 110510650499205)) (node (lf 127005875314855) (lf 1117009268907638868) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 7822239241346715402292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2023655) (lf 11007172644) (lf 2023655) (lf 2023655))) (node (node (lf 96217938911367) (lf 3260747) (lf 1098962979258974234) (lf 96217938911367)) (node (lf 11745419407) (lf 7600878297068635340824) (lf 11745419407) (lf 11745419407)) (node (lf 5436448785) (lf 9150566947541339553850) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 141304022384714) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7896026205551489900678) (lf 3277179) (lf 9076743931454231822374) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 8855355975473992138780) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068439) (lf 137449759055994) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955257345633878072) (lf 8560235080896750436360) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 17044242358287) (lf 900806791724818462) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 9297942731852075089960) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 1107974028549603342) (lf 16980353229) (lf 16980353229)) (node (lf 17114816735) (lf 8560036925811680657422) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 5033271307) (lf 3260709) (lf 9076536757075279380502) (lf 5033271307)) (node (lf 89464347826477860678582280) (lf 5829873768000938803216) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435877294091) (lf 7896044233139708969014) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803301) (lf 1157533967026012198) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907429036952849072140) (lf 3408225) (lf 108862657576996) (lf 82209907429036952849072140)) (node (lf 7583703081) (lf 6641539521041959993372) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 9372026963314640552008) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 137449758998636) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1269787) (lf 112163272884259) (lf 884810) (lf 1269787)) (node (lf 16711622809) (lf 8043537107742221467678) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157552656710696968) (lf 14564384981) (lf 14564384981)) (node (lf 68727732002907) (lf 6125012663782550487052) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 105014032031887) (lf 1135001672419213347) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564861) (lf 9371846801737359360040) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 127554154201108) (lf 17114587355) (lf 17114587355)) (node (lf 3219847) (lf 1098956382189486094) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 11074117765) (lf 3178765) (lf 747687700647411732) (lf 11074117765)) (node (lf 1351717) (lf 954870335600754742) (lf 1351717) (lf 1351717)) (node (lf 21743894600) (lf 9371765739143089799212) (lf 21743894600) (lf 21743894600)) (node (lf 1826977) (lf 945838393777602582) (lf 1826977) (lf 1826977))) (node (node (lf 112710479126669) (lf 3359031) (lf 1125982378402873366) (lf 112710479126669)) (node (lf 12550791341) (lf 7896107262643771342864) (lf 12550791341) (lf 12550791341)) (node (lf 59928820162573) (lf 9371900852629469298742) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 14094180434) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1243022086335823893) (lf 3309933) (lf 9076743930354720194596) (lf 1243022086335823893)) (node (lf 1098981675520925860) (lf 6862972507520915324956) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241820693) (lf 9372081009808703979598) (lf 6241820693) (lf 6241820693)) (node (lf 69827109511255) (lf 84671522357256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008776339) (lf 1134986279256350736) (lf 1098987168514785350) (lf 102815008776339)) (node (lf 4094074909) (lf 7822257243650597011486) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1157540562351046668) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052310303523002) (lf 127552744914956) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 40134926082057) (lf 3277077) (lf 13288128532) (lf 40134926082057)) (node (lf 1026915284316102788) (lf 1080976068271767587) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8486430125394151096454) (lf 9297996778346138517550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 10335821850) (lf 1990887) (lf 1990887))) (node (node (lf 43433863553039) (lf 3342661) (lf 108861986488346) (lf 43433863553039)) (node (lf 11611185293) (lf 8043483061248158040088) (lf 11611185293) (lf 11611185293)) (node (lf 14027448519) (lf 8043699252721969889338) (lf 14027448519) (lf 14027448519)) (node (lf 17114456239) (lf 141300532609094) (lf 17114456239) (lf 17114456239))) (node (node (lf 118208171548823) (lf 3309943) (lf 891803992932794406) (lf 118208171548823)) (node (lf 135802102669463) (lf 7822257242551085383708) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427317907527) (lf 9372063002007264231514) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968363734) (lf 115457848393736) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127537679366701088780) (lf 711654505380560924) (lf 1099005860212703306) (lf 85837127537679366701088780)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 10805690382) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 693632412906897422) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 92919001391241) (lf 3391773) (lf 1098993765584617492) (lf 92919001391241)) (node (lf 1035923583082487942) (lf 1144031961552699427) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125705) (lf 9371765743541136310324) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 1044925284308811812) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394321764486) (lf 3162451) (lf 1044919783193903130) (lf 927828394321764486)) (node (lf 1433743) (lf 8043618169236979400728) (lf 1433743) (lf 1433743)) (node (lf 14027448525) (lf 9372026955618059157562) (lf 14027448525) (lf 14027448525)) (node (lf 16577896691) (lf 1157559258746617938) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 3416479) (lf 1125991174495895590) (lf 31337759301641)) (node (lf 3825541145) (lf 8043744272225569259548) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 1157503178686709768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 9076897037348888281096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 52228882915343) (lf 963857187447529502) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 88520752545812) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 127552879132686) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9814001127880497659915) (lf 3211559) (lf 7748380190965030502422) (lf 9814001127880497659915)) (node (lf 92919941079177) (lf 9371648630159615164432) (lf 92919941079177) (lf 92919941079177)) (node (lf 58829979639883) (lf 7600959378354602573878) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803241) (lf 1044926383820439590) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015049) (lf 3514795) (lf 11006738468) (lf 97316511015049)) (node (lf 11879702673) (lf 7600770212876601507868) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 9150539935839179931724) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 6051162634893771505672) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 32437539397643) (lf 711647908310794256) (lf 127557442535506) (lf 32437539397643)) (node (lf 67624193450011) (lf 6862972508620426952734) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 1157560353292206088) (lf 14564368585) (lf 14564368585)) (node (lf 69827243630651) (lf 7748326142271943819276) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 7010483411371519295630) (lf 927837185984806947) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105535) (lf 8855364989270316662824) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 141303619682324) (lf 14967038111) (lf 14967038111)) (node (lf 3285391) (lf 10066509844) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 13355786375) (lf 3293453) (lf 1044925280483049492) (lf 13355786375)) (node (lf 1315079681179164706) (lf 1135007169977434147) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 47834058006599) (lf 9150503889449974857772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 88520753250326) (lf 1810593) (lf 1810593))) (node (node (lf 112711552835717) (lf 3375425) (lf 7305649328194964455450) (lf 112711552835717)) (node (lf 1523884) (lf 9371846788543219826704) (lf 1523884) (lf 1523884)) (node (lf 120960239378572) (lf 9298122883533751631926) (lf 120960239378572) (lf 120960239378572)) (node (lf 68726792233005) (lf 1319020) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 3441009) (lf 1125990074984267812) (lf 1237015)) (node (lf 1098981675520925860) (lf 8043591149838238384156) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 8855419057754612645974) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537923154006) (lf 693629116653715464) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 981871590655615122) (lf 783709901133471768) (lf 9076743949046417866822) (lf 981871590655615122)) (node (lf 8389107741) (lf 9150422816960100646942) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051474) (lf 1107974028415385612) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732084797) (lf 137448349712396) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 84122371432583) (lf 3277079) (lf 884756) (lf 84122371432583)) (node (lf 30239724216359) (lf 1144026468625399884) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 8043708253324154880046) (lf 5436416071) (lf 5436416071)) (node (lf 16443580645) (lf 141297579540506) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3260743) (lf 10335649818) (lf 43433863667727)) (node (lf 1360121175547961382) (lf 7526983234382605828120) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14966972559) (lf 8043708259921224646714) (lf 14966972559) (lf 14966972559)) (node (lf 139654084542638) (lf 1157562556476244038) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 118208171532435) (lf 3449251) (lf 945847186716442662) (lf 118208171532435)) (node (lf 135801968320663) (lf 9150422815860589019164) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 9372081028500401651824) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957162926262) (lf 135249057988616) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 103914386186381) (lf 927827290380066844) (lf 1044950569519480914) (lf 103914386186381)) (node (lf 4228309039) (lf 9298140884738121613342) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 945844441963970574) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728991) (lf 9002704740385986658318) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 6198790635083801870468) (lf 3359007) (lf 134148204101652) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 1135039055815114787) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874766045382) (lf 9371864822732938641460) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642281) (lf 1157559255659610148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187857) (lf 3293523) (lf 1125984577426128922) (lf 1187857)) (node (lf 12819226767) (lf 9298059816646293913624) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 7600977402648716738632) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 1157559260223012968) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 3539325) (lf 115462009143366) (lf 101715094462601)) (node (lf 12416639145) (lf 9371927859933582409756) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 725164211529007112) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 639588117866725388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52231030431767) (lf 1134993975837745182) (lf 52231030431767) (lf 52231030431767)) (node (lf 9371806279240076607646) (lf 8043618178033072422952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376054863) (lf 141298250317844) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 137448483930126) (lf 1056881) (lf 1056881)))) (node (node (node (lf 24740957888523) (lf 3424553) (lf 10066935830) (lf 24740957888523)) (node (lf 128105521160359) (lf 8043492064049366286352) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175256455500821782538) (lf 9371846809433940754486) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9150666052579048063144) (lf 1157559255793827878) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6493974569610265067656) (lf 3228003) (lf 891802891139465252) (lf 6493974569610265067656)) (node (lf 16174686381) (lf 8855148809891132719132) (lf 16174686381) (lf 16174686381)) (node (lf 120410819158163) (lf 8855419052257054507084) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641074869) (lf 78074452492296) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738740763) (lf 810727101253836816) (lf 137453047332946) (lf 50031738740763)) (node (lf 138001394393243) (lf 7379508364282998194206) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711884953) (lf 88520081440780) (lf 16711884953) (lf 16711884953)) (node (lf 13946306041455445884986) (lf 90169349013516) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 8191210140627843072142) (lf 1135002771930857507) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 8855419032465845207080) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 1157509776696098838) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 1107967979624251412) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x325c37285650e9d4b9e3f087e5196235cc9748edd08b23adc21e850b25ce1584976c42708324bae8f888b8a5d30d641ad8bdd00ba2b4a973cd730fc21f9c65692e30d92247c401893d0fca32c43eb86230c3a1d3c972c6e30a551b263f087e7195a1f5c36452e385de0bc45ee805b15214b86311840b080a05b296dc16f0fc21f9465887e7195a1f8c65987d70c4e188c30e840b07fe14ac0e386e316621d3c96d81a9127a1a6c34c8803182e322441684a701322a4496fc2f125bb13540794ec38b1e3b0a96dc39f0b7e1d3c3d892d992764b5e4ab8954a5ab05b456952d38c4e102c20480990209086e72c87ff04354b3e43888b591d622d2439d2cf18ad1ffe43987ff08354b463738ea2a59f088c18f52cd9012212a965c50f1bed4b2611183149bf337e43a28df0a58f493c49d52c5882e22b631788ad2587252447d52c18c46102c2028169003605b295fc61d08160ffc0e552bd87fe0fdc3f783889c731b8471c52bb80e612023fac00311ba246c3fa52b98c9e1ae295bc7e70fc61f8435c86370f1d4ad6328843aa56707ac0cf4bc98cbe2f22958c6270c46004c234480d92922032123d215048d38e63f187e10f1a16743f7487d90fa38e421352af8a9610ea956c10b00214aae1858220a5530bec111828ea54f1f742b085d70c1910ee207843aa54b1f8435d4c758e361c5c5988c7502f6329a951c3f70c2a07f20c8c19100214a8610681c6a53b183494e87c6a53f1834929929da4fa23b21d5c3ab041a064c0e3529b8822155294cc20d074a0f2c20652978db218f294ac5770a491b563f384e50da94a4e125828ea5231f9c36a4ddf9bbe3774206528f91420fb2946c28f052a193412d527fa4fe0fb2945c6d70e711cfe207842d00211cee39d86370e7d4a2636e8736a50f202447c528584920d02941c80312794a06306885712ae23ba47ac80711ea1832016c42d005949fe44f927d92c6258241ec94b107949ee88c858b221d49e64ab8892a4ef0a4c0158466a4eb0fb444989571141213e499884ea4e713ac08652718cf61d92731ce631cca1032937c20f24c2188c206526d837a0c4442c8895927e2252935c6dd0c7949a6111926787520c5a932c64d0c79378e1d482fb08190596107816483ef082c0fb4de19bc2378c20652638b9e1eea916d22d10794986107816aa4bf082c1e781f690ef48b443b525d919a236a92dc6510c7949661cf9250a4af193c31e52558f9a193c3a04433881e10ca929c7d90f9549463ed85bf07da06f4450924f92ae215a926c7df0d9a0fb449089231149492e4ab891c929b24cc4a65249856e028a923c6430c7923964b188e491ab258c46a490f9292243a47ed215048521e647e862e907f21e43bdc91b107d1dde313861d003600443bac013094d1dc6313840b08120264080476f8fc61f843b787710eee1dec69c476f8fc61f843ba8cd30ede33723bac7750ed23342460c8eb118149169038874a4571f9c3f2922a8fff1ffc45b52438ffe21f2920c87d085238e63ff88c28fdf08f43f187e10c3a18543f786dd0c9e1e3490885a08fdf08f43f387e30fc2187430a840b080a0fdc1a187ef0c6218cc35c86bb0f1a1e3c25482bd0b020dcc16b81fd1c7236e403885a1247e383c426c1cf0312031442688259296209291fc6270c2a04242608e618a9600a40a84d7784ba099c1328d771cc2005411b523d842a477a91dc243118223ac43d52378fea000a612c7e70fca19843318ca88fdf1f8c3f0861d0c2a38e461286d90f1a160466f85a11d2a104403a863d0ca2191c3f78e9c99bf1f843f386b90d7e194432382d719be36e2915c6610cc6349266fcea11d3a3a3431386230c3a3a54256845f093a110c2468cde984b3a9c71c82150fce1f943f187e11d4648ac74c84110dc21e343c785811d2a01d431e86510c8e3a3474e87450fde1afc14b82d71b723a842569201184a1a7468847ef9d1a3a54254923711961fbc45d8443084948e60848010a46f12143458ea0a45748ac275861d0c2a168291ac69b1d4148ce2988429246313d4917c8bb245b252c46c522b9c7208543f387e30fc21e3431b86b90d7612a416b8db91d4201c49128e950d16475a466c933119948a6036922788361fae45687eb0fd31fa400152259d2a162c71c52238ffe21ca910d1f111ad487e20283ff063147a600191e9044120d64a48834a43b01b40d48186a437006c00848df91d6237a90cc62f09e6240490bc91b11b948563178877129623f2909c265048948463f287e1080a0fdc39b87390a9a0d02907c1131bed4836311861d0a55482e0d4811ca41324043175207929221a2902c3150e15480e10a87f2902f252440b52018d161fca8e8d1d111991fc649987f0a3ff010c08151fd81ea006406c4c4b8e3a312a68ac71b1a29475e8eb848491a323ac46851fb891a120a8fcc02500211fce24188cd0fe647de3f88002a3af475c46651f5a3b2232a8f9c8c923e3252445651ef8fca1f842a48736a3bb477443b47fb8c5e240c3fcc7fb0ff2000a8f6c021002147ae00191e990d225243f451e780ea0aa424991e58352023a8f1c0190021478621491df917647763f787ed8fda000a8edc8fd23b3252c45d51d78fe623fe47f862ea3ab152c28451d38d3a1a7c69851d1926623fa8e7c94b10ed47363f387e105a21aea8e5c215048d) (ReplayFast.packedGroup 6 0x1fdc00b8079042e1f943f08d0d0fc6343c311840b080a328455285ff16a202ac2df839f0446317c1aa8887021e2f72443c20524d917fe31384090816040c05787f700f2085c3f087e31a1e1f9c68487d70c46187420283ff012a308c175869b073a35246b982af110e222c405880510be256c0b68df5038e1ec4570815502de17fc71081e303d62ec2650c0df0fee005c65047f7842e1f943f08d0d0fc6343c3f38d090c4e188c30e840b081210141ff87f70cb6197432f8ce317ea33ec5528d65041232c41118c5f0732072c5a8927908ce0a4c32c91cca4f30d54017805d15c215b4087815d062249e442152778c4e188c2048405009249da8e8c02b052532c63f087e51a1a1f9c68487f70cba338c32f8bf519f62a943f18d0f0c3a102c1ff8c230d36366c0418cb09acb1f843f28d0d0fce34243fb865d19c6197c5fa8cfb154a1f8c687861d08160ffc3738c5f044608a461180ad196133ee313840b0812016c0824cb183962d42656c3870fdd1fde74e87e10c821f943f3861d08160ffc0e58b510fee191c33f490192821d3a3fbc7e10fee317c74e87e31a1e1f9c68486270816102411182290512308c08280ad1549237632087e70fca193413c867e8fef3a843f287e10fc6343c1848e9d0c8228f43f38d09080a0fdc3478cb10e1618dc36b86db0cfe09e41a180a10c5e0c243f187e50e1a1f8468689010fee23742858ea7195a3a62658c7e10fc6343c3f28d0d06aa0e6437382170fae0c34449880112761d3c2b2920d19f532b638d84f0994f22b420d48fb91f618ba64bc5610e9d32260378c7f8c5e47442404c5790ae255c4214c17900a24825eec16d15c12e3e20283ff063d2cc620483ff002208b4591c013057502b60d382a30d36020c0568d9a95a71f9c3f2867f00ba19f2343c7e70fca3b7c72f82890d0b1a1c3188684952335942218d6e8e27197474e470d8e2618cc3864a23822604445914a21802e0042065c0cb189921ce204840505220a4c364c01523c50eae10b831e845f1f9c3f2822f04461a1a10dc6270c3a129a050c0a1241a21ca0efc289046d02863f087e7195a1f9465881df18fe19742b484d10fc632cc51187d70c46187420584050dc6028431f867d0c6e1c2c10d8c1705d61a6c1ce86cf123a247c400880312aa24f43d8874f0b7e16c42dd835b1662329c6448ad307564b8210dc0a10c7e1f943f187e703be19f431b870b0d0e10141ff92c881431b8c439850b0fc21f9c65687e51962077c63f865d0ad228843f18cb30c4e187476e869b0d32305c64484a700f202640508a9116621b241ac835517ba315c111821a90e71f8c3f08cb30fca32c464b86e50fce32b40ef8c7f0cba189c30e840507fe104c64484a700f24b4c5c78ee90d36305c04c80a115222cc4951835906aa21cc5ee52d38c3a189c3f087e319661f9c65681df18fe104c64484a700f21f94658865d080a0ffc76e869b182e02640508a9116624a8c1ac835517ba4b2462b4b8f8fce1f943f1863f0e1218dc33e41df8fc21f9465887e7195a1f8c65986270c46077c01792d319121a645c78c970dca3ba4234863f0e121b6c76a850f1be9328615b80a6971f077c01786230c4e11845c787e10fce32b43f18cb325a6322434c861d081610146fa816d0a462b4c0aa8e210212152c0a64b8f8fc21f9c65687e319664b4c644869903be00bc30a840b081210141ff83f7004a00a421781ff24de38846508b8f02462b4a96dc10700214b4e9698ea0a5ab1b6c31e52d383be00bc3f087e7195a1f8c65986270c46187434d92ef182e4b4c54884a708d201e4050865b16624a8c64b92d525ca1b2296ac1df005e1f843f28cb10c46102c202856d25a91b263f187e119660e7c2df87e7195a135417882090fca32c43eb840b0d914a8e3f187e119660e7c2df87e7195a135417882090fca32c43eb840b0dca1594364c74f127624f4400880310ae20b447881bb01de18340b781d7015e4a8c5c742ad85a2096a0efc6270c461b2432d84690fc21f9c65687e519621b2432f8bdd0fc632cc3eb92e300ba016c5698a91040e13540ef8c890d320ab403c80f31062201c49286ca855b1f843f38cad0fc632cc34c8d9b010a0ab20efc7e10fce32b43f28cb10d92197c5ee805b1522017456992e925c6189c30e81df094d0ab695f8b3083bf1f843f38cad09aa1f94658856d040e1f8c659807901e620ac416882f1002200c40288571112211445288f302b6077c59880a1182e1a6c1ce82ac83bf047c3f187e119661f5c30a840b07ee16fc1cf860d03760fb40ef816f03f62e3a364c7e10fca32c43f38cad0fc632cc51186270c46187420584050d921a6c34c8c1719124bbc97384a700f202640508a911662082417885bf073e4b74415880110ae06ec0de92db0a4615842b68ca115a613ec970d2e10eee05a2977c7e10fca32c4311840b080a0d6c97492d4a5cf1f843f28cb1192e15943f18cb30dca1f9c65686c90d32322434d8c170fae10241ff874f127a200c41692e71ade4b4c6ba8a910c7e0bc4389870925ba18dc15d82230cfd4b9e3f087e51962325c2b287e319661b943eb874f127a200c41687e7195a1b2434c8c890d36305c313861d25c6129c96ec07901322a4410492dc8d931f843f28cb10fce32b43f18cb30fae35cc97186c9123e200c49e92e925ce)) (q (ReplayFast.packedGroup 6 0x188c30e840507fe2b840758251009209bc14486470cfa18fc989426f8fc21f9c55580eb04a2012467784d3003a00bc20484050522085c3f087e726022b9410380790fc634fc15b8c2b073a0ba415580f31112255c415425181d61f9c204840504de36a4149824b04a24a926d4c7e70fca1f8420484050c8e19f432092930d7509be3f087e726022b9455580eb04de344e311862708c11cfe3f387e10d7109be00580050fce1f843f286150816102420283f70052009401581ff05260a3c5e2864b0c824c2433e8d290e7e048c68980b51b5103ae3f087e71556002c002930115ca081c03c8c0700620bb498a8ca104de200c41680f301d613240578d130e7e4c1a137c2ed00621f843f287e71a7a0d6c2b682070fae189c311884510fe24f40ad811f2632119c32d826f0e9a08f438a930ca633002c00287e70fc2185420583f70e7e00946898d5703fe02d45e25315a6022b84002801f262a01a298bc1210682028298ac7e10fce4c0457287e50c4e188c30e840507fe117c323867f0c7e1904989c31f0a5631ac0898d1a95c31f843f38aab001600143f28d3d26022b941ad856d040e1f5c313862315c24c4c26484d31a2633bc39f9317180e00c40ae8d5b1092006c00e88071bb2250c986931508bd4c5e00287e70fc2002c39f804924ee4c1c33680d10d752b863f087e50fce34f49808ae506b615b410387d70812101417282ed05d231246038c2b04962b840ae8d5b1092006c00f88071bb2250c15b930d05224c5638a865b0e994c4e3f087e715561f9469e930115ca0d6c2b680790fc634fc311861d08121014988802f006600c46778c0724ee196c98a828f15c230ac98986e30dca14ac68d53138fc61f843f38d3f073a085c3f28d3d26022b941ad856d00f21f5c3a7893b100222241554ae1805e101420487e10fce00c46039315051e085c0198cef24ee196c3f28d3d06b615b43f18d3f0fae4c4c9548c6b0dce2b8418853158fce1f8430a840b07ee008c013824b1b4a07fc62480b317894c4e3f187e10fce34fc30e840b080a0ffc1cf839907262d8c6358cd7038e4aa40c6802304962f146d280b318914c46103815d01e64c3e422893f10594c363f387e10c46185420283f70ab60d24985cd29024a0282984c7e70fc2189c20584090862007c2178d13020633bc5558033016a355a983c7e10fce189c204840b02062aac31184d308c233ba980d2c125f24c04982c7e70fc21f9469e813302624c0e69480a10e761c6c7535301a5f64bfe3f387e114c6004297ec963112d4bee311840b080a004c0b652f9881610143118168a5034a040dd52f78c4e187442b92e725eb01e425352f392864bc647b8848a5df11146ba4d658cc23592974c3c107d94b9e1cf81bca5cb0d543a7520f8fce1f9412e865f0d0a3b7a5f7c7e70fc22fbc32e920e97df1f9c3f08bef19dd17fe32f85fea5c71834077880511e54b8696988eca5bb211449f88f0900b201441752d392c6217a951c15d18ae06f2498c94b126139461098e509d6f1f943f08eb69963188c30a855719623a9a93cc7e50fc2195439c526d8c861c2a925c7e50fc210141fb834106861b5c32a8eb78aa21cda686c0a5057532c63f387e50fc23432548ca91089a32c2671ceb71daa14c47764c238fce1f8c3f08c2319c634fa907c663180d481632182389ae7189c31184690fca1f8c3f08ca11ae61a646a08cf515ce317e606865d18bd35ce313862308d21f943f08edd1ae611345f78cf2a3b712347654bef8cbe2fba6b2c0351add35263f187e10fca35043f38d3f0c4e188c2348cf50cba00cc6b74d0d9a121a6469e871b1a5134263f287e30fc2350438d8d2c9a071f8c3f0861507ee102c0ff8bc70fca35043eb86270c46117c6e28eb31c3a33d40ee84410c1a1d3c94188f099c71a746164cbd818e032435f4c238fce1f846114cb1888a3aca650c7e70fca1a143f08d3d15ca301c677866318bf00dc6b74c238d321a7c6154bf58fce1f9431386230812101414784610c9a19f25eec2f1154b135436643798c6e4812157c379154a18fc15783ff080a2ec618a888696a31b9c9074ae18e9e224c4ab893a954b1f843f18d0f055e1f94686840507fe0c5c9688c5e947f10141ff83149137106c967821e91171f9c3f2864d050219fa3fbc7e10fce34243f18d0f07fe102415782bb246a308a389c809106517fe0188d6e86f31f943f08d0d0fce34241bc8bf50cbe3a721bcc2af0fca1f8468687e71a1217fc2048405052a0a4400e83790e26338a1bcc3ff08120abc15d80130fc228fc0088079005e1f8c68787e71a121874205805b154a029410482f109aa03cc414880b1136071c0b78191032632f468183930ee60de22ffc2af0fc21f9468687e31a1e1f9c6848409080a308c34d8edd0cba197c6718bf5052a016c02a8aa5015a2d4405392be855f1f843f28d0d0fc6343c3f38d090fee005c1578bf50cbe17fc61182370d36190476e45ff856e1fda210c421061b476c31742af8fee01e410b87e10fca34343f18d0f0fce34243eb85ff19c615a4268865d055e308c1118c5f0dce0e641aa874f12762004449830c910f1f943f186230c3a1c2c38686db0a450abe175869b073a0abc367924b111117fe3f085ff00b6328455245ff8fc21f9468687e31a1e10141ff85ff0dc61b9c18c8c5e8bff) (q (ReplayFast.packedGroup 6 0x34f43eb86270816102438d80a1026a2f142f1860d03c602bc0728101155504c63f087e50fce04c469e41418fc21f943f38d3d06aa1f8c69f86e70fae24ec3a5874f108604f45728623081610140b68169031e0504098c133026234a438d80a0831f014c0288bee82834b0497f413d86aa08142b6810f02b103ae3f187e10fce34fc3f28d3d00f24c0457282070ada0d6c0a08c6b04da1e44136818f0fc21f9c09e8bc501d64c04572820714c6187420583ff038e05bc0c889570022335c4a981930776202c699885f0bba07924abc7e30fc21f9c69f87e51a7a050463586e70732063c0758a630fae06440088cd7032634cc2d887730f5909b63f187e10fce34fc3f28d3d028231ac373818f027a2f14075930115ca0d6c2b6807914c61f5c20283f7023e048405083450e2a1d2c49d880110ae288c5b189570022042c1364a23840e16fc08792e692af187420583ff038d225e6fc8df69113248c44041418282063c20283ff243e0c5432182b7046d094610392a28283094420283ff062a0c6446e827704461b8c0a048458fca1f8494542e98db61c220a0c7e30fc21f9c69f8c2b073a063c09e8bc504a203ac3f28d3d26022b941ad856d040e298c3eb86270c4610141fb846919de2a4432c843708720ba41248c49078a0b841f688a3100624f43a58715068a050400842e98fc61f843f38d3f073a04f45e2825101d61f9469e930115ca0d6c2b682070fae028412d8121078219cc55582e900660fb40ad88a3105724fc42246738c4e102c20480cd0205063e3f087e726022b94204840507fe005c0098673031e0a5431f8bb08ce71f8c3f087e71a7e1f9469e86230c3a10141ff8956831f004c98087e70fca189c3118ca125621184325863f0cfd04f607593010fce1f843f18d3f14c61f9469e8409080a0ffc1fb818f0ce60d1409e8011002e004c18a8c6b0dce3a8c443863f25620a54650467384a203ac3f087e726022b943f18d3f14c61f9469e86270c4610141ff86570ce6004400b8013062a31ac373826d0dbe47bc2308cef19422a445fa863f25de3ae2136c7e50fc6188c30e826d0a461c32339c7e10fce0fdc30a840b031e094419f81fb02de1c543f28d3d26022b941ad856d040e01e43f18d3f0fae0cc40858b6304da16fc1cf86e303764b1c3a5418f84a21f843f3930115ca1f940c786570e721b5c36f826d8fc61f843f38d3f0fca34f4311861d080a0ffc18c85251111063e050825101d61f843f287e71a7a4c04572835b0ada081c03c87e31a7e298c30e840b080a0ffc1368011002e004c75383150e3631ac69486e70ce6047c0c781c70f232d8c2df810f25ce315c0ac418f831e379a27cc8a307d9063e3f387e10fca34f40758a6304da0044753871b1a520ffc2028017062a31ac9808ae50fc634fc311861d021e044c5b18d1b013602740c6818f0a4613e41578cd71a661e446118773231919ce31186150816102420283f703fe156c32c825904b60a5406984370ce6221c7128d7502aa37da136c7e10fca1f9c69e86230c2a102c1fb826d0e3634a409f8557021607ea136c7e10fce4c0457286230c2a09b4083810b1c4e155c65e426d8c2a102c1fb826d03f50cc630e840b07fe062c0e3426d823e094411e87e10fca1f9c69e930115ca0d6c2b687e31a7e1f5c30e840b07fe0fdc41581c70dc62d8c3a585bf073e24e449d880b1002225c4aa83310f5a0edc3b3838919ad094607587e70fc2298c3f28d3d15c20944008826d178a04f409f930284db1f8c3f087e71a7e0ffc1288ae101d6298c00881070c3a102c0e38b63073e4c04572882b0dc6047c3f28d3d06b615b410387d7081210141fb8a231002210c450893b02b61d3c3a5802f0cb61c541498343180e028413692e894471f8c3f087e71a7e0ffc1288ae101d6298c00881070c3a102c0e38b63073e16fc9808ae510561b8c084820700f21f5c30a885712aa06ec3d681750ece168c699482b8fc61f843f38d3f0fca34f4311861d081610141ff8109020e0c6429281c718d6346c51186e71bed094657080eb0fc21f9c9808ae514c610141ff8251002220ac5a8831918eb1f9c3f287e30fc2188c30a840507ee190c70a83410e1202840928d2909f6155493c855696a31f9c3f287e30fc231ac5a886431c2a1c2a5a8c7e30fc21f9c69f87e525a234f2415c7e10fce1f8c69f87e51a7a28fc63586e71d464c0412887e10fce2b9441580eb14c62b840088a3f16a21f9469e87e30c4618742058409080a0ffc1fb870d1c2a1c2c318863f0522148c02f84ff021613ec90880f50f1a071c1c48d29068236b463a8dd096a31f8c3f087e71a7e1f9469e8c6b0dce2b943138623081210141478c0719422d4470a870b0c7e11a270ac7e70fc2188c30a840507ee1b5c36d83490aae4c2a65ec1251a512d4673f8e5f04c635d2570c7e10fce4c0457287e31a7e1f9469e86270c461874204840507fe005c009828f19424ac4230864b0cfe18fc4abc52b063e222668d8b5118d520ae12887e10fce4c045728615081610141fb80af03fe4c5c5e242ab8dc60c62137c7e70fc2194435d42519c2a3884313861d093a123415740eb8fc21f9c9808ae501d632f43f087e50fce34f431386150816102420283f70206006c00e8043008207fc5f78685178a4c5c70e40eb8fc21f9c9808ae50fca) (ReplayFast.packedGroup 6 0x8be404886683c3391c6cd81a91be9063e07187e50fc2336c32f8be2828305ec0b98bc082631b5c93c40eb88120ffc15d40e5810a021c58940e38fce1f8430e840b07fe03ac07181cb16c5038e07587e10fce189c2058409080a0ffc1fb80e3023e04c4082926f15562b9407282af010a354c0aa8d808267308c6cd413181d6189c30e80e7055608143f187e10fce34fc2df839f005e050468d8131026606ec0c78ae50fca34f42b6835b045e043c63580e3023e03ac5318627081610241ff808501122aac615810100320aec00a8223002231d4167825703c2094a155c7e30fc21f9c69f85bf073e00bc0a08d1b0262063c57287e51a7a15b41ad822f021e487c63541338fc21f9c01781411a36063c57287e31a7e16fc1cf81310fca34f42b6835b045e043c635840507fe0aac42e880712ba215c400893b11de1f843f3802f0282346c0c78ae50fc634fc2df839f02621f9469e856d06b608bc0878c6b01d61f5c313861d08120ffc3a7874b0f62128c1578c230576088c5f78d8f01d61f9c3f0802f0282346c098861d0c4e128c157835107fe102461182bb002a1c543f28d3d031e2b942b680e3023e1f8c69f85bf040a1f5c3118615092e04cc306810b0a72155c69443519c7e124c6c4422f840a08ba098c0e3023e1f9c3f086230c2a102c20283f702de07ec5e28175026234ca0a0c0e3023e1f8c3f087e71a7e0e7c2df87e51a7a1f5c311861d0c2a102c20283f70dca15941a8816f03f62f140ba8d330b4a16843b384eb0f5a256440188e30a3a04440a043518fc21f943f38d3d0fc634fc071811f073e16fc311840b080a0504136c565040a0d6c088822f82ba315c0dc41e386a20efc1f641e1880a0fdc1a086570689063e071811f25f104c6098814182d22b92098c7e10fce0fdc30a80e3023e102c0fd8bc50fc634fc3f28d3d0fae188c30e856d06b6048c69484f70aae168c38a876702621b8c2904131873e16fc3d692d90e9504be27b852281c7038c072c0eb0435038e07180eb0fce1f8420483ff055e0aec6158c230112366a071c0eb0c4e1874253812f01ca005407188010c4618741578131028204cc2918109021637640d48dfe8283038c40080e5026200543f087e701d6298c311861d1b0a006c09cd2390a4504ce3f387e114c602145558043002104c6157801512aa1f8c3f087e71a7e0e7c2df87e51a7a1f5c68d86e50f6204c442b85bf040a126c97341318fce1f845318111027104be07280150fc21f9c531812f026604c4635810f02732b94960801108161014311930502d104ce072801501d61f9c3f08a630fca34f45f786851c3a366400d81a925b6390a098c0e3100225543f187e10fce34fc1cf85bf01d61f5c313861d0446487c37187b11846039a097c21701c6200444987e30fc21f9c69f839f0fca34f40978c6b02621b8c90f41318fc21f9c3f18d3f01c620043f28d3d073e224c10b812f18d604c4117822317de37c2098c7e30fc21f9c69f839f01c620044aa85bf0fae1ec410280eb18464bdc3fb412f8dce0d5418840e58fce1f8407188010262346c31388570c4604bc09980e508d104ce3f087e708161014311816d15ca043c6358627081203ac0828aab19de32840998223010630aa097c7e10fce189c204840b01d6041455587e31a7e16fc102861d025d04c63f087e70c4e102420580eb020a2aac42b87e31a7e16fc102861d026204be09792e682631f9c3f0862308161014088813082671f843f386270812102c07581051556188c2028d53006604c60b68ae481cb23743f087e70c4e102420580eb020a2aac311861d08c20394097c08501cf129c3fb40e58c46187420584051b0a00a40b685230a5604242a5924b0299038e3f087e7040a03ac3f28d3d0fae189c311861d08161024421893b01c62b942b6835b02b605640178111020a346c555803319de11a429586e30cb61d3a071c623081610140b4893b01d61f843f287e71a7a1f5c313840b0812039c694856101c62aac08281e300ae0164603868506b236646f8874d03520392071c7e10fca1f9c69e80e71a52038c1ac812f180d038e3f087e701c631ac0738d290fc21f9c3eb893b0fca34f42b08623081610141ff816d026200540c7831f0dc61d3a098d2c1080a1f843f287e71a7a158453187d707fe004409883190dc61d2a097c40b080a188c0b692c10fc21f943f38d3d0ac223bc3f18d3f0b7e081453187d700ba014467784d30c1a178c5e2812f0021039e3f087e711421f8c69f839f040a1f9469e87d7026e04cc09d8139178a02841a883c107da1f843f38861040a03ac3f28d3d0c4e188c2058409080a05b407381411556015c08081e30d0a02bc6f88d99035207820a0c7e70fc2298c1768c07027b014400840e78fce1f8402c805d15560bb460340e39142218442187e30fc21f9c69f839f040a03ac3f28d3d0fae189c205840906aa04f457281410c0215842b48d2919de4be409b813b178a02841e083ed03d202bc0808aab01ce1f9c3f08623080a0f9417680e3180e07a402e8bc5026e4982073c7e10fce1f9469e81410ad233bc2b08d290c02210c09e8ae506aa228443087e31a7e0e7c10280eb0fae361409b813b178a02841e083ed03d20bb40738c0700ba354a0f1c05700b22fba072c8ef10c21f8c3f087e71a7e16fc10280eb0fca)))) (q (q (ReplayFast.packedGroup 6 0x32c36b873681971f8c3f0840507ee219a048c7e30fc21f946a086e308161014311816d15ce0d6c02a865b0fae15b43a7894311ee212449e893f114604cc3f3861508120fdc67a86850cfa18dc324864b0c9a1c2c14792a9045230b41a18ea11966308c68780910ab60782048c7e30fc232cc07182eb0fca3504573856d06b6081c53287d70816189c31186150812047c0ad8033155a0414081809700222d9c084839b0aa6078c065814e80ab1f8c3f087e51a822994071840b0c46187420283ff00aa071c0e5813d09fe05b457385bb19ea19746f88d6f006605545568e1d01224b6a2ddc62309fe189c23444ff827a0ffc30e840b00aa072c0e381330fc61f843f28a650c46004c008810b0662041c5e387b1036b1b5c2918708827b102c3f187e10fca35040718615080a0fdc9608ae7036a007400d801903fe2f1c09e8cf50cba38740908341196504f60da801f087d015609e87e30fc21f946a0805525822b9c0058b6701c6102c30a83f7003e006c00c81ff178e10fc67a865d1be238746e281110246073c3c88d1d1a5a390c27b819e887f189c311845e827b1f843f1813d00a906d63f087e3027b4b0457387e30fc2102c3138623081211a46a48cf5155a2a44012810280ab1f843f185bb18da1f946a08a6501c6102c31386230812101402a816d08d22b9c67a865d1be21e446b7803702aa303470e8295021208a400840558fc21f8c2dd8c6d0fca350407186270c4604f432e865f19ea303422f805500b6039420283ff2592028a09ec7e30fc21f946a0813d0ada0d6c0178b67040a1b8c53287d7081618541fb8df10f221d3c08889431a3a23dc424815b023e06d40098011021613fc0fd8e431a7205d45e341b58eee1f8c3f087e51a8204f42b6835b005e2d9c10286e30fae1d3c4a188f71092056c08f87911be216ec6368a650c4e188c20283ff01ca125c6cc845f1d66042c0da8cf5087e340c439827706291dde3f187e10fca3504371813d06b615b43eb874f1282248c440802f0b7631b4071840507fe30341778271042e0c52367c013002104f601787e30fc22d9c10286e30fca350407187d70816189c311840515ce05a409e845f00b201740728aad181a01e417884d50cbe0d6407987911062152c47b8d2d1286325a09ec40b080a188c3f087e315ce05a42dd8c6d0dc61f946a08a6501c61f5c67a84d10cba15a43c88109027a303417783590e9e24f449f891f0d9e2cc461187771a1d04f63f087e315ce299409e47918fc61f84311861d0a46202c68e45ff86b20d6c606805d15cd16ee0998309110d04ce3f187e114ca1f942058623080a0fdc31886330c8618fc421813310ae16ec3838c6d0f2230b42ff8b6710ba004408484fb02d21cdc5738867868a202242ec7e30fc21f946a080e30c4e188c9608ae7021e37c432e865f19ea303402484688bff215c3f187e114ca102c30e83ff012a071c556810b0bfe00423c8c7e10fc616ec3838c6d0c8618fc099885710861f946a08a650816189c311861d081210141ff886710ba071c0858011003e007422f82910f21219e3f187e10fca350431386230812101414a84690f2330345f7879090bb04cc321863f10ae0a8c05187e30fc22d9c2dd870718da1f946a080e310ba33d432e8e591be208640878c0d00ae2b9a42ec6430c7e1f8c3f087e51a82038c02d85bb181a1c1c32f8c6d0f23086472c421b854602aa099c7e30fc2102c30e83ff0f22086c0e58c2d1a1e04cc0448b6690af1f8c3f087e51a82038c204840525624bec0098cf515ce0a5462f45bb87fe101432187e30fca16ea421c6430fc61f94311861d080a0ffc29185ba901737c42878ed09013078465948078dae18fc400c6490c791fde3f387e50c4e18542608647085a19f22ffc7e30fc21f946a080e30816189c30a8409080a0fdc2ff87f7003a006c00c8291098207fc6068d17178e197c05a8dc48fef038c3f187e10c4e188c2048405052a119c6068d6519e917fe3f187e10fca3504071840b0c461024202802b0052007c148816b181a17fc57347b18fc61f843f28d410c46185420283f70aae0d1469680a10e36049c71347a98a960522099c133055d16ee18a870c81cb039410d82af18463a820f0c7e30fc234240f08d2c8a43081c1ad856d02b24bcc3a7435192ba04c647b885c81d7192c23440e78fce1f943d440e58f22039420786270c3a03ac1a8924b014204c475085bb0022148407347a98c9619fa2ddc22d110d1486083810b19610d4607280eb0f22103c32c88dd04360abc2908011020e042c1a885398dae18f2290c6230816101400a822502da35ca1a8c0e30fc61f843118615081610141fb85571d4205a41a28699014234246968ae703c3049471340e587fe0fdc1a8838904361b643b386e3081e1fdc07182af099a18741ff840b03921f943f187e10fae308c0f08d9b16ca2d9c58980e50b761ea41758a7712aa200448e86cf0cbe19745868cfb168d0d4629c852104360d420a0c14116be2d0c0bf8b04828305045d1817519a50d4630e83ff0816072407187e30fc20abc40381e10d321ec41a8480781c61f8c3f08b6716be2d0c3b988038d323bc23fbc79124b51ec669c817b19b91e4620483ff0c860aea29cc7e30fc21b643c745218c3a18542d244979b32390c0d48df08557103c08486db23a9) (ReplayFast.packedGroup 6 0xe5c4248c6d11ee2e3c441821704e113363f087e31a1e0134071869d1dd201446fa4379809a4832072c7e30fc21f946a0856d00f20134311861d0132025c6168b67073603940f1c1110b7209420f0c02f009a1f8c3f087e51a82038c20586270c46187420486090c0e13542668aad1a1e040402d80590132025c03c8c0d15ce30b45b38359073609440eec11101c904f621f8046827337c418f830b18d904ce07187e30fc20bbc1788c0d00b62ab2023c04d008e3b7c6f88051809a1f8c3f086230c3a146c07240478fc21f8c0238ae70fca350467a856901c6134402687e70fae10141ff86850512015c18f8aad18da0bc41aa86cd1242248c0298900808f011c08f87e30fc21f946a08cf50ad200bc3f387d7040e0d6c0ad884911ee250c3a780510d0a0a24029c04d0fc61f843f28d410c46187420283ff063e14ac63686e91a3901463f187e10fca35043eb835b19ea15a40178047023e081c0ad80e309a2212c45588c7089e23e431386151b8a014430684b10982345a028c7e30fc233d401787e51a8215a408f820706b6056c3eb884911ee250c3a7804d0c46187428a80e4808f1f8c3f08cf5005e0134205861507ee07fc5e392f915ce014476f8dc5008e3872028c7e10fc64be45738cf5005e1f9c3f286850512014c3f187e1009a188c30e840507fe0c7c63680511bee044c07240538fc21f8c97c8ae70c2a0fdc20581ff178e33d4017804d0d0e380c0238db080a31f8c3f0861507ee102c0ff8bc7061637646d2804783ba04ca021cee91cba0c2c6fa403f809a1f8c3f087e51a82038c3eb840b0c4618541fb804719ea134432e856900a200bc00f801b03fe2f1c0218edf1b8a3acc70e81dd02662b9c01f8045155a303417883590d9a2484491894100a61d32099c2030fc61f843f28d410ad2038c32e84d1009a1f5c311861d0c2a0d6c0918d2d0ab61c543a6893d128624fc47b88f1109218340ae851901cb14ac68e40438fc61f8430a83f70816014400d81ff178e080c00f802f01c61f946a0804719ea197426887e70fae010c3428aad008a0bc457386cd0fc61f843f28d4106b615a4071865d09a21f5c31186151242249449188f71282211c462874d02b6113c029c7150a76014a028c0e30fc61f843f28d41008e33d432e840b0c4e188c204840502062ab4072802902d62b9c01980511add0396072804700a103963f087e3008e2a4467a40518fce1f946d48684808f04cc2168d13026610b407187e10fc6014455684d505e208243f28d410fae102c311861507ee00bc00d8049008e07fc6068ae7178e197c1ac856d0d9a24844918941108e1d340ad871501c904ce3f087e30fce189c3118d17026604e401484670c8e1ae209cc7e30fc2345c0998051155a102c3118615080a0fdc0b581ff15ce2f1c05a8d570062303493b866d0e7d04ce07184c70fc21f8c0288aad05e208243f28d410fae102c30a83f7005e006c02481ff181a2f1c32f80b50d9a03c4064c92500ab23dc41840518816189c20491fe809b1f8c3f087e51a82038c3eb86e300aa196c02692c115ce0d6c2b6874f127a24fc48f805100862f7455640438fce1f9420586270812040c02180410d09014602880790fc61f843f28d410dc601349608ae706b6015432d87d70ada1d3c49e893f123e20b410380e3015e024455680c70192313468b82e7098e1b32048c2f109aa03ba028c0e30fc21f8c0268051155a0bc43eb87e51a821b8c04840cb83fe07745e34091a5822b9c1ad80550cb615b43a7893d127e247c55240518816189c204810500320402026c0550cb604cc37187e30fc21f946a087e70fae102c311861d0c2a10141ff83f7012200bc445804d00a2116409e81cb16ce081409c8ae706b615b43a7893d128624fc47b882d1092056c08f80cb19f619fc324855b06922022065c205005e038c3f187e108120ffc556805f05e2135414480ca82731f8c3f0861d08160154048804d02661f945328623080a04e209ec0550122013409987e30fc21f94532840b0c461874202813d15ce04e60b48ad30c6e04e4384413d80f2024401780550cb61b8c3f187e10fca350407187d7040e0d6c2b6874f127a24fc416813d25be2ab209ec7e30fc21f946a0856d06b6024401782070dc6015432d87d70e9e250c47b884902b6047c028845902661f9c20586230c2a0fdc07a805b03fe19fc5e3864901cb048c029c55b1a5901461ff840500aa02443f387e50d0a0a2409987e306f219f2026c091005e015432d81330dc61f8c3f087e51a82299407187e70fae102c30e83ff000e004c44381cb16ce08140298cf50d0a13442b48051009a2b9c556835b05e21d3c49e893f105a03cc0418b311859014e3f187e107fe1874205801303962d9c1028015005e015432d86e30fca350407187d70812014c0278ae7155a0d6c2b682f109aa1d3c49e893f105a032e0798083057630b2048c0550cb604cc37187e30fc21f946a087d70816189c311840507fe05b457380910196047c290888708c2039407380170629039e3f087e315ce299420586230c3a0ffc96d81c716ce044409c8d1c81970154099813d01ce192c0658133110e01543f187e114ca188c30a840507fe0fdc18a82790682211496a85568197015409e864b0fc21f8c20584050c4605b457387e5019504f668980908197)) (q (ReplayFast.packedGroup 6 0x188c30a83ff0c8e0b5c150838902de012c083819b032e042c2ad882901420b9c424c84910ba3aea424c85710910b9e6188c9b171232641e382e7040617740f382c110ca23dc448404b87ee10141a1863910e610fc025885f9052209c74e485d9d6214d470848578a6214ec70c48458fce2112414c8291cd9212e3f88e9c90933b642998e26908b2fec9158ce88fe31f943f080e317de1fc43308cf29087197c3308c3c90671f8c3f08bd1179e1dac5e54831988e2f343318c3a809707ac010804b032520be08381eb0349209e3f387e5104e309463d865f18f920a6753832b1c1d209e3f387e517b22f6c32e8bd490174854122404b8c7200442058623080a051c025816c90132fdc5fc865d17cd1fc63f287e117de302a0b5c7e50fc205ac3f887190e2e30c23f8c7e10fca05ac050871b18891ec601081eb01b91e4632e8bfc8eef34843b68d228e7f24143174701802a004237ac7e3014231c43b58c728d9b1de43b9803e8d0f1f8c1578cbb0ed632da336c21511f9181e2ff8a7f017e2a122ffc0b5016e2de22ddcd0119fe1a6c60d4069839e031400187f1104d019e034800500cd1486102811106ae057228cc6f50e0218f228bc3af0395145617e810082d730cc6258c42808b01140b5446589d20c14081446388c6188423244ff87661ee2268c4df0b8618aa266c7df0d99125e107813703fd113e273810086f31f8c1b486fb0ec1072e10681ca86630e7c3d741e18dba2002026c13b06c201320eec60f0c26128a0c9c02101a904f630692e103d104ce10480850b7a06f2072c30b206d014e1ad856d0c1a4b740ac404d8aea05a201fc7e10fc604cc029803f015e1f8c3f08a6501c6102c30e83ff009a00bc00c80f500222ab4072820905e213540788b671052071c0c883310326258c0b78cdd178e34e442f83bb0bba079a026c04d080a0ffc3f087e30c4618742958d1d0fca35040ee87e10fc6102c202862302da2b9c026861d0a563474029803f14ca0ffc6ba8df7022205545b38e25038e04e601092da80a7004c00b805282674afc0728b6681cf1b743c740e5809a1f8c3f086230c3a10141ff852b1a3a039408a813c81cb1f8c3f0804d0c4618742958d1d0fca350420283ff03ba37da02ec87d0489014616782a0808f1954072403f807e011c028805d08b2014e02687e30fc2102c311861d080a0ffc18f816d00a614ac6368ae701ce37da02ec051007e01343f187e10fca350407186230c3a102420283ff063e04cc636865f181a0a5402e8de70a562b9c073c1131a39014602880e68267013476f8e590fc61f8420283ff0271039e07187e30fc233d426887e51a8215a4023841d0cba113c46288f7128600fc02687d7080a0ffc18f805325ca31b2028c7e30fc233d42058627081200bc08180511559032e6e68dc50e8a374204ec35904e100fe10b8047009a1f8c3f087e51a82038c2058627081200fc5568103013a33d432e81e10d0d027602687e30fc21f946a080e308b2016c0f08c0d0cbe3b7a01fc047009a1f8c3f087e51a82038c20586230c3a0ffc04e80150196072c5b3803f08b214ac0f08d1d1dbe37dc6ce81150cbe020c6368c0d044630b201fc7e30fc20ffc30e840b013a005406581cb16ce038c06f803f0fca35045328623080a33d403080630cba05a414492db092d032e01780e309aa0bc41048047083a1f8c3f087e51a8201e40798833105e22ac49188f9118e211c0658cf50cba15a422740cb805e011c01f804d0fc61f843f28d4101c61f5c20586230c3a18541fb84590a5634742b2813303c2373476f865f0a2e3034306805d15ce039c1ad80cb02b507863f187e10fca350402686230c3a14ac68e840507fe0772099cdf7112e143432a80e51bd9027602687e30fc21f946a086230c3a10141ff8133002e02746fb852b1a3a0776374813c81cb1b7c8f7409d8fc61f840288cf508161014311816d15ce00fc026861d01ca0272028c7e10fc6102c202862302da2b9c02680331aea01446ad41338fc21f8c20584050c4605b4573804d0c3a0ffc0e58133013b07745b34047809a1f8c3f0840b0c4e188c30e8409080a0ffc0238103155a02740b681cb15ce2d9c099810f027b0c6463641339b02356c0708da4813b1f8c3f0809d16ce189c204840b008e040c55687e10fc6102c202862302da2b9c02686270c3a11842958cf51a3a00cc0888d5a813b00fc3f187e114ca04cc008809d0136133461641338fc61f840998cf50c4e1024205804702062ab401f8007009a1f8c3f08a650816188c30e8615080a0ffc0b681c715ce4b6c0858193006614942aa8d391ada34742768d2c8267011c68940e5809a1f8c3f08a650816188c30e840507fe05b40e38ae70022042c94a83191a3a044c63640478fc61f843f28d4101c6189c31180470cb6197422f8cf4808f1f8c3f087e51a82011c2ff8047026604f40f087e10fc603945568209005e0de447b883101e6145449388ab110a248449189410fca35043eb84ff181a01741448ae70ada014c3a7451581c61f5c36644ff80f21f8c3f086270c3a10241ff8271042e129c15d8d0f010e30b21bcc04703c204cc07187d7124a1b32072c047026600bc02687e30fc21f946a0840b0c4e1024080805b00b201e46068ae706b2081c2b680e506f234742668c2d012a2d9c08881e302ba) (q (ReplayFast.packedGroup 6 0x84c955492380524aba490c0451d6d24161b292a89203005c92448fd8fc6498a463c36524d10416108810481ff084407f41038422040a080c2110201071610681c4839308340e441ff841607fa0fdc20b03f5141620885048a0710442814439881e10e221ac40f086910de20784368a0f10442834509882214220b6c20f02d9059e107816682d3083c0b447bb8fc61eea3b2c7e50ec91d8e3f287628ec31f943b0475f8fca1d7a3aec7e50eb907e610581f883fb082c0fe47d58fc21f523dcc7e30f711ede3f187b68f6b1f8c3da446584221192026c20f009909be1378776918b194c8e6487f927e21fa454c3ed0c1a4a1c454489f913e0fb2455c3ed115622a2450c651097a009421d489781ea029a446c2152425220607a80d490d301d4433c48d240121764b1888c8817102c311840502da053a42bc2bb0539212e167802301b92126167802304b521161c382a090871fbc073c3870fc61f840734803882218f23bbc6270fc201143f386b90c2a1ad635d82d70981160e8ef8424887f0c84296885c838f084c434416b8a7610a2050c5830fe1012e2c684f4808b1944329843f02d6012c31c87e50c461854204840507ee191c327829105260d0c00a88450eee01140e3810b10060044414855b0082028442188490e2e1ad475d4849971202d454641c78c8e193c4228777008a10fc0b586390c6e188c30a81c71006156c284816b0096187430a88491c7216920e3c6150c9e188c0b581090ab620a432388450eee01143f387e10d7e0fdc2028343081210fc148804b0c3a212471c92bd0b4a0a7c37a81c71de9212673784ad1ce5071e050843f009602bc31b86310fca1f8c3f0840b0c4e187430a8409052e0adc111878f02021c2c2d281c70dea3b923bbc43f009602bc205861507ee07fc2238802808b102421f840505220a4c00a83f7068618e43f387e50816188c30a877710060044414855b008a01246478c8d170e2b3c6458c770246197470e477787ee10141a1816b0816188c30a81091052156c0b48b87159e322c09187771c4d211602580af0c4e18542604701803e1c020e3c3ff081618740e387e5108a210c3a28717112e392442b8d9c908b1c6438e8bb9016a2aa2034c07100d11dde3f287e10eee345405047778e2e1c7464746b5895a3b2a21fc6471d3a012c3bb86510d6a10fc1238e8d095a3a5221fc6510c8e10fa421cb8d016a2a3a419c7450e451e465d480b51535091e3f382470f22198c32f8ce48f231f9c3f28d110cc2339a2c1c5830f21202615b84a68eef19443bb47cb821205423bbc04b015e1f9c3f086270c2a130435f477188521c8c45f876f923624d2110c2130441168e48d894e8b071c744134447881618541fb81fd020e07fa0b5c6510ca6193c0b542478fce1f94404416b8c8e0fdc2028343088e1dc40b58583048e168c083843f1006212c3e588268b471f8431b87e30f1e210c3bb82150b060fdc20283430c3a18542d186f50ede20cc12e88fc90873afc4228ef49067220444587cb8e3a3a9a123c16b0eee32b4123477791423a02123c64702d6160c3b8811f088e0fdc20283430c621f5c1ff838902de041c21f88031096209c38e85e10786352c7408ef50f9608544b588f710ca079412382971aee338c12186892429091e3f282471066210c0cc8b6882d7188c30a855307ee10141a1844702d61ad4323877110ce4adc424861d0c2a168c3bb8eaa90cf219c1ff83f707122126083843f118e200e31c8409080a0a441498015243505ae32387e70fc205ac35f8ebb1d023b8425489048ee3111c1fb84050686188c30a8553009602bc205882903fe2124050804b015e1f9c3f18c311936327c5c486b5191602d454688c5053e4adc63787710eda200c64048c598621f8c64f87e719360a5c91a8c12888f191c1fb840506861f9c3f083ff057a1afc14e82a10952231408f89010712248c083843f1242212c2c18827088e1c7474045839d663b842988ed0888f17841e3816f0fae209c11f871d1a963aec76c87cb1dea25844b5896311ee23b443281e5088e0b9c0cc844316d90b9e3f282e6888f1f943f1876b0b062fb46048447254d240631b87e30fc21e341c38581257a39bc4808e8092470ffc1fb8389020e10fc46389218c72102420282910526089490d48c78c4618542a987911d392316424804b015e185420583f703fe20a415e829d080a0d0c31185530fce1f943138409118e326c64e8101056e0a444628e9c920b08543f387e51882310c214865f24750b9e1738c010cba2faa450ce6f0a6239d23c8c7e50f222282480d2331ce9231e54680b31711231632f8bd6908b14c476d47918fca211491587908097194c02548bb929622ec21248a381260aea450c84519d6197c5f44869844218bc96188689137084c44d404b8ca2012a449c8931d863902449c58d0b1238fa445c7e50fc2038c69b865f1809221630e86150b4a042c2cf46f58dea1b343f180a10dea1db46524881a44a3a62439c7e70fc6038c698876d1999012e02587e10c6e1f8c3c78867870e1fbc73648338fca20cc421824690bb49048e547778fc61f843bb86cd19961dac664485783522cb2418d1cf115d1dde3f187e10eee3312025c64f00950b9e3f387e519da34bc3318bfe848f1f9c3f2883083370854123404b87ee10141a18db90fce) (ReplayFast.packedGroup 6 0x1a240228d950c7a1b6c47d890f0d42476c3a2848d1d9136a629684f49b4b3a54330868d04de231415e866d1cd9365e346826f118a0af43368e7c9b2b011c3bb4bf597ea1a9a644c2131911363e13282429b0b05a40304d8184ee08da6bbc30b043d039e3bb80470c3a18542cf80e70b4113de30e861509ee167a6b9c40507ee0d0c21680291adf20a44134d6d84ca087492282429acb490c4864be1852e09ba445c7451d91063e5f0818f0d9a222a66cc01f0d9d064600580070eee103c30e83ff03224a82128c10f04a1300e462829097c31f9c3f287e318061b343b58cd519b2197c5f04c038fc621cc69a865f18061db45ef4d358fca1f8c69a876d199d356e1098d369aaf2e3c2144d53a59e08826a4c25d1a830a8c10e4d3f80e21fe269cc8df116a143469c8d3d9882106269cc50d09dd34de45684189a6723442414d2d803e0042694d2d71029348e2c484f49a4308546444d1d842a23fa68dcd1725963b5a68bc50d0a3637b268ac8b5082d2a960358aa49a2700ac1474d11843a343e43591cf048934268ee8244917722ec4654d0384ee33d267dcec708863ab267ac01d04ad33ce2218c8699df4bac2124c87884a2fac45c4baf88864b121dac3b507920f0c5d78c8701a605140ff43eb8412229c4528805105603c41f5815c99db17042d24ceb8056096a674c3d903f9339e370859d0216141a672c15300c9338e13c8c6f04b208e41ae83d306893376466848099b7387470d840c97fb12345fe4cd78a1616042834cd386560912665c52d1993142c2824cbd8c8232ee323863c996716740858bec9963136c9484cad89521b02650c411255932761d482f30819326e328843698271e5c3c785c5182532666cb8d950819325e2468aa8991f1d143344c07980e3caa646c50d0de5322e30f8629041a0844640c49d014931f6286903098df19346374c7b888a3bf263bc4451dfd2f6629a8bd898eb14c42134c7389b610da637c27904ad31b693f87c898d7113448d4c5f919a120a626c7eb1659312e18992049893138c28a4c478a36255a622c52d09e1310e2788c41887a14b421c4c3d8a5a10a261dc52d0e4930ce325843698634a341294c2d8a96248c21c84d908722fb422a8596985747dc5f488cd12a9309637085070a0a14fc2cb4c238f2e1e341d387ba98270eb43dd4c0d8d5e1a12605c3630ec1302625b8451086d301e222891a980b105c1a5d2cf04390d1e1a583f1068d3006221841697ff0af48e54bfd890616042838bfb8a16106a5fcc2670489255621e895497ef16042968bec8b2f16442cb862a97eb243c47d4befa40e2f3a5f6c6e10a112fae8f88416955b13c446d88d7119a47c42408aad08292fa63f5841697cf121492e84f297c714442784bdd8db22f6e31f863c97b30cac0964bd7904222da5e8c43b087212a421e8a90979f098c10e4bcd8656472a432c86507d92f2e25481cd01b92f1e8fa8484861b0c342134bc5891a31fa5e0c8ad12352ee6131866c9763110c213471f8e461c7c3ec83c312c61f225d4c7450de1254e4a9862e9747109c5c7d22f09e12e360aa8b8982561dec91b4b878f321a9a5b4c1eb03252d9e1af8344870b143c806437f86fe0e125b2c31304ea48125b1c4e302050e161c2840c96bf1bac353493b92764b5c3d642cb8ca60b2c139825696a312b48f04b47a1de24247e24b43888a109a598c4db166125564aa843696630c0c9484b2d891a143c20d4b1384d60872586c25d04392c1629684a908752b9e2c58437087212a4296848524ba244a572c8df10e12b8616e825695a710f420b4acf87621eea556c43d095210da555c6c30d792aa62878948954b03848fb881b01192a4624091f3082d2a3e45888f30d4d2a1618482a3047529de498872294cb103c328893c94c71434278496391ea25aa4b0c7990d861a824acc7bd0d861ae24abc48d08352556254848092a7237c278494fa3b2109a4a5d25d09052526278893fa442106a49ec6d9248d24ce249848092571b0c3524929890247cc20a491b891a105a489c58b09e924262568428815b037c0564053840e014a483c20524a1078e2b381e284db16e41364903840a4962290c5670a410cc63ed833091ef0d946f148eb86be4a1244ec7e524e11d3e3ee874e8e9b1f743a641bb840a06ea0dcc205037106de10281b6837b08140de47c78fb21f1a3e4c7d90f911f0e3ec87c28f8b1f643e240ed841203b23a5c7dd0e951eae3ed87aa843b084c10e421f8426087a079c20901e503be10480ee82bb081c0ae4159840e05620adc20702b51eb63ed87ac8f5f1f6c3d746cb8fbe1b2a03bc8f700ed219647b8864800722740014853913a214a420c89d108120ee44e883a904322744104813913a204a41cc8eb1071207e475881e902323ac40848e7927e239a471c93f11c5226649f889891f3246c49548519236214241bc91b106d23ce4998912903724cc40d48f192962422407c94b101d23be4a4892891db2524483462f920618ba306c8f90c19229e479860c914b23c4306481591de18323fec8ed0c190fb645383ec8a2f22941f64077902a01da001c7fd0005079610181e483cf080c0f340f1841203c2122c2150489090610a82408487085412141e9840607a224bc5f7092d026e04d851689ff1f8c27f451584221452227c211089d02461048090926b))))) (q (q (q (ReplayFast.packedGroup 6 0x342c17582d702022a8c10484d5062e133462e8927123e0d541ca88ab25060ed43e0874d0ac233f2571c3ff08120aec5e488c5175a2b8c76e4bad8c4e18742518c1117592f26313861d09461f8c61088c518212a2e05687e70fc2011435c84a9151629843468bc91cb232246cc4bc987fe102415d86270c3a128c3f080450fce1ae425487e50c7e3ba472f8d9d00de0aa42408c1d183e232490391f1043a105c21e920e95170ffc20480ad0576189c30e84a30fce1f9420283f70cb62a2c7788e631b420aa44628c1d183e0a445e44bad8cb610242028c0317592a2e34687e70fc2011435d8c9305ae2a2c0398d7c992701bc545c7e1008a1f9c35c84a91ca231fa056c7e70fc2011435c84a90c8603340568ee91b3a1a2c03788c5165639fa056ca8b015a189c30e84a3019a2eb43f080450fce1ae425488c518223bc47428da10d163482608c7e1008a1f9c35c84a90d1a1e6c6cd8d211cf92cae10a8c7e9517033432086270c3a128c3f080450fce1ae425487e31dba3664772868b0f3603460378a3b18fd02b6320864301a202b476f40d1997202b646280ac819b123465440ad845619043f387e1008a1aec35c86350c4e188c2048405052602b425e80d10272033422f8d84815b19042048405052608ac11386430c4e187425187e70fc2011435c86350c661f943f186230c2a0fdc08084c1003e0a7c008819118d2042c083852b06821cdc68b8829182232546498a8b015a2caa65cc25d0c861f9c3f080450d760af435c84a91dd23674345848d00de120446588c9239e47c46358d7504ee090c73f4cab8fc63b7476f8e430f3612342c78d009953123c6cd4c69808a1f943f086230c2a10141fb810b020e155c60ac3410e71225e009889697f71f943f18d0b0d36307a5f9c58b09e52fc603a848497c34a0c4524bc38a1a10625d6c7e70fca1f8c6838bf30cbe342a5b0c409080a007c68946618cc2087245dc6e711750d2e1a58418969f0af414e4ae39cb20aa46cc40e381c61a6401f4a619dca18fc7794a5d8032328245dd2070441222e00e8010909b01c4426487397322e0c0928aba90871c3432248098d1631fa3dfc7a711511b3625688bb257515a64a788d888431c5c21044fd82761dda0c6c02b087104ee09d818d1d55131631780730ff1063626286dd0db213f4750818d087a01143f187e1080a0fdc46283430ad220a401484390a5a198c1c387930b023a5474c868b0d9a39fc2468d1712911b3602282150c5e34e47514663808a1fbc7188e751ce601d43458ae68b5f0adc00b82368ad3196c3f387e50fc6189c30e8409080a32bc65488270d361a641488c151012321227ec40f04051316022822e848f196c0cc8246831b23143bb840f031a1604262813b1d55131602287e30fc218f43c986d90dba0e1c26287ef1d0113de1e487c889971b742ab42e9803a0ba2262c7451d450ba600a827700c9081600a8d80831b04ec022818d1de208143bb822f881e18f2102c6d90dba3ba43a28eec8333011420484050409063609d818d033204ec1738777081e08ba173c48d1d9d08be24680450c7a1b6436e8ec90e8a476a0c6c0450d163b3c3bb88c5081e39cc31e88430db20632103c8c51d09066674a865d0cc610f432d80450fce189c30e8409080a066431788d108fa12a424e877717e2081621b801f23a1080e02281b58dc218f20ccc7e70c4e187424e8a36831b222c765413b8fce1f943f187d70c4e187430a87671b4a038c750868902761db43b587a10f461e6c0c681b50ad2127467f8a371972167c2d2862f032a06640b788d1169e2eb42f48203040a0ba47644205840a1fcc23e806f098a4a02101c7e70c4e187424e8a3711f647c45fd41b58fce1f94313861d093a34120c6c13b1b4a038c3b587670fce1f940c68d2f0c3a18542cf87e50fce2974022863d0fce1f9427e84131a31063609d8ea10d3e3694071876b0ece1f9c30e8615031a05bc2d2887317c2309a0c6cea10cb6369409d80e3031a1efc8ed879b0fca1f8c311861d091a33ec764804703690636750813b040e08bc2b484cb0f421f5c40a818d249e080a117c48d1a8d081e2468e3e840718743b38615087a369475080e302761dac3d087a30406167c3cd865b008a1f943f1844d091a33ec7648d690db61c2400f84f70871080e3f38b59093606ea0c6cea102761e842b487d709961ff496988f50cc61a7c3cd8da501c61dac3b3843d0fce188c30e86150406081c2cf8873031a476c5dd87c10e2e079468f811f0aad081e09d8ea10d3e3694071876b0fce188c30e8615080a0fdc208810b040e06340ca8bbb184e0f240f2811f23b61c6438b8ca31a3e0d242ad802b01360042103cea102763694071876b0eda1d9c3f3887323b61c5c66384f70826330a101c9430ece187430a87150e960d541018d950b3d080e3f3840507fe0b9c61392c918d104ee75086891b4a038c3b387e70fca1f8c3eb861d0c2a34ec52f856914c2167c69886cd0bb6224c47d8cd502de243c35086a3099616bc09d8715040e2d840c682031785081e102839b01124a02101c7d704060f2494f413b8fce1f8c30e87670c2a167c69885af112605bc07185db0fca34ec3eb862323b61f0438c87171956349c2ab811f027605145718bc3040e0794117860c94c31f8c3f287e71b4a34ec5308a5f1d42) (ReplayFast.packedGroup 6 0x201442d43b58c4e1874750849d055f038c15740e78fce1f8c0738c1b18521a6461340e785461f9c3f191d3076900fe3bb803f0fca1f9c02280430cfe102433e8459080a039c462828e8817084c45640e7888e00fc02187e7008a1f9433e843d1d2a1a3446e80e70b761e6c2058e7e8b77189c30e803f093a3a5424680430fce01143f2867d087a1a343f18a3b1781102e10a8bc081cf039c223426f842a202a073c7770086011420792d50c3a1d9c74a86150b3e102c313861d093a3a54137848d01cd09be313861d0eee00fc24e80430fce01143f2867d08b219fc74a840904de0b5c14b8103076a221c0668229014d111e01f80430fce01143f2867f04ba365c74a403f9d4200fc2238777081e010c022863d0db63a8a2b0c2bd04ce090a01fc79b088e3a7474a868d008613f43bb80471d2a01143f387e1080a0fdc462826f05ae1ae42548343007e3a046e8821500e6476c63f403f807e1f943f18745195e33c438e842b1a55091e47f88cd2412485c123847c888f111c4628e950d1a01143f387e104de0b5c35c84a90ac2085473645619d2a23fc466848508fa01cc3e0444788163a5218bc48d1da9091e2548da90875066658284ee831f004c65040a18eee00ac014818f062e00ac0128db50c4e102400f81030c2a0fdc01481ff008601143f387e5080a0d2474080a1086210bc33e81991cf213f412387f1104e1c643c840a1862e00ac20283f700520d2402180450fce1f942b0867f088e02822b0c02b080a009400f804308120a4c3fb8cde862f010c02287e70fca0c5c33e84470eed017610a853b0656017218bc777062e111e2168cde862f08f40148317031f063c2188cde862f1024202823d003e0a4c0148e9507ee0d246b78215081210141ff83f71dba336c770868b065621e48e791cb057a09ba050ce7901423a020c8d1eb179d063e3f287e1080a0fdc1a0873a81a315441a140ad99a205cc5ae40598a961422021ce950fce1f8402286bb0eee231416b804300b203440568e851de2375400282150d1601cc2dd8c2a80b3016402187e70fc2011435d82d70d7212a431987e3081210141ff83f70f1e0a7c7788dd51cc60a8c345818f14c216ec95d88c9240e47c4487822116be106a0c7c0431de21a2c3f387e1008a1aec4628e8500b2102420283ff07ee398c15e8316815b189c30e849d0321016605686270c3a0162021c0ad0c4e18740218059893a005c15b8191053d010e34687e70fc2011435d82d7118a1ddc35c84a90c661f943438043000a10b42188b6103221a1439b818f1cf2371476e821500e62f12021c8c50eee02b43f080450fce1ae431987e50fc6188c30e8409080a0ffc1fb8059000e004c97d828f008624841a18315029a10ac2a586850a46210a021c409118a1014056805900260a3c3f080450c661f941fb8043182a1f8402287e70d721ddc21588c5080a0fdc1a487e70fca1a1442f4043815a016400386870ece23143bb8633008a1f943f086230c3a185420283f70e6e10e41a492b10c7e14ac282859f1052010c205c5891d31010e1ff8405063e1f9c3f18c83194a328c6298699008501663438767118a18cc02287e50fc210141fb81910ac219cc39b8059069220a437a4059808a1ddc21c86330fc21f9439b87e70d760b5c31a80ad0022111c462861d080a0ffc1fb810725420d0c052814f00b2102a339c63500221d9c2b0868703222314319840507ee31a433983430dea3a8441481091126039c8ed80e30e3234d2339c633118a18d4056801118d21f8402287e70eee1d9c2b0868703221a3435d82d70c3a0ffc023889301ce4a8405280df0ce61f062468dc88ce71f9c3f080450d760af435c84a900e6121446588250185063e3b388c50eee1f8402287e70d72063c6b98560832302b43bb87e70fc2011435d86b90c6a0a5c05380ab0ce6064469646878c4e187424e45bb85ce3bc22b0c635110a0042080c69b181d039e3f182af1a021db434340ad8fc218cc3f180ad0f1e03461c3861d0fc21f8c319878d0c2a16843f7878f06e616043f380450d760af435c84a9080a0fdc46282d701ce38c46da81fd0686213491f8e06815b189c30e84a30c2a02b42d280cd01a2366c7238ef100de1a342c78a350fe50346066861d0c2a02b42d2862709461a2c080856101a20ed22b0c0cd015a1582068c6270c3a128c06682af015a1f8402287e70d7212a43f1858f0ed603446c441018202190432180cd0c3a185405685a50c4e128c3f387e1008a1aec11382970ac2063c6554561918a1f8402287e70d7212a47258e8500ea2caa080c0cd0c3a185405685a507fe072431384a30fce1f8402286bb081210141fb82bb02020ed42b08e631c96368415482d7161e07f40ba8b728ac30ffc20482bb055e1f8c2c7876b1c5a30841548d88876b1f9c3f185ba82030ffc20482bb019a187430a80ad0b4a072431384a30fce1f8402286bb1b36391c778858f18362d3404182d702022a82056c0cd01590c5e132866c815b0ffc20480ad0576189c30e84a30fc201143f386b909521f943f1840507ee2a2c18b8ef11cc63684345806f055212046108c1f1176232218bc6e30fce1f8402286b909521a34571865b062e1e6c72e8c891b350c5e313861d09460abc1ff840905761f9c3f080450d761ae43f287e30fae18542028d071842)) (q (ReplayFast.packedGroup 6 0xdf414f4b059162233495d4aeb8a1e4062571c9790cbe2652550c65900562a82565c25715730a741e5835f13552a8e109821521c600ac32c882705a22a8612b835f05420f2c51aca35054105161ea8145151717dc0ff49218426209c10a90e31242298616886531492202c1e781ff053a009c12d8257066626aa524c5fb0bfa1b0251fc2b9053d269669989169243084c413821521c624844d24a35853a26ae17d83a304492696109821521c6267616780231337194c12b4921859e194c028829d10920e8c1e782fb06be089248fc51b083123de326868284a7094c1e582a091470ac414e4827842a083410582111cd2209c48088c51b1a358c45180e11b6e237601188869147228c10a8e69104e23146b18de50c4a0844105820d0c3e083c4ba8973022205544c58e0b004e041c0a4812f033d228e10a8e69104e23146b1820d042224046c68de51c6a228c0d488bb12ea03846db48c58422083c00e80151189228e108820d0046009c00e88a31b4e375c6fe8d831aba06a407089749147084410788a31bb6357c6d58d8702aa03844b948a3841a083c4518d7b1aaa368c0d481551335228e105820d039e26dc4518d5103523562451c20b041e073c4ce88a302aa35fa462c27700bd22ee108820b110d228e108820b113b073c0708976912721d420d4887859e0352442c487083520a6414885f90be36da43ad22109e5217e0398e90909b143c90c48298422083441489011b1a01bc74848298546393c108820b105212a442580db01ae39a415e80191ac6210e131824317de21d2414c2a310520a5c108820b041a18a430f8e9100de01d46c68e35033a001c64048299c9e100c108820b080e03540c980250032008c7058e891ac60a3c7348263105221ac5e748298416083c8ec91cf0852091409281271571209e1098e4e90170b4415047f7825a10a43f3c84111851f9600d92da8fc7193c3e687368fc31aec3608b3104ad1f5e046803b101e20623c5c68d0b1e12123bbc2fd11451c6e8e791d9084e1c6c12246f781ea004c44b80a5075e4a82343c10505ee0a72339c72d18150bae34d82ea8cd715cc3b146638c8e2f72315c1090a9a1b7c282462786da2272311c10f0ac605621aac3550dce1d2a175c2eb0d9518762fa83d70e661f522bfc3b10f7105b62bf836f02d9185618281048b77099c3348d650489165e2bf81688aa34a443dc866b0a5f2f743dd45258052154421d44fd98ae0562268c57f0ec9132e3208234829f1bdc31e414b8296002c0a744918dba495a244c29d079a0a7a206c9a7134a104c4d544098b86172428340c5904a20f40628b05025910162869080807f00fc64e43ff807e30b21fbc03f18490ed601f859686ff00fc1bf431d807e134218dc03f11ed0c5e01f9298855f00fc3154225807e1032103c31d07f20c6a101c531084504ee3f5841881cf0dcc15040e3815a2efa066cc671596044459040cb82ea2d02050cc3718721dac61a4047916a24b2022c8df1259010e20c92cf043d00fe01f8eab0eee103c343820301c60114311861d0a46005c7508e95008628fc4438d1b091a1f943f18cf919ee4b4462d404581c6001c3bb840f0142010c02287e70fca1f8c3f086270c46187430a840907fe033407382bb044a08b431e80150cfe221c36e81cb008e148c2348437095204ec3c982a10b02168415e819d039a07ac0658d1b19ed032e74a8ea10d1611f44658825019601cc062413b8c46038c1ff84090576005431387e50fce011402182250cfe11a43bb8ea101420e1c14b82570cc5039e74c8ea10eee103c02180450c7a0a7c1c3878b244a039a066c0cd1d29038e07185ba808f011c6ec8e191d420abc3f286230c3a148c554850f0a5a33dc20287171c4d038e3bb840f00860114071863d0db2188c30e81090a4a041c30a85a11d2a3a843458de71d323a8c912851114924862071ce0f008f1ddc20787e50fc6047c1da804701c604ec1038d2a8277038c0238ea102760ed408f8777081e1f9c3f28699040e3492173c5e907924a72071c13b1d4200fc173404782763a8401f82e70276011c29a8e9507ee0c5a023c52d007e1ddc071852f0912011c1fb8ef489133b6c2028ed881c700fc29684cb1d4204ec07185e11d2a124424487d711ea25ac3e144cb9a9a352c202c0450fca1f84944413b8c4e187424e813a87ef1ddc2078202840f010c02286230c2a080c265863c82770fdc10383b51d2a3a84345803f008a1f9c3f287e10c4e187424e8d0517f604ec21e82b71b4201bc20b88b1119a120425486b8827700fc3bb8043008a1f9c3f2867d19c204ec77242078d0e0ed4750803f008601143f387e50fc63414685869b07ee3994103867f0cfa097421e8c04840f00fc75083b50fce1f9468283f71cca1f8c685869b00863b9427e8c0504ca081a1fbc3b5023e1ddc2078043008a1f9420283f70c7a1b741a28c85118a20a22abc50d1291102e205841a876b00fc3bb840f076a3aac101c04304050ed63bb840f008601141da926b0ce50ed608f840507ee0d143398777008a047c30a86230aae231420783b500861f8c20283ff0c7a20a436c83191d4e1c5c64f92d118a11fc65a68bab02e632da3f7c10b0b3a067a3e0caeb16ea05ec5b8479181ea018237ac387053d19ce01f8eaa8203040463145bb8eee103c0508010888f) (q (ReplayFast.packedGroup 6 0xa8c150869d0c9e25ec06f808d102e23242418581103a2144328863706e621143e790ab0b1644944d280dd039a09ec0c149a5801600845f685070ade156a4bdc0db01b217f401087d5108a07ea429c2152252124c2548373000218b436186a5122e245440f88b511a2168c046848301be138436087bd10a64484207863d0f0e44bc2c4877f224a1e6c36d912a90a712a410a9129095a3f2406c8019180d138610a86470ca2449c36a9291224213842218a268d3b000410a862d07060f441c0912f0d7e42ac361858f134a1a92020c9bf01fa0ad40208001042a18b4891869d06e60dec1d0837d215608ec897858f002e3e1c812848f243a120c42988d28d3b1a7407e43a992f6265c34d89928717005413b83a88497008c32982dd04b508ce24d80e1082e212c01d4041937e03f415a80410c82190c1c584a907f20fec10a91292256449c14f824b074a0dec1d083a706fa0a4c855912f04661e6c00b89c51f0e09ee0d49024849703f400a821522520ad414f83a507420e9c1be8233225e1e6c1258f870936128451d424b81fa0854480805b193628b42219120808303f4320864307f20fec10a8005056a1f9c14f83a507420e9c1be8233049644a4897829322561e6c02089ef138a240413d8996875308dc1d4823894bf09e4326823713db001412c4921805610ea34ec2b5053d0e2e07e82b507160fec0008215124226fc89489ed00f2005c3f3829f057a0b5c1d283a1074e0df47e480a3015608ec119869d225e037c27186430186040c8958823005e015c3cd91f1136a287c4e2841b069e078a4f6c21501fa26fc8948921056a12843e589e7874e0a7a4dfc2d10fcd248607e82b507f626fc490823b0c824a4427084db09d228bc4f380a71312021c7cc848d1f25248607e82b5042a005c3f3829f05a21abc1d2837b1f0e248481249bf81fa0ad41d0829e924326fc0d490aa894b18c412c44a1894a186c25047cb8d3a28dc4f2869b14751a763e5869d0d3227ba3e5c9ed0d3e297a13dc0831f0d03f6109821521c603f43e5865704f60ab2425c813116d09ee109821521c600ac00e90ef1e421114109821521c603f43e58657124200ac877884b04f610a445c880d04aa097400e8f21004e2d1c83549cf888a105a490c84b01fa084c10a90e30f96195c12a802b21de009c83588270a5a14cc87986df0e821cf41b682a107a228d2425c213042a0b4487147cb8426085487182d1042643ec10a90e301fa2cc487787cb1242209c425827b085222fc3bd8acb0046009c00e8fc520d63c84329880b053a09544d582fb07a20e0414a86bb213a119433c81cf12ee273c01981289597084c10a90e301fa194c12d484b842643ec10a90e301fa2cc487787cb04f62b2a3e5c0fd1242084c10a90e30a5a14ec298906b21e6009c3e5427b8426085487180fd166243bc49084a9109609ea565c213042a438c07e8b3121de10a432988b9101a084c10a90e301fa2cc4877825b04aa009c00e825d04fe41ac5658f20968f2eb401e4b318cb233aa565d0f52032112c551c1550079093e2c48b3081fb084c413821521c603f41678aa1049d295633d8294849f209c109821521c603f41678023049e0cec32b83351699093e10990ef104e085487180fd12420b3c011888721f629541278257146a0f2c0284a578bda17cc284424f849e0a743f3825305fa089252ac9210426085487180fd059e008c06e84a906420d7c1ae833306c6095c83586310c6e19340b5853b21ea22e43b8874523e243e4387850b1487110c20c49f9859e008c3298acb00a103f6109821521c6209c07e906b004e0ce419982d116bd275e3268bdc8fcf0a841d1829c81fb2dc41098aa321de3f14490821521c6209c07e89d70a7643ec19d8657066a1f9c11282c5053a28d417e82b319ea25dc7bf80e11e4126a616282ff05391f9e490821321de275c29990f3042a438c3f3909d13520e8c4dbc2d1053926a64908213053e0ae41d78f7f136e06a480c47e79242042c182c37b0b32067207ec11f16e2084c55190ef1f8a2484000862d039e427413d80fd07de0fe41bd834521e20c142428581034216661d7829e860b084c8778fc5039e4274878837b1242232c46491d9106a2d1c299812321e6042c36f8505033a142c0d38119203109ee1098b6081fb084c7e281cf213a047c5b88aa321de0c8410a90e3104e000431683050fce14cc29d90f321f6042c36f85050676195c19a85090b8208942c085990b3a43c487e8485119e168c07e82c5133e15ec930827b19e903f6413862d057a02cc15083730f021ef439b8579055e03f426d86ba81fb26a44c480fd24c11f9e21487e702550c161098fc516e22a8c8778321042a438c4138123148610a445f876f13f20af4059898d09ba0c1452a8b7314ae1c941eb90fb066a089417e829c860b119418292911757194c5d54b738f7a0af4109821521c61b0c32986ba93f3084c5b8821521c60b444fc4b718426085487182d104262a8c877852d16e210a445f876f16e61dec190821521c6209c32986bb05420a741e583a305fe08941af833319ea41ac790812b175b055480c4bab850233d25bac6530d812dce296832104261ef4399872521f52dc61098aa321de2d867e284ad21e12d7e3298b4d946a095a598c48524ba13d2595c2d104ad2c861688844961f) (ReplayFast.packedGroup 6 0x18b485581cf20e2248c89289130b16236c466832d090508d62fb8ce8839b073414e422d92fa02fc4bb41f1816e02d44e341cd842a03047c3808b09520a8c8948493039a07c48908651004a007c35e8fc91e561b0c070828683e308540e680c11f0e44a424982a3011612a431684ad1f92008400c81f10d7a1b0c3528917116a301a0f8c6310c9e0d1c06141cd842a03047c3912909260a8c04584a903e244842568fc901ba0a8406c83cf01be0a1c36186bf0d7a17f40e6864f0fa907c610a91290c5a194464d86bd087a1b0c0eec6a51a2a245a060c0fd056e0a7407e80c1104e0adc0d9c2d503660a7a060c21501fa190c895823501fa0adc14e81dd05ae18b4000821501fa44a424688b1119a120c42788af104a0adc14e829f06e60af4321912b0c62022c2548fc9095a44840f8912f070e42ac2c59125124641c40e781830182069c06f890083e32534479862d0f361a844ac877e81170854000862d0116077489488b1091a33720d9c017056e16bc0f881b3047508a61d0822483bb08544ab912882db34a43d641678b1213ca08bc005053e0a7411b823b04660e840ee408b845a08547c3848f045209b4000862d09022324477890f23e220d440b843d01fa44a42508a2f011644842218c07224e0054144823705461a9436186470d01022e10a9129087a3e1c28580fd0116045c0b6827b000e409428d850f2256449436d8505042a4094795854b0a7e41c40b38155134d09ee10a80fd022e3cac32591291f0e08ec13d84db0c2a261c25e80e11f9109ee18489e5042a28dc3e5867d0d361d0c37d86ef225505b610a8f2b0c9610f4000862d0546023435280330d8610340b6867c822f192c00a8289003e08dc0318c09097a1452045c43d01fa0854893844d1e56007c8128015000209ec4f2823704760c2408b80df00ae022c08889a6822f261c030808302a6045a13dc01500020a8c047808d022a037c502822300c509b610a826d01f908b610a80fd045a09b6321912b046b146c812422d81fa005c15b88270b5e07c411d829f053a12240d9c3a1036508a6000862d152107761e681b385ea0892061c04101fa209c10a81dd05920b5416b82251f9207c47c3822d018606cc79580ff01c226044cc8233204a08a411a836906ce0c4c4ca897322561c640aa851b225a41c44c5864f0e721cec2a286df0a4d08a6114836b12fe25cc087811312ea262c2e681ca846708ec1b28236836700541428236818708b410a80fd03ba0b24413804105aa08940f88f87000218b415182972252030c017828507520c241b48367062640948958233093609ec3538917122a207c47c808f0dde1bcc0d981a904da269c47e89b484f70854895830922521e643cd912f0f26304c36e86e10b0218dc89691250cfe1444893804589e601145d44233842a44a431686c304661a94143891701be22d456980668467085413d40c3842a03f489482a3045a0774164882700820b5411281f11f0e0b5c7e482bd1e5603fc07089811332030c11986c304f60a1e000862d011a1a94410891881870004254849b0186023440b88228467000410a86b90812191c328864f011a449c890912d1032112c38e894e845b085407e81dd0592209c02082d5044a07c47c3834d05ae3f2400086b70d661ab4204823305460a5c11683a91e5603fc07089891302260c4c9897f011a0edc1c684c7103622c4177825d06da0a1c3eb89950cba449a177c2151cce25e4177844924990ea600a8285047108b610a80fd225207c47c384091f9218b4111822d06d20d9c189867f2256449c1d484a301be017c033801f087a4484366912289470a8c10a8f87000218b4046881f122e1a9c3cd912f0f9a44b43a28a39189226521d4c2151f0e3f2479580ff01c22b8c4c94233842a03f40f88f871f920a7c894823306ca0c4c11b8009002a18f479580ff0f0e03843da83a8846703f410a823b046a005412e82871e56449c22682328893113420b4409842a448c196c493225107c615b80170b5e0d9411d41dd808203f44138215053a0a8415182b1056e3e1c89481f1065a0f44112834d094628544fb83bf03ba09ee249912283bb25c410a91291f0e399c73580010c5a28bc13d8a452246077424084091196232431e91d9102e243c32386510c9e023404786a50d4e449c890912d05e216cc362839f084a10a429b83ed089223d2251c21522523e1c24d85f90d62102431e84a112dd10261e887bd06e608543168787225e1f5436b912b0f361a9c3bf85a312290cb60f8821501fa0a7489482b71f0e0ac415180010c5a0cb435d849b0d861a9448b88d10cd50cb610a91291f0e18dc32386510c9e449c89684e10d7e126c1968215225a448410a80010c5a1024838869d02d5102626b82150d8e14c489281090812128a363c001042a18b4214869d917a2334335c48122450cb610a89f5146e284c51e83bf0d8e1c6438e82bf147228cc44785730be619ac44c855b069a047c19644e1842a44a424d84e083e308540f8912284f716041b982150c5a1ef41e885ef0f1244bc3ea87810c9e251c35e890f125507c6254821501fa0a7489482b71f0e0ac415182a10082124c34e88530d7a1afc328864f224212b47e481cd07121f543d881f10bea07748388a331426049c4e841cd8c5a000410a80fd053a44a415b8f870926)))) (q (q (ReplayFast.packedGroup 6 0x82c04f8ddb033a067c1078ab30c4a185c30f8deb0a462b6c2dc850d036e04c44ae859f0ece1e1456f8115873e1eb204fc20f04161cec55e820d1566363408a81710162005c003800508060ff404f8e2b1b5e067c3c3877f1c02082c106819f041e2af420183f5025e2b740938acd11760d0204fcd8d0026358c107820b0e762af41068ab31b1a04540b880b1002e100c1fe8771083222bc45b880f107600f408d82ed072e0864562809f15b216f426781bb088e03ba08ac017041e083455988270ebe045409d475f88060ff4107875e8faf19345ed47cf904e1fa49038211041a2fa411084870f970a8c05447898c4a185c32b86590ab51e1e107820d1566100c10583fd029204bc3bfcadb0ee304543afc31515911d7631f87510d051cee00280071b1a005c009873b0062358a39dc75d104e100c105820d080e083c38e873b15e62c2414782950c9a1d7c1248147164e04843f480b11092369a3afc20d04162bcc10880d5163202cc6db475d88060844105820d080e083c6b08155006238040a3875d15e62c24147824901aa1d7c58c475d841e082c6b081551c02051c01884030422101c087875d17a62dfc147824901aa30bc3afc0b31b5d1d7620183fd06291cee8f892070832044c10f471d8222043c02147198416083c5b68121158504be312861f025d1c36108820f17aa2b340188a888d8f0d941ae82588d8b11343a28419093e19a235fc459003e10da350c06500be15c427382ae8d3b003418082f501b119ae17884d509990eb631d86350e121c3c1d68365044915761ad856d02b64c3c07845598aba18442ac4615881e186430d845e8aff104420785710aa514e605983c503d114de20786130c22117a292c35f05ea092414944e18bfa07fa0a8c01b02a1132e2c684f2898f15dc2b78438894b13c4251d2210831127e45a890a88c71b546399290889f195c9354339804e0ce412d442f8a6613c2206c51b0832046c07ec83b116d00fe12c83d306ba00fa020c04105a203f2116c01d002a08b41b38361094a08e2174c2b7053d08b602f844f05d108a6234843881fb03f415041f18b8a1ee207ec04105a203f207fc445190d03f6114804101fa10bc2008275053a0adc26380050046009c015801d01fe07c48418f971fae08b41b38361047218c412a422d9e7203844b98155207907c602080fd04ea103420080ff01fa01045b282750452209c190836306c20cd42318a6103e23bec77f822d094507c60f88fd11fba3f6c2258745145507c60f8849f09523da47c88f9d1f3614ec3a28770898f03f4020842f04ea266a251c463093e3cec7998f39093633ca24fc0e112e6261401b8978885f10bc14e44498ca61f82217c04101fa209c15a82b1044a0f2c20680410ca603f441382b5056208941e88229093e10ba0f8c44913a607c44bb4449889225f405f8988889302cc0f889f6885f010441380fd056a0ac411283cb04b6009c15b8277109203fc111822707060f3c1c083d1085e498422487b50946131c27085250dce265c4ef8a1f099626d2292c9c9134225fc2658a0089c326544ee8a1d1366132e05981211f59131e79e8f9b1fb6421c44e90c0894727fc4f989c713e2267c4fe81210dce421a224c04104b6003431e82290db6128c2248522894708a438687b90893186c177442f808203f415a8229085e089c111844904b6003431e84a30ec61b5c3b244a381fa0ac4114849f8c420bba224c6370cae1d8c3af86190af21ee4388442f8082103632982548453010407e88270c8209e4326842f0cfe10342248229053a1026158840884530b1414b822888930a7c15082b505620b34112422d83e208b2217c0fd0082209c4d482290812202a206c64d04f219041b4836313da08e2204c2b50c9a09e4320829718de095400283cb04720d74112422984f2190414e829f14be132c166835d0451010610a8041224506ce15b81b2863b136c18e43db86c608921d4c64103c10cb63218538863b1abc4519290836706cc14e41cd8b9e073217cc6d724ad0bbe94886ba850f107c27a427b8bde1e243ea426d87b60f4415042318f2608ae3cb86d90f7507362bf89e70f71037e2fc83d70fa9030e1e887d481831ae436082f9252101060e682d70081022e24784168083073416482bd042a03047c3808b095203f4000862d1f9212b489082d50ca2030c06f80b501c23cac00f8c9b256a10f4296848f082e22bc45888cd090601048388923224a1624556912f0a1a29948954041907a007c07e8015104e000406281290642054c020805f050a0892061c1cd042a022c7e482d5095a448416480c1045600a400f8f2b01fe030c4c2842f050e2634118897703fe183c2f8898f08d6127c4c340c3842a0b5407e826d01861904226912684db0d04475836112f200dc4b94231842a41c40938123130225cc1b08340845708540458fc9095a4484328840f039a0b5416480c1095203f44138c9b256a15c4227852d050e09ec1368ce903fe051424b81070a4a01040618011044a190c320822b04621d741b8427b8116183c2f5898f08d612744c3426d92ee0a1c413826d04f60aba143c21501823e1c26f832d130d09ee045821504f6263c23589870ba2067c0d0810b070e44942c4912e84f70854413831d130e1234894426d842a022c25691210ca203047c384a90002) (ReplayFast.packedGroup 6 0x82c53f866b05ca2eec3568b788ed30844105876902e629fc33584c917761aac5d947698422083453a866b09922d643558b528e2f187c1fe87670f72082c106842113862d743ce87a1100e3b9a210c1730b7e2efa1f5c20b041a083c5608173156d03b63ee835b0ada2f843a640e38422082c100820d041e2e6c5498cd116762b5c66787db0b7e0d6c2b6874d1282250c60b866b199a1aac65f85e7099223d2050c61f07fa1d9c3dc8211041608041068629080e083c0a087d901c622645cd8a9319a22cec56b85e90b7e108417882ed05ca33345ef80a1252219dc33c86af199e32d465f856d0066134c05a88a707d620140d480ec8843083459d861f07fa1d9c3dc8cd10b7e0e7c1058b9b0bd20f241078ad704222a4c3ec82010c52101c3bc83ed115625b44a292530e2a219466692910cb610846678675196a134c2b588a88843083459d861f07fa1d9c3dc8cd10b7e1da41058b9b0bd2083c56b821115261f6441382010e2e15b466288f50e9e134c264879b196a108465f842b1d69219610088ab124e083c56b82111526189420184d50cd622a432d856d0ec6333a3bcc20b173617a41e4820f15ae084454987d90c4a100c1008357069e0d6c1a98bdf18e2333c62c876d199a13543bc876310b61c543968cc124a633142af89628ef3196c33d84cd196a24942b588f48edb18a420386772521145e07888050a2d07a6090834f10ca07a2071c20b041a1de43b680e29133082c106876b0197032c5d0488f8a622f8a443c00b086e10ec21e852d09491fd63fa84f2845320a411448638bd615520c2c84f03090c36221830c90c3198c3ea485f8bee07ea42dc3690dfe1d92082c2fd02092156038800290a7085400148298872136421d4825842624d4185862f0d2b1a5437948238dba1e5a09bc4970aea04dc1f881688e23234c24242d3800e4aca163c2d3058e089221ac70906d21c42075c6110c2610ec075843488db105c2368424903f143c279481d906e21ba40cc01323c51f8601280d68f9f0b5c42247cb800e02923d4c2a904391e1e33d845e8f0b084410588dc8eff35fc0358da281a3100c10583f5041e00a40a380d102911dc63e692b881cf0af4073475f8c52189403c801308d23554226809e8e771944219471d88060fd41a2470788060fd41a14609887a097434145bd8c52187c253451d8c7e32ea27ec43d00c1133e21e92c4888f1e6c28d830b0de50fa671d84451abd09ee42f82d710520a72134c445013d079e16b80d483cb35741318e0083b7082c10781090f5106de16b82a082e31d4438541578c9e1b7c31e4001800204be3cd8bf4816339c46b38bcf1ca5027e31282110416083430f820f000a001c6c680170026027c5398a6914f602c4088810f152a2a1c29586ff0e0a1c1c3718a9b153a0d6c2b6839f0b7e055c097819f153205d40dd8d5f1c56216438e928304d61d3a0abc211041629ec1078a69041a29cc20183fd080e0fd40a48a97024638046ae871d04ba09ac1318cdb11ee3812058c2110416027c53d820f14d208345398d8d0026005c003800508060ff420383f51ab235146ef80b1036e04bc0ab8a951bae16e42b3814703b609ec0b881e51bb617a40ce81e7153d05c6108820b14f6083c534820d14e608040b884470f9e0d5c134839702b20b7641584f884f72184431924f105606f41f4815883cf1ccc13d41db87c20f8c27e81bc836f08441058a7b041a29cc0cf8a9902ea376a0abc005080636341fe83f5080e005c6ef80131ab2027c0db82631bc209a4108820b14f6083c5348157000e02c46a2820d14e608040978a950b72079c3e78397037a04c41f681db0a39079e04f8d8d000a100c1fe83f5080e005c6ef80131ab206dc1318de104ba09ac6f7864d04ae079c16e8da283cf001c106820b1b1a084404f8a7b14e605c46ed819d002635641fe8403002e101c1fa8ddf000a06dc134820f14d2055c30f81db12060e1c3dc8a9c836f08441058a7b041e29a40908a8907fa100c20383f51bbe2a04223828f0492035454180b91b4502c6108820b14f6083c5348149152e048c6eb409f800a001c6c680170026027c0db80b11ab200c4201820b041a101c1078af316120a3c0f38249028e2c9c0908dd683cf08341058af3042203540f38b1881633634009809f1ab206dc01883fd0806005c20383f51bbe001c002820b01622db414784470422082c267851d910e368a267c0731bd102c61fe8403080e0fd46ef821104160834314861f088e02c40b88da31bb603540ce84cf180a0a8c24e80a8899f08441068487052e02a2223c827042208343f48be9240e121c3e5821c836f363404f820f041a2acc1058abd036e05c40b98ad5000a111c4138211052e02a42438be8888f083c1058abd0422035456381e78166368a0dbc20f041a2acc1fe8d8d0806005c20383f5013e377c0098d59000a079c2dc81b683cf083c1058abd104e100c1fe840707ea106445791f1101e1fa401e80b104c6368c45d8de0836f082c10680071b1a027c6ed819f088e167400b840307fa187c10781b70dc60c7c3db8ac90dd62b7a0dbc09f041e083455981b710b6201442c88e310aa4b4c22384eb1bb6082c55e80070a3a180430484cf03ce0f9407744cf841608340cf859d1bf637a43468581041e2af441380b1016a475a223c007041a)) (q (ReplayFast.packedGroup 6 0x5cc10581bd17020fac1088a7f040207a41c884f910560fb402a82dd174e0c445dd81311156257c0bb882707fa187c1c787bb0e0a04cc5da41bd8402038c0b981e9072213e441583eb021e06f40ae4133822204cc5f4438f81c60e440b980a1041608342108bbf06621eb4373869b0dc62e0446387c0862318a4203867925210b7601984d305830574126c1a901e507a610587df0fba2eec3b68bbc837b082c0718173042229fc4ed83eb07fa18a430f840700662e9c0de87df0fb62eec2a88bbe837b038c1058173104e0fac1088a7f02ee000c45b8033021e0e44100820d07da04c409987f1082a18a430f85b925ea06f2071c3eb080608441058201041a0ff430f840715fa29d41dd80e316ba1eec37181e90df61be458f8b55071a0d4c08985671a8a08ac585876d16b20bc427c882b112a0574188802f0066085c52a8b44845700c417682dd02b907a630f83fd041a038c5ae87b90f761b641058afd0776270c1f58629080e2d6c1f3929116b208ac0f4838f071a2c4458f87030c7a0934585865f1d350936201840704460a4412682a083d308341088a7509aa0bc42b6835b0fba1b8c1058afd040222ac44f83ed128a217402a874f0cba197c5a28b0b0b0e07a405980b516361adc5a941e98416083457e89c3040207a41608b2f0b0a2c6a2c3c20d042229d41058afd0c4a18a42f385e303ae2d4c5ab80f1085600bc23345858806101c3598249127a0a42115c20d01c62d7430f83fd04561ee21f3c20d0c3e0ff43dc87bb0db2270c3cb80ed8c2e0fd4403886081c7082c1068afd0776084453a83eb0f320e4c0718b5b06b615b4076879307ce196c2c282e505e22c6c3568b588b0b15b41ad87db041a100c10083fd115625143a786e30dce0c6458f43e786b615b407687db041a084453a82010c52101c9488b5905e21354455924d12be1e6405083e70f561d14775853d8dba1e521f3c20d080e18a49488b5904161a643f8832f8c52187c24e40ed8fb608341088a7504162bf40508617040218a420383f51dde03b43ea81410bd20cbc32d929116b20bc4636432f8416083457e85e90fb6084453a8201065e2d6417884d5115622a44a287a50e9d0cbe105820d15fa17a43ed821114ea08043e4896712d625b494188ab0e9e0b943d28b1b11ea1abc2648b5281db1f6c106821114ea028410582010e2a03b432d874d1272251493e88ab05ca0bc458d8b590d5a1f140a040ed8e2a028477787db041a084453a82010c52101c9488ee316b20bc432f869b11562c2c58889450e960d5437188c7163d038e1c987db0f32082c1068afd0776084453a83eb0142189420182010c52101c0718793028203b494887630eca2d6438a86e305e21f144b2896d25ae22ac3d683530b6e2c7c37f8b5481db0284777820d042229d41058afd01da2d6434c869b0fe22c441978d79006600c45a2867b16150cbe10886290c3e083c19783e70cf61dd402f43e784220ff4203820f00ce01841448b22865f006400d8dd3039e38a2076c20d042229d4107876d0cea2c2c074c067006235e2071c7990c4a185c20183f501c61f543b086d90f29038e3cc820b041a2bf41f580a1041e1c9c3958729165e052c09087951c51028630b820b041a0fd4107876701421f54071872b0e52052c07480ed07d60cbc0b98b57165e049c705432f8416083c0a58b8b176e049470540ed8416083c0a5861f07fa1d9c3dc821104020834314840717362a4c6688b3b15ae331463887db0b7e0e7c09385630bc60d3c1e08e1f0f36388c3a89291199a0bc426a88a881d31d9c30b83f50faa1c5430f83fd0f72082c100820f0b0a16342c380ed06ea032c3ed80e902ea0f9c4398b990ac62294473853c81d31f6c105820f02960844100820d15e229c45928b3902420d3c1e085630a7a387c47488e50f464b3444f87fd01d2056a076c20b041a0cba071c0a10c3e0ff43b387b90416083407180ed065f05fc0bd8773160503b63b3861707ea1f5438a8211041a1ccc19780ed07ce05d453884d509922cf43558b3481db0dd42b6835b0c3e0ff43b387b901961f6c2c38585042208041068629080e03b447a865b12864a443a5879f11521c5c0ba8a7105e22cf238bc211041629e41788b9c865f187c1fe87670f72032c1ba861707ea1f5438a8717065d1cce105820d173e05d459f40cb841608340654717842208341f38175078a29c458b84d50d5a2cf21f3c211041629e426a84c9173a1aac5ca4375841608341078ab102ea2aea197c3e507c60f9c2c38585041608041068629080e15b407688f50cb6250c49292910e961e6c3658b9d02ea2cf2071c7670c2e0fd405087d50e2a187c1fe87b90422082c1008629080e083c07192910e660dd45cd8a9319a22b5c6678ccd0fb60e7c1ad856d05e213541978713259a22ac0ea81d106ef02440d4815886eb0844105820106ea0ddc1f58173177a2efc53f871717751cce1088201041a083c59d8b5d16b629d455b8b5906ea0ddc38bc7db06b615b417884d511560cbe4a289270e961e6c36540e38ece185c1fa80a10faa1c5430f83fd0f72082c106865b01c60dd41bb8717065e2d6c0b98bbc865f0fac38a8211040208343ee835b0ada1d3449c8941128a4bf460b88ab0ed203b43bc81730bce178c0e98a7516a62d5c19782e50d6e1ccc58a47798422) (q (ReplayFast.packedGroup 6 0x1eb447a83990ace2c7437f8b3681c7082c10680b502821f640568211012205d453889bb0bba0dd40508629080e083c948865b02b21f24065879312ce25ac4b685b11dde4a0c07187330eda19d40748b0681c708441068a7104020d6c2b6874f11ea1e9c26488ab166a0b943578b16816b02b4108820d012205d453889bb0bba02843128403041608043148407016a2cf494886ad0d521aac0ac8b17166a036c0bb80cb05ca02cc2648dc71ba61f6c3e686631b9e1d846e587330e8e1d243df40b5815a0834048817513760dd405086250c2e100c10583f5041e02d40718733037a0934592814b024238a43e6822a81c70844106817514e22c5c05984d505e21f7c0be85dd06ea209c100856d01c623d43fe8891124a4b4c16184cd0a72197c0908d0881c708344dd86250422082c31485b1168205640bb86510d62036c6e1865d08be2cca05ac0ad01220844106817514e213543ef89bb0bba0dd410086b30d6e2cd405a817701c61ccc0de824d164a2ce409085630279038e2b680e282ef08344dd83fd0c3e16c42d68b41166e044628c87ba81c708441068a7109aa0bc43ef8625040218a447a87fd0c1a249446a8713099a12d4078865b0cba10740178467166502b6108820d012205d453889bb02fa0dd4050882704160f941e481d503a20f141e08141162e2c9435681bd167a1ccc26a855d00621fe4583887b0492090474187cd0e0d0246105820d01c62e6c0488ccd015a0f241e281410d5a30d2056c20d01c62cec1058b9b144a18a42038091199a4a440ac80ad073e16fc1078ad70222333c2b6835b02ee084454980a1040206b40a085e90f9225ac4b688f5115613241728cbf0d5e30d20d6c2111526082c5cd82010d5a1aac61a8cbf05ca179c26488a8835717a427b416d92761d3a0acc3fd0c3e1ee433187ba8123083c0718ad70222333c2b6835b02ee28941068b3b04222a4c1058b9b080608041fe861f080e0bc426a816d015a1ee43dd86d902b202441cb839b035606bc62c8c1926221c0c017803117be088c482926505290566512820f15ae0844549820b173608341e481d503a20f141e081410aba30d463880ed005e00c42928bde8123074c26a82f111520fb40d681b100aa4bc404881cf02b1074e17881d282db0bc42b6835b073e05b40e9c1d903ae074c1f6805525e20dda0b6c39f0b7e1354178856d06b622a430681d503a21c4c04881a900a504460bb80e3144a083c56b820d16760844549820b17360284312840304020ff430f838f02220d5c1a7835317be31c462c876d037a33340a084d50bd205b43dd87610c4e02b438a8cb50b7e15ac173416d841e2b5c1068b3b04162e6c10086e30dfe1bec66080ad0b72159c0b6417781c628941058b9b014208341fe86290c3e101c3ef87d90fb6353c6668141015a4a44354852e8223038c1c8838f02ee083c56b820d16760844549820b17360284312840304020ff430f840707da4a3c27c805525e20de496b887f196a04445ef80310a4233040f487bb0eca02b432d86750b7e0cc41388ccd042e135434d80f3183201e415d411181c60e441c7817704222a4c050876d022213546664391944a082c5cd820d07920f040a081bd18e10e3e10680e31676082c5cd83fd0c3e0e5c1cf8c59071e02b2088c20f15ae083459d82111526082c5cd862504020fb494792f125ae0de465a862703d233042dc8567022222a40e9815886f34bc402a856b05b907a637186f9015a16fc3d6417784222a4c17682f117be1db466640e3814208441058201041a0fac07181730722276c53f81770c02182c30285670ac615ac2b68bb5176e2e9c5de81e9049a05041bc83b711560bb41788b6f06222eea1dbc62504160d5c1a98b6f17021bfc31343798c4a100c105896d12be1f1c38a87610dc61be41dd424d8c4a185c20183f50e5208ae3b188610ec107a610589db041a0edc1de8b8b037a05020bbc20b01c605cc1088a7f13b60e441f580a10806080410683fd02ee2dbc01882ed06ae07a40a0837917761f7c26a822b076e2e2c0de8bbd0cbe093498880f3021e20b45c0928310fe1d3c04e86e3075509361ab82ed0062082c10683fd080e01e404181a90f82057415d8847042e222404e422b86ae0bb401883ed0456015412643798422082c53f82010d561ab45d980db16f213242ff83b91a86145a0f4c3eb06ae0844105817314fe0bb4018839104021f641de822b11560fb40d4896d00aa03cc30187c882ef082c0718173042229fc4ed83eb0142080410683fd0c3e07a40bb83e3069e0d6c1a98b8b177a2e043b68bbb09aa06f40a083790e2a1cb45db85e10f8e25ac47a8421071f1bec3dd4379841605cc1088a7f0722189420183790ec6302c2108bbf0cb61b8c3d6895b182e19aa0dec6250c2e100c1fa872b0ec62184605417781c605cc10589db02ee028410681bd07720edc1de8b791716050412486ad17760e3c5df8707104e1f34777868f0d321fcc766438f87fa187c3dc87bb01da16120dec0e302e607a4108820b14fe0284100820d07fa187c0de82e505e22de45dd83110d5e1ab45d38bb3028208c426985e50f721f242108962837b038c0b981e90422082c53f839107d602843128201115613e41f6895f1056015416e8ba7037a2e041c78bbd0c4e1b8c37d842107771eb45df438f81c6) (ReplayFast.packedGroup 6 0x103c32c863c822316a430785a681e714ec21340ef8cae0cfc12d40ed86b61d32071d20b106a1fa206dc173163d032e47786f2816b1f3441140ad8422082c5d98aa7016630fa050c6df0a92142204fc6250c520fa4230809e813b18fc3a8867c812318fc3a8867e80ab1a2409740499c7a123472240338066082c10681a11c6900ce31284030422082c100820d07fa187c10780a1012201540bf817b155e29bc0198aff0fbe0bc426a8049013a050409e83bd0f721f24581896512d249f42d8839325ae305c3fe87ad099a15b4371865b0eca2c0204ec049041a024402a817f0422082c0bd8a6f00662bfc26a87df1372060410083fd0c3e02b405a809d0cd6249406d88f4813b024402a817f02f602b4024820d0422082c537803315fe13543ef818101421894201820107fa187c32d809d0e2a1f343dc8eef160616c41c9869b102a22943e092d725061eb437187651602197c1aa8ae9118e2bba04ec65b016a083410589b9041e2abc312840307fa187c3b18b0106b6197457980cb013a036e2d885ad1606044457c409d816a02b41068211041629bc26a82f10fbe26e41078aaf104e08041fe861f114a229c4158805182e057407986cb23ee206c06d8b030f76027428c8aef02262be206dc2eb0d32023a065c6250c5200bc23440b5841a08441058a6f104e189420186470ca2194c32786b30d621d8c57680db15ee2c0405b8dcf1b76370c6d9865d0cbe1c6c3f640ad841a082c4dc820f155e158c2b68afb049a2c02024c20d012201540bd817f0416176457b85db028226e41fe861f0d6201241c9838d16062bbc3dd809d8e06053a024c055012205fc0bd820b041a176c0a085d915ee1adc57683b90d62083c55789b90bae2bec1268b0106b60844537803315fe13541788181014218941008629249a196c32e865f15e62ba4215846701c6012430e8ebd04b6108c91e8e828067024402a817b02fe082c10680330bb617640a086ab15ed00ce048805502fe05ec05a80ad041608344dc8629080e4a440ac8b03072616c43ed821114de083c55780a10c4a100c10088f512ba220c3d686e3013a2bcc01980cb16021db43b080670a7a35e2065c6e304160834312861f0dca14ac57c409d8dc6082c10689b90c52101c94881591606196c1088a6f041e2abc20183fd01d20c445808ae90dce00c4176809d07562bba05ac20b041e0834557856b0ada2bcc0748b00815b0154105809102fe05ec10689b90c52101c948815916060e4c3ed821114de083c55780a10402180c26484d315ee2bcc35586af01d205045768b01077a0b941ad8c6c80ab024405082110416080410683fd0c52187c2038375015a27345788a7901da02d4399835b00aa180c26a84c909a62e745ca8b910d561abc2a8814116ee032c1e382e5073e31b202ac09106ea02d4399856d06b603b4105820d015a2bc42d9821114f2028410080550282176c47a860d12d61c4c96680ef0f920f9416e816d172200c41888b6a81df02441ba80b50e6615b4100820b041a02b457885b301da01540a085db11ea24944ae896b042229e405083fd0c3e2e74335813d0f921f0c3dc83e10e8a1eb4065405581da02441ba80b50e6615b4105820d015a2bc42d9820102661834389821114f205f45ca80550d5a2ddc17280b702ee03ba02ac20b015a05f45ca80ed01220dd405a87330ada083457885b3040204cc30692cd0e261ff446a88f5124a0d6c0bc821114f2209c3128629173a1c5c02a86cb05ba05b45c8802f08ce107425981ad8d161fea0bec0ed01220dd405a87330ada082c10680ad15e216cc100813311ea24940bc88270d562e7438b86cb0ff218bc3458e9082db4b3438982c08267024410580ad0bb22e5435b82a081c71f34312861707fa187c2a9855b0dc204243ca81110a0d015632d80ad0e2e082c5ce809106ea02d4399856d06b6083457885b3042229e44e680a102b219ac0658925123a0e7c02a92d702da0cc437186e70d321a6c5be8b9301c61f0205ac0ed041602b44e68091041a04cc0be80b50bae176c5cc824d028103b610580ad139a08341fe86290c3e101c3ef87d90fb62e740a08ba1252203b43dd417d841602b41068af1139a02441ba86250806159c2b1856b172e2e645c8824d028203a438b817702fa1d8c3b2885b0e5a1be45be8b8301960e6408783530786241a0bec0e90e2e082c5ce8133042229e432d867b16d600c40798055124a13320bbc20b042229e41068af10c52187c03c8085094e2e4a074c629080e03a2099c20b042229e4314840709aa134c5ce8b9101d319d494840b58122082c10680ad15e216cc1088a7906ea0804314840711ea2054306895d249e1c4c96680b5173a4a443b6867516d62e44176835705b902d6048820b041a02b457881790b66084453c837501420ff4314861f05e202d437187bb01960cc434c869b17261f040718b7d25ea288a071c20b042229e420183fd0b7a01e40798031063e088c5b540b58416084453c820d15e2209c1fe861f022a2e843dd86f90df62e5c5be8353072e0b7409940ad84220834048817514e2038c59e84d505e2082c05a81410fb202b42ee837501421894201820107fa187c3e4896912d6305c266865b027a1ee406585b111ea15b439980e90ec904f61fe861f046103a6371896525ae25ac100820d0b62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42fc08390848edb1db4843481d903a041c411d0ab0f4a3eca40ed0710f4a3eb240ac49b245120167d387a520491ff603680028b330aa449a41c5838a0e942cc47f588861aca113c6310016089a3eec63100161f723f8c49b00da2fa23f5c50f0a1a417a3b9c50f0ee5089e168829d044e095a3f2c10720051f8e2868a428fbf01b43fc47dd85a226fc14e825705f60aea3edc51b1a6d1f6643d91ca8f93121c10d47c78a360c2c1c747c580e234fc913923710e2121c41b821a8733146c18583988f871e74408865c8f83343c10f47bf80e21fea2dcc7990b711eb62218be88f5734fc3ce47a78e8619a23d2c00b0e4d1e8e132821e8f431a243cfc0410c5d1e76132887110f60fa610e83e91b1d1e4e15e8bcc8f231444412426d84da0e222c2c63100161614168878b84b60d7c12b478181ea017a3bcc0f501451dd608f810c8ee7143482c476d820e43023b4c50d20811d8e3e686ba8ec3163434492188e973fcc08390008e933fdc08390048e8f0cd412d4733823e49ca383c70721391cb62a281da818318c4060472ba01e041c7fd47298a6648c40b4472791761c5e31882cf109208ac55c80508e27110c7934707820e41aa382c25d00bd1c0e12b825b06be0a5237fd0f504ce438a1dec26b077910360aa840c8cbf18bc47f88fb116a23cc903865f082d1bee31f8fd68df30c2c28886e889a712343008b2c84e309c426946f395ca35da374c11b103a35da365c835240e47c4442821a8cfb19f430146bf888a247a35cd2231aed1ade22286b38a1a0ee2358c4450a1e0ee2301c6030c1e184c354c49d0ded1a1e07a800b000e1a1a34fc44508491a6e28d91c2881b111420646978b1601d43fa46958b1601d428887f48cfb19f42fd81fb079e034c1504687846204f609e80628cfb002c07a81e68cf70c2c28d811b01fb03f420d416582ca017a33ac51b081519ce287826b0cc305542268141109600f2301c00b0c05197e33086a48cbb112c1358aa28c4f14cc2144623a5221af210dc0070616086a306c2a30c170b5c14e46058fd60502301c0f523fa035c1ec81fa8c03317c45845ff8a1e110c1dcc41925d605a21a5c44304ca0ee41f4834a82d314cc213416582ca05a42be80628bd315bc29145e78c1e18642aa45e58146029c2e892a08ac717b4676417d805606bc1408cf504b205f42b145e38a9610e22f0c26504c63c022eec63519b1176e34588ac8bb312346154047808e1bc22ebc0a316c602aa2dec20d0422028a223c047088d14ae2b7852a894710bc22284a28b73088435385b791e621b22d9c4431a6d16c68e78bff053916a631986310a5d0e6e6a9841a86ab0d541cd45a79186109a2cbc68b0a31161e19d82cd04b516160058631137e0b44175825b054214fe1e5822482ff2d9c12b417b879616120bac6330c6214fa06dc17501b62bbc0bd8b8081b705fc06d4175963a31640ba8b7c8b0b0f34598453f8a7e131c282427d844a0cd413e82588acf17c40fc418f803a063a1ccc68907311576282855d0a110e6e1cd8fc48ac710ac60643ed87da3f6a2aec5c10a55115629f8455031915460d380aa8a7b0b441204539903e110c251452f8f9a1ce2294c58b09050f068f883c10835149e02085258d1622b4596452185a203ba28cc0750ff5145e109873f2446098c5e783e90cd913fe222841889ef14c44a944738c5e1cfc45a9219083611cc00144e1805211542a1843889a721c410f44d1891a11f2266c0750005132e2c5881e899318c422a8671055e17bc35c42878426123434582870c5e23043fc8479085112d62218158896733bc20c44a7888a098c20c834b115e0a8c8e7829d057a090a210c63507ff004c90d43ed86163e9a1f1c21307c613c21f5c263179e090c1f4c2a3169d0f9e2e082ae87cb21dc27843db83d20cc41ed81da87c7235c8f8839108350f8600f845908710f262c580750fe50f1e20d847309e50f160148438878714a430c852687830c2c90388ef126a1a7c64643bd843e1ba433443bb8f7a1e021dcc4431b1e20c420c43b78d16123420543ab80ea3eca1cdcfd307361a2c7ec439b86ee102a1c7c399071e106c45b88b3244623e434a8220871f1a5c3498221071e1bca1ccc21324121cfc20588f924461bcc34f82208727214c39f439188e211d43fa438f91f221ba1bcc68b091a329a143c62f11a222d4904921708fa0a1c20b4377891a3f621bac3750d1a1a247f243759fce1a2c7f8435b8b121a3490c435784ca110c02143559fb6146c7d3434f888a098c021433185722c3a18fc2bd0d810bb647084ca8437047449a81a704350bae15982c905390b9e03a8ae685bb01cc5a842c38d162f12160c64b07fd08b613b822c84e3084c3fc40538fba014a129c0130fc909361a9862284970b341294249820a1a1a120caa1166108c6009879081db15b4076409d8c920272048c649012104562df81148457008c570405982120162111c9f90495080603a878a83d31b7492a41db8dba1f8a0ecc2d116e907563288c0883a70f4c47540ef804e03ba0e8c02903b506f632c8920835f192c35f41a187ba13820c6c659031906061b784d082fb15cc339417786de165a04dc5cd013505ce2e984fe82db1c6c334415d8a1a056663a8531171d053e2c0852d0a1105062268418827b0dac0b44133876204be2e587b88227) (ReplayFast.packedGroup 6 0xaa449342cd8a4a0304490915c84fb231c494850f124a231c275811f0c62002c0868e911f2643c48b8917322ea18fc37a8845066245b415182b3057a19cc79a827d1ada448a13ec2cd04f924a60398c4c924f01b4441c49b0352220c20d4925893601ac91349218d5218ba48ec3b10f1d245642a86b491d718c4005848d0b1614a446488cf23e2485c20a8c4109dd231e275811f122a231c47588ab91561a2c81c48ab8c8641042869005008224744028d1d243223cc81c85810b1212344559044923b190c820903910bf1434318800b091a217a48ac9152031246621e84b389661a1a48ad0390d16084c24688c70f5a13ac08f810d032e3e9a485c0f50149241600186b482fb05f41f048c7818240da455c633070e1bd43ca82a3170d227e246868b0c62002c61548698b1621a244cc8510311031615e80c490bf01cc415caad0a5a10e421d843d095224a2406c58b048d1f76318852905cf0b9c464843d17d5065e00581b705ae12f40cb80dc8f5b18c43d2c00b00e630aa35ac6310a83002c35944578a82115c21c46b391c222dc2cb46a98a1e18c40058603916a237c2cbcc430831158629a89528a73001c2c28c8b0fb9132e00584bd036e228416b80dd079e217a09dc7430f7a1cda066c68b1155030609d80cd0c820104060869510fe226444240c1808204ec06686430c82158429c80c10d16123459684cb175e1b32060c13b019a010432086430ac214e4415841d10e645b48b887e311661d8490b9175111e13cc8b985810f9a030435a4561808240e481f889f208112ce30c86210d5104ee2cb80cd096640fc3218641008245e48c0916f2312042c221851b027642fa259c5610966123406686430c82010430180750f5a489c28d91828c070104259848d0d16165c0668641175e05a22b0c4b3091a165c0668641008240f43e1844300ea2fa2259c597207219f40b7811f019a190c320804122da45c4221851b08321fc425988af116e3e4c25491cf10aa3f4c15b86030f4a0a7479a8561224517fe03a858b0d1647ea2cbc0cd0c8619042cb91810fea46222cbc5970bfe460c8b6848d0aad165e81e84430d664102294c0750a510f8e879810920d504ee03a813a819b0f8c06690f687c703341f185970d2b421408491788b2f0f8c0668596899722cc90b84ca8b2f084c29cd03f0a1e45bc8428107217e162c2cb853910ed165e34a916e87c70f8c2cb80cd207e231c221811f042645e408590bf00ea13343f48be91186203424784250cba3e6425484ad1e76180c7ec48c790ee146c1099179021642fc03a80e3246e1fa49138f99106e481c3e443e387c6165c10988c687c703342cb8533042621dc28683e30c4d165e066916e89a7144427940cd819a43c434585970e0e41ac80c8075021243cc2c584d28b2f033402090f1120a43cc085859721391eb624687ac920b03348788533192e4062455c48d11552216841810922ed21fe83f810922d51c4603a84ad10aa1c42439d07f020e42e23bac16f0ee91eae1b187648acf0f3c0fd44e38c66159a0b4d0bd021645da066c0cd02d2138c345848d0f5622ac03a8213110a240a3d5c7ab10b321cc085810920cd1eae109889e89c705a483f81090f5645aa0b4c1690d16123410984e300ea21643d6887f0212421c31f9082920740ec0848ff690b3084c1e444e38eda18fc27186cda106041c85e44e38886300436688b5035b1e7440e4169842641fc8b88109020e18fc8b59039217245b42878443083222dc42a8fd306962412066c169019a03b61098596819b06b40b4848d0aae1b8c322865b0426001c3e1830b0a3619ec1038957244e054c45788b700de476441d922310ba047449a821b034e0a8c15380a309c612742d585c90b86173c0dd80cd18c221640808479250619bc0b580ed18c9155e29985568f8b12b45e389088c4f14cc31341ad835a05a23e1d03b050f042c80241ad842606b403a8899050e103643f810b218218fc85e416982d21eac206867c8f5714341c7830b207105a61098169120e110c33e87f10cfa05bc08f8e910f563e4c2c28fd30f8640e233ec8fd22d505a60b48902881b05bc08f821320720c2c28d88a3081a3e4c79a867d0f8a3f4a3e1c67d22461f0c79a47ab9d22084c3d585852245241e8b8863f22d905a610991710c7e45b42218169117a2304038879d1fa624163d29122920723f48b591710c7e40e42ff916c91fb042c85c48f785fe32c247ac38305411ad63198c2281831904318860f0c36030418e86b48c4f18bc46088df0c4e13d423c87fa8fcb1f947fa48eb82de0432474c47709e9202e1b9880a85030a044ce473382de1cca473c4ad00d1159e2b3925f03421e5a2c2c5850fb9239683686412119238e7bd8f1f112e3ef246ac44302d1231e22185330e5222f423d830c917b477c0b448ada012041c7fc48ab80ea162c4a588a78a1a2fca451c49b01fb03f4905489f8a1a0de2143c533050d2276460879c91331a2c2468bae912b413431f90489113010491348858a36489a441cbd7011d21fe8bd863f22ed21de8c0863f231121ce8408107217521be3d28fd490db17ec0fd4865895230f2430c51b01c521767b8885b82163e52424c49b0552023a423cfd90f4a44a23c8c92d10e21e42418c57100c920b618591889057143c3b440e380da084c18580e2904f)) (q (ReplayFast.packedGroup 6 0x42407191788c0b143c30246958a1e250c066465f835221220d3c043210a010c83f8823019b033402181a720321cac4558902819b010c0d389032032190c820903f019a40e20d3c043034e197c4134687820e42fa32fc1a70086010434a82278a1e1a5c8b741a7808618c40d38107044e216484e850f0c861db444384bd21721ad47d94227844e01042878631110e197c25e89151fa5089e0d380e380820424005916b00ea038a0d3c043034e1c1c321876d00862164439868b10be248440e41a78086069c113865f11c9089e1f186411109069e32d86fb0cbe1a1c37186450a1e197c0218227034e41d4038821512091a1e02186868df7010c37d851b008641fc3c8c68b0eeb255c38bd1f10e0b010447d46fb87c6190c84346e990560f1c31746b58d16217a343d06d0c86423a09fc00b027d19ee345848d0fb9197e345850f11d511de24d82a90cbd09f627a9221082d04fe25e82d7114204fc06e41a7832e3eba07ec50f0d69010e0d380430c8603f413e80c108ee40dc8b19165099701d41bcc51b091a2222174c215244d069e06080fd22b9010e07e80430f2103f60d380fd008643da0d3c2e9008643c407ec1a7207e03f408581a706f2190432180410c62002c8c49181217e146c03a84cd0c0a489c45b8f3b090e123c20c8f99087a0adc21b829d112e12a415e80691fb10de68b781a7834e0ba607e8041091a1a2c3d6867b021609f408f84cb09f5069e81c864322e209f433e851b0082047c00381971fa601c40e78925246e489c7c98851090e0adc17480ab06e6069c0c140fd84fa40ec021827d21e609f48bc864301fa085413e877522f6146c1bc867c8cf701d444f45398656410a27dcfd502163eca206c44d17d103f620684fb04fa03f408f85391f9a065e0cb84ca8a7309f4020914b0d1612343d680fc89f703f4113804304fa395429e440d84fa44fc113804304fa43ca07ec27d018244cc13e80c10086089c88040e38c62252a062c30b0a3603f2021c217023e1034021816f09f6031437487050616146c37d80e300ea1f0c7c9867b0a723cd233dc6e3042e03d433d84870dee186432284590d0d1c1606284fb008605bc08f84cb1f4d1ba6021840d0dd201d437d871681fb123c07e467b8a360c2c00580070cf6226c0a987048f871b8c1aa4717818a201237dc51b01c6146c18582130016001c3fc80030fd2489c43888b7106a121c6bb84190236086c12e843d02a6055437d46e9818a3f4c8918e910e2d031627d8043081a084c42a8071116e03143e186e912b240fa3e1c2130fd220d43fc88710016001c185851b01c635dc9138419023609741318487087a054c10d86fb80ca3bea062c213008601c43fc88710fda073c27d863101891ba6109804300e21fa441a87f910e2103481c851b01c6489c3e48f9289f7010c20680c1206e211c27d453984c6055437444fb8a36084c06080e3244e1fe43f48f91090e21c441a821a80871034371821704fa047c06086310f860c2c28d820708ee1bec11e85390216010c2a484fb21860d1c1958c4e8087002c21c843d0086098c1328f1707c205a229cd0bb0f8614e4060847710ba065c7ea485d80e619f237dc27d10ba042c71a86fb2155217613e8e97224a1bee060853d08ed14e628d830b04261fe43f491e9244e21c441a8487023a086c044885c88ef42dc085915e881b10340b78213023e11dc29c89070df61e743fc807509963f4a37dc16f09961bec7ed490788ee08f42068213042e03044a087f9108f01d48ae4585889a2a8a29cc477047a1034109821700e21fe43ce8941120e21da23bc477108e16142068823042e14e223bc585081a084c3188071039e1fe43f68871018b25548b784770546087412e80c5225125562c2821712b214e629c91228b0b085c06091211d121612483c959120d253e8b2863f22c1176603a85d888ef084c038923710a2073c14f829d06e60af40c4806908d611dc3d640c58016096412b8321018925362a4843a929712343458c2a904701d4005868b091a084c3188c2a881b084c13e811f018218c400588231296103485f90b70cfa1234345895918563ecc037885d0f3a22d4635841712323c5a4a5c823042609f408f80c10c62002c085894d12961234345915f081a25646158fd500de21743ce88b518d6105c79b843d046210e42ba8686929b042c8bc486f916a23444aa84169047208c855827d02164492411c94b10de253c4118959217d21be4a5810b129a256c13e886e92b709f48bc895984261a2c24687ac929b09f44a6494f818242da4a6c10b042e03047578584929709f433e4943842624121e3c8b511be0f1a3c8c0c121dd1806300841a859b084c3fd427d859a250c31888870f2209f425e8fd8928709f44a149478082000a3c8c2cd0f2201cc13e804100061ad44a1c50f207d231e4a988b51a790fa613283e88f2309f48b742cd84fa03048b1427d89d6231c28782cd0c5a1a2c344827d12861e424a2c06d1ebd250e08f810d22ea065c1c38fd305d224947c94791859a1a2c060915c84fb0b34344868b0c5a231c28784eb023e0304086915d21e245d435a86a90a72065c42292430f22448c7e982bd179a09f2490c21512410666005819892830304890916521de18fc3ce91608333066423e493b854624e615e8d6c859b010416688c6924f) (q (ReplayFast.packedGroup 6 0x3b681c80ed00710c4681d86510086003c31e87490072084c81c868b0476411493586d90f66410a13ec00b055a0b4429e827d0e621cbc12b86bb062210e21f2c48d0d1600e410987a485cf00e410985d8850f01c40e78077246d09f6005853d0e3a0ab213cc321029508ee2c4848d0d1608ea123c071039e226491b423b801608ec254847d1192233c8f89217082e310427a423b801610dc21d843d0a5a09f2114c3090b71065e5e6853507c9046e7c98e91036500e632880388233430c0839088819b2f645e680b9000501de3bd812c807f143c2a0403980ee065c0668039007e046c08c85270452041c20642299bae14f208dc041032e01dc066803f0072046429287e48233065c03b80cd05ce00fe01c811b000e002c0218199098a00fc343850f001608a48468107219900fe021800b000e143c08c823b007e09e42d78d928477010c287800700160664143822984760504459921709e214b411486250a79046e01c8043205241d42878107215a19c408cc043000e01b42504039823600e41238118881b376c29e4247800e002c0218199091a0104343853d099e04fc6ac8def0efe103208cc48d0d16010408c850d2062299400582468a5301bc7b74247848e40d208dc039023613166f4853c850f3b1429e423b9ace14f20ccc8c5050d046e814803980721a2c246811b023e010c007800b0d0e2cac29e82ad05a209d41fa834508921cbc31e411b8a1e0466021800b000e133c09f882b00e601bc7ad40398232046c00580410d0e00e208dc50f00162cac29e825d04ee19846b341198d8e143c25e8fcb0086001c2678f8900f7010449240398a1e010c00580071d8a1acc1438003102620ec7a381550236046418482390476097415b803900f63e8a066c19700160334262901d0e961a2c2468198898b03340cb800b0a1e1314345848d01c61b1c41584bd00e61bea262c0770e550b9e246868b001606661738528819b033403b8007202e14f416884070c3e18a41fe820d04220a7424e8d0c819b01dc0cb850f0e561a2c2468b2d116222cc4669217033216242878043001e002c554882b0a6a01cc06684c51b5e14f2395ce530a7a439a374c6d703891b1e28788868d6b422c08390c48943228c5428882838b1d4438740778d8e08540cb800b00ee071425088ad0d16123435a81070dd2091c80a46e9820e12343458215001e18bc374850d127a4042374c00b0ed91ad603b81c5032e1b1c25088ad091a1a2c10a86b50a1a3ff4374800b10091ba6007893c8d6b01dc0e281970d8e1284456848d0d16085400586e88943128410a85248943143c10a8043000e221c2508107097a3edc49284cf1ee9128610a8043000e12f47d78925099e3daa0e2c6c7042a065c005872b2072085428780e3038a1d848ba41c58a1e038c0b784eb0086003c49e83c31d2206cc2508f93038a126c0d48b4880ef08540cb800b0d6a01dc345848d0f861f6c402868b042a010c007873f248649ac422879320851f6e0cb86b500ee1f0c246868b042a002c3ed8805a08a091e2c482468fb7065c35a80770f861a2c10a8043001e18f493586d921861ece3d990408f8701dc34587c2835704fc7ef4077a072010c00787db0c7a1a2410a850f0fba45cc1958535155213c424d88d911c220f48e7893100062f648e58725035602e403b896a8fbb1b748ba47db8f8640e2359c50f0d651f2622682670282212c55147c3842a1c1a3dfc2b704751ece28685608d8f1b1c80c472b8d161caa3d6c7510e6d1db61e3882a8e5712344064529891a14a2383c50f0016231c31746fb9f56041c7d846c7832e143c10a8887097a43c44948fc48d6b1ccc0cb46a98b1e120a2ecc68b0bb104ce38781330e1519ee387870b0f66148a143c38b1a0609dc102825904720bcc1e986c70449069e33d81a7050d176600585d88cf7003c02181a70cf6010400585d920711a5625e81ae8d0f09e4595403f98de09e411c803f046d19c673881b31f11065e338868b032e40e233dc68b0d1216f48284671832e40ec0cb810b0086003c81c848d200a010403a87f30b1e41142dec6e124b5065e0d38043032e18b4344868b236a441c7608a65027e06cc8d88fe11f42146c49244cf83660adc2de4197899e069c0208196898b002c45d82cf0481065e262813f827e065a262d16b098a13ea280c2150f7d133e32881a7099e1a2c8b544cf834e010400585d922d5069e32881a7035b0104021800f001623f434581ac834f010c00781a70d121a2c31e86e122e9069e021800f0c7a010400585010db610e40d39171087a1f6a0d6c48d035a140431e41ad899e10e20d3c48d00ea2f42066d0ed21d619549354043818203340219036820301044344043818203340808043020e42da021c0c10086033483e4101818203348b180c1019a010c83e810922be03f6287915d01c7162c03a868b091a1802066c043019a1d24066903f00860334481800b0cf640e2066c0cd01c61a1c06680432109033602180e310b2143c27580cd042e18c400581a70d9a18fc10383c30eda0c2c1e088d701fa1aa42789223125a14b449a8c8d08720a8c3388100834f038c02188730086038c42c80cd165a22d40d380730359069e02180e310b218c4246868b0a1e002c41540e3834e038c03a80710d69038e34a80e28d6b04fc7e940e3834e) (ReplayFast.packedGroup 6 0x2fa2144c625042218a4107800b0006018402f8ed3051200e422f472780821fe238ec58106e600ca14ac25b003a0a520efc64103bd1c1e2b785cb055d07e61ea814d03f11bee010814c8d9b006c0a345d393aa00420e4c3af012a145430d81c88a2b025428a45bb8ba61eea141c341068a195c12b423785620a0c11b45b387020a8228fc51f0b6514fe3a2844d0b750ce61ae853e85b70b6c19c413f827e0042363c64b0c791ace2e085ef055d09fe16a827e8cc3194c33046718ce242a48518589214119c693d858f0b1a441a330c9a90d7519360138146834f069c8a890af0b1e44fa0d3c1a70b1a162485641a7834e42d2316c62d18fa40aa316c51b0a1e4532313c2fd012a0aea302c0d510da03622f8c5d30f6d16ce36d85068427084c2d945838896160a2edc06f091e120a2d7c5ed055d13862ed891a88eb06742f881a2865b1954196407f803a01fa10ac2150c09118e03987c480031a2400042c180520b020ccc01d033108b6200822c88af196c3af404b8c7e012a227c63f0ce1112620881b4885f195422b42ad8ca60ab2118c01904610f9632584e087c3192c1f042238f0a088a1e0c01301ea0064031438b8d162ff218ecd49112d0b6620791f8859f0b444cd42c9863a1aea13fc2c9044909de1818462845718742244119856e26da011c65700460b3c45d87470231089e00b84ce82fb1164341417180461c9a08dc64d02f90146011864d00a1046611582cf05b228d207ec34106be1a12076c1cf13b5038e287850d2099012e36b81708007038c00187490a1e03b4330804b0086003c07e86cd08861064459921709220fa408c40fd81c6000c3a480ed0cc221cc02580fd023214c4554848d104d03f6021800f03c1038e02080fd044e012c07680430236143c071915d001e09dc227917284ef14c427888e110aa06b67e98e910445046e1138869207103f6113804304ee143c0719123042a205408d804b01fa089c13b850f01c6448c00790f1035a0d2c8b9916d0a6213c446b83c10d6509de1139039204a01d42c5848d0d16480a07ec22701da03f481b42278082089c81f424ba2a612d48ac42058cc64122028c8bb059e0144115829d070609fc4d5407f8716231413b82050562092a001c4750a1e16bc316807f0a662aa41c8800f0086012c21788d923b223548b681e122e613ac076811f0ab2237c47086270dc6000c1e190f107ca448c1a3832b1921189e00786b28b5f01fc23a850f0a6606ea23ac07f009611d431690390b5e189c81e8443117a11ec3944627801e198c82045af8c5a14341c8855688eb01fc81c839d8082189a03fc0ed206e457403f862d08ea16ba03fc0ed206e143c03f91670a6a06ee278813191be1e7a03fc0ed22ba40dc287804b0086003c03f844f224101fe10a8472800724b4911883b0426143c399804b0ece24d41858825191a04741ce85bf0f5e257409881bb00fe000a35ac28d06e11ace3319170894301043fe41ad8096010c00784908097012c0d686b30d6911d6287847b08ea1282359c1ad208a143c07691690a6601044a48953072245d22ecc7430d0506b602581ad0bb2143c020835b10e5198685b810720f918be2b7873c85b30cec16c825a8b7316242dc41ad8bb2143c0208661085e237c0d6862e8d2f1a248b746618a1e010407686610c5e1a248b14661808203b43fc83c722b9092e12582248bb3198402580410e9240fc3448627207103364209243019916e643a895687d314c4278404b80960104822850f0d2e45d20d9c413083e11fa025c5d9009606b6344868d22dd012e2dc858d0082213402580410086379480c862f0fbe06cc7b1404b8b1a0104426858d001e40940d6920910f21cfc8209217239e488c025853107d2410c403903c8bb305bc2ec4687808206b2338c6d70ea21c222ecc00b137e0b4432982a10bb2096a1f2c64d07c916e62dc866181da40da2ecc3cb071116e6287804101da1d848b140ed8ca203b22d7c0030a1e238445b873f103e11c420d459780e601ac7c945618a1e086e020869681db00e42cb918b0ac240fc8b7850f0072010c00780750436462494b80ed2319086e2c5881f11ae47c490388350a1e00e474f80430836121c2478f990366086c87b4561807245bc01c903f0a1e42fc08390850a6a01042d7918d0d1a15822d7c50f09e2235c9038e9f0086003c94b86f523120a8c49a8aa921ee123c0d98f9881db1a340764597807240fc01c916f0072010c007926b231a010434687068a83162c5f843018602040a292d22d09e113f60a984fc898b139c23444a1927e207a21bc155025510362478f8c87cb002c0038ce283571b5c0d54311a20e1a3488c42e780ea01c47f0427da19e01cc7df40ed81da221a11dc3090f4e1c3a0e2c50d0b2d06b62869218834f162c8a3410d916a0502076c58909522f9a01fd24324460fa201cc651034e06b408680ed0072084c8b586c7007e12f442a8fd2835b0b9c086c651035a1944086916b07ca04fc27d41ab8ea2071438585cb0a45044e00580070f010436328803901da0c4408981ab2246084c021800f0c7a00fc921811f021a1c1c34487dd22ea45cc3c98844835704fc0768043001e12341f2823b155206ac29a926b1fb9044e188811f008609f4089431190b203b401c82130a4a21ca076c311021603b480243118622)))) (q (q (ReplayFast.packedGroup 6 0x377c2468155157d00d60388d63006e2f3c01a848d1ce1038601b8dbd1b5e371c6aa8075091a00d2058c1d7042208341b9827b0eda481c018880b016235ec6d980a912020a8c0298278816300cc13d876d240e251c45b88d30c2e187c0b785a10dc2084410680e101d2181c05482a300a60a6c1c580b0853735c472d8bcf1cf503a6070803304f61dfc8e786170c3e05bc2d083fd080e364c6c580e9057a0aec14d40e98dc2061c5e687e900d2367c6c884a90a921dc432787cd086603a439b40e1830e00cc13d877f239e185c30f816f0b421b8407086250806084410689011b26362c15082bd179a1fa46cf8d910752152432787cd14ca1d9439b42938e6a0d22147c5890f4d09e66d78bcf1aa906160e781850ec1075e0eb8e9084d3000c76041d784f6075a0f3c0031931075e0f38269091a3a7a0d8c211041a02a40d881d7014a0a5c002880c84d31d844668ea90d1a120c105820d0b0216240cf810b1d2d093e346824e83cf0fd41fe83890c2e187c2d2803283cb142c30041d7865e014a0e8c06d0ffd06c61068211120100c6108820b006200640f340318f9600c20c4c48d0f49052e393879c824f01bc3458932806300c40e880370422082c46e81271c0a052c01881891d12358c2018407075207941478445006e387c314861f1c2612742468be4824f3a246b18445024d052e006814a824f06247448d630422082c46e803708060fd40d881d70682049a0ebc189006e189430b8403041608341fa852d0aaa1fbc1a08403080e0a4c108820d08ce1c64398890103ae099c74d41d79c5e362c03685a683a318a420382d70f9a193c17741b18062062401b86250c2e19240d881270aaa112416b87cd0b5219bc35d41b18422082c46e803708060fd41a041898c4a18a423040319ac63a24108820b11ba00dc31286170ab6212c43d81870062209c7344031830e084410588dd08060fd401b83491d4a0844107853b151a2b4473480310489061e01b8e0a8297084410581e681c3185c30f84110b4103469038d76815b098c10f408590fa472a029c211041a004c05240378422083474880371b1a15346db807300a63a242568085014a121c74f868b0fc24aea042cd8d002609a46b140539d2215346db80730416083c0e880291d2e014c0a488130a5a20cc71a405383a23a5c01b8d8d1d22041c3038e35090e201474f40379d22185c30f806f006e041c0848de51c6a3a5c2d0858b00660dcc3864037806e15346db403780a61604748806f0c2e0844105820d0c52083c05780851c6a0674409838703a23aa474484c10d1a12b42318485029605244658321004e006c8ec91cf1cd2358c12280e1006e1092042c0af00a63a4430b86290c3e05bc2d085a503a213040e88e890b02100c10583f5041e0214231814b0292009c734834304f21f34327831e810b1a2c74f40539d2201bc08f82110416083c019884d06e638d40688e69004e193419f88dd02920c847528db70a5a20d40e88e970b16244c46c88db1262213c466921d030e06240d881d705a202b4254847f09160214391805314d920d6107820b01a239a401381490a5a084446e8db71d2201bc41a8e8881a30344748454d8422082c16b819281a308f40688e89109a38d41fa83fd00660e241b9806f0806082c1078de510a61c34461858b1d2e2fb42a6852d068624240a380211b6d217628788889067162c428473190ba1cc473b476f917e1dbc419485d84c6099c72b4037806e29aa3ecc7270fb109e613d8581095a121413c88ca90ab47643a344638a5a07442318e8884d31894314841d04d1214642084f48e1b4874427876084d3118413444678c4a100c314840708ce0a4c3864815895a2054211484d841608340cf484b84f61c9a138c26304e1211e13182429083251c47045a7928e169a41ec0070c2e082c106861f006606742d0483b891e1ffa093c20b041e20ec5668abd024e2b7241dc83b18f2048c5c2483b824a04845d24835895a1cca415c53b0e65209e1958ea4904b20cc411c76f0e9509e6105820f23b2473c21491cb0a5a09e240ec425102b251c46147e1919a1d823e5c211041612f43f04607842208343e540ad8422082c30380ac9027185c105820d0c3e067c0ce83870b3d203620184071861202620183fd080e0fd464c872f1b7d201634583c88fff146c44447fd9b46372c49a851b0ffd160e108820f0e521db421e9207161a019a020c0410b051fee020886689c3010427044f7808213da3f8c0410fe111ce0208472819b010406647df80821f7a1c9c04107250d6e020835a8a33010428c428780820a1a3fcc04110291c46020871088ef010423b47f380822eba3f6c04123d11fa602088e68fcb010469f47dd808221521e4c0410791133602084cc861b01041864055808201521c8c04107211f6e0208bf48f8b01043fd42dd80820b723e1c04124311ece02091d68f5f010440447a780821fca3d2c04118551e4e0208c7e85870104161478580822e223c0c04117191dfe02087ec8edb01043f44761808247da3afc041246d1cfe020873e8e9701049044749808223fa3a3c04110f101a602080688e6701048f0403580820844105820f17d21fa49038bcf043a36cc7028035006e073c533419180820642123c041048d1cc613582671c991cbe0208aa48e571f5435d47298082) (ReplayFast.packedGroup 6 0x2c212bc65300160ab416889b704ae1e2c0c382a08f4f19441e247a58be617d43604131826213d23c4c51b0e190cfe28784f681cb459407290ee822b04542df833e86ff0dfc3c4913b0a66453a3c4c5350a7644ca04ec44f12c2027219dc6550a9210ca19ac33b066a02a23bec01305b11dc6012865512991da6208907720ea1da423990750d1641e23b4c41120ee143c7fa4763804a326a3a7c01901ea181239ac06f091e1e4a048c2ff0121055e2088156819f104404d8387108a00440d280cf07b22a2a398c4051ffa143c849471d84d60ce214ac2950521161e00686390b0d1c662cd879688eb003c23a471388220034007840f0ab217dc0a340f390aa03ca386c76920751c1e30986210aa91bfe03787a68d730c2c5d482650d7224ba372c06f0f891a6e221891e813f18cc04f44c989922ea2242c0750b1e1a6c24246c78c6218dc38746b389b2139c06b46a18a8a153c058469b899a234a2a6c4430a9a2ec2211c44508da108c242852d0b0210642858502839704e441783a503950a0e346828281830304008435189760d42292c5350a4a2f62337c68d095a0a0a335c43d188a0f1232cc50d06b5175e78d848d1e3d0d66221835889ab195c13a833504a9133e24684d485ef110c63a4103856e133c14e86350086004437a83310bca031c17b85d70206186c950464d8dc2104465d4319868a0fbc18c462f80e61c9a314c007000a189632a85490c3f142430bc5050abb10ec41485ed0b82131c058424d8dbe15242ae4225874208920dcc10f072e093462b81b883630bd420083f30361181e3a886d70dd2172c3854601881e1b1a2fdc5790c5d17be2bc81da8bc719243d645af908213c22d4c64f0ec5169624d89ce8b471a342c787a6816f02dc12145a180622112119c23300620a722c1c6f5127621122b1c4451e3d156e032805f09ce117a1fbc19f07ee068a2a9c10d0f39011e023841a8a9b14b4664841883cb14142c081e48287050c0d2409b99ce167437a83870136068a29ec68b091a1fca250c54b0941135625687ae899323bc382409f813e1422115c2d104560ab205bc0b70075128631985090052027a245c6c108761ef461d42d387ba0b4a241c389079a0a721fec3fd0f6908be328822e88cf15c405841878796061a231c3a7015103c620885ef0b3d032633580c901e11186006800f0bf617cc0a4445780de22221c1c383015110262048a070dce293a204c6eb0dca2832203c1fd04a60682201c0730f650ff61d889e687ef0f3c0ff43f5826a0b4e2fe81fa82730b4c09c43e78026225c1d780a481e3135407843e587420f3405440eb8056075422a80b10a8e12ec07541f390aa31d2069c1f303d6034c15087e707110f6e37f826304d6449a1dac2651e410eb63898f22875317dc2a9437fa0e641ec298907686b321542124351896e02c21a4c221259e10620fcc1f903f90cfe1a881b8865f0cbc3f5869a867340f41859182865f1fac82a431f905a40fa18dc3a303450bc6247916e85df0d64132874e81e30bc407841bd8cb206f441485ed01610b1e01485e28583030431e42af8c9600a449180590a96060c1f285ed051220a42c980b08537472c41f812c85273cf41858f06851314142b18508850716243d9427f895a355a13dc4430829093e03984ad049d09e626c84e50ee109a613386c4806300c413f424780621c1a120c0310d6508960188338842300c429e420f80621322106c03107b5082e01883ac83cf00c435041df80620b1a0ebc031081106c60188a34830f00c44d541178062045a0c2c0310481060e01882c0827700c41fb40e980620ed2073c03106fd0386018831a816300c415740a98062089204fc0310c6210ec2f688290a0a05d41f340898c621a243cd874b11f2168c376813b0ef9021e38b841a80d300c432a85c10a46152441485af0875014e25692ba8093195439b4037802a077a01ac4430e5100c619780308067091c07380688063075c0198035006e361c71e80311b56322c0298e45009201cc002809f0d16020e32887a4806f00d40eb8403041608341fe840707ea00dc3f7860703cd00de105820d0fde204a01ac03304f6075c01a848f1c7a082c10687ef04d2204a01ac1d70062075c01980371c6a01e4105820d0dea0e1c3f782a3033a20f439780031ad60a2401a4037841608346d583870fde06740018dbe8067075c0c380370806082c10683f5041e00cc0368761109e00c4044848f010e020c6d181a90ffe26f457a8ab51b96048c090893d16962ca43c482928107123c0c384a1116e234c03682110416083410781cf01062bd439781a91be635643f885ff002a10f46f580610dc2002c1c5408980da061c6f48dbd0352073c0c1871d0309021e036876d102e021c6d78da31b7a479c6e3408780da061c105820d039e020c57a872f035235642c18ddc81070844105820d010e2bd40418a7c810f0844105820d0112021c53740359caa20242c18d6a80670844106803312023632019cd8d03ae00c40588211041a02a464582a3001200d40198dbd1b5e371c22b848d1b86275c3fe403399160014108820d01520a8c0c3803708060fd403882470eda1604903803303620a5c141825d043a393a01ac211041a02a402982a30062061c201820b07fa101c1fa820f01c201c40e7876d240e0a6c01a8e531ac2)) (q (ReplayFast.packedGroup 6 0x4274340865b21721e7c43680010c5e0322000c88b0e8e473c20880430c7a1b6c85f848d23961f1415e829d0546431400090c0819322ac382890f0e7e20842088617091e01bc85f82a90d4a0324046486d8f3e18bc084841111621b6c43648b1821222ac456c41110de185a455d0b7217e138622284e0914701bc393486d8e7e488c3a391cf07d619d68608fb31e2e20647b89005091e19d2340d0b90d0220d634690c48d0342e43cf862f0e0a243c8f88747239e20d44458235115621b431990bf091a09bc8e5841704ba0af421e829d0d020a8c495486d90de228c43648ab807242fa451c6951e2d20d649188350a960f14069843d09c23ef2436cfbd1eb23bf4009886c9133429420888991eda01bc1c5489f891e300244dc109068d226684f90a51f62123440c89cf1e25222e19590668557152c155486f891e1bfc66b840a8fef3ed478c88191ee51bce247806f0069177686d850d082911ee86a87c7201511ce20a850f202510562398391111211ec44943c7878e105485c85dd0de61a2c85f46f38e0a1e7c8f888d1216e42ec85f86e1091a0b041c589cf00a601bc30bcf171f6620647b845dd882242ea1e3c3c7082b42e485f852720090f1e1e390c280b300a42a580590212185a1e3c3c72172427420a90b1216642bc01c868b0e0a11dc8f88f6f089231ac2ee8f14882b103c85c841521824a5c85d84a1217a42fc83382650d160cac137447d84ca09ba20ad0bd2176112425090670fee0c2c80243c7a172221c23e83c7218214341db90be878f4294853868b0a1a1d2c3cf8415242e0f1c21e84f1058614b43794507891e222223ed0b9213a42fc855868b076e1c143cf87470a16481c8f888d1239e222c468848d0072007c0d7886f095201bc23e886d0b02004c7bb86e10a0d222e85d848d082e10f401c86e10a0e0e2c2c0807309a20fac77e84a9004a30ca443c40f17b908d6131826e828f051c11a814c9107485c1f4423b8e7e1c146ad922311da142c11d821e907f14c45a144378a6a0cac21b883f19a5127e5e1849f191d1c8e49887230c8e1d0c304487d8936021a400c64110011f5e38b86be8da31b6c20887d68c1347648e784270c12091222dc45b0da21a12401c63f0db6200a155c6db021200a430b82aa817b104405e48798c82180243ac643044d06f636f81bc90e718fc30048698a161604434486d881e00e469645918b22147a229c01f01620d442298c9a8af3193c3e681db0af21eaa3c1c8e90f3d17c61d287830be121a62a581090a0504f609e806090cf110c4024145828a217e0d0873688cf17ac23345398a723fda427cfc1095a4342426c41f083107e60fc814883cb1b7c0f2484b800600e48bc481580e620523d5c7370f561d0241ecf2d1e9e0994792412f874e04ba41cc043013d11a63098468906b042473048339e9a0554827482f8aee148a416c4df08bd159e3258bdc81bb03742b382a08ec71a2c3e2467991a61d8a0f2c54903ca028232bc1a10bed06f632b80a10a9206f428242778cf209da414c641044d11a630885eb08d210ca413c32b050d1c7638b84168c53146c04342938e3a0a4a227c0c90d4909ce139827501510f9e07a83e6845318a4114844e8d4f123435348138a6224223eac4d11f32123c037847e8edf010c3198a568d8b01d40398f588bf318c435d86bd0bf21f5207bc0a903be006407b8604837b00ac0de466b865614ec3b78bb0889b1f9c05443bd916a237c335841884d723b4903844d04d60ef4362480d8d1a1cfa405c50d0a6a16ba404c4a915552016256807310391ff60218635002a222a3ecc0430fb11fde132832b0f811fc63458957091a2a3a3f7c411100d1fae00682ac81bf187406f843a8fc314c428885ae825b073c299812c8fb3152404f47cb888a20723d7c073008618cc16e8ccb11111e2e438887b07d51056345848d0f3e22d420a4789808618cc3b0c761128e23343b1c8b70715118e1e684628e9b008406e4429881e4a6a14dc5710aa902f632192d4817726a494840b981720a6c09687f70ef602f43af40b98172230c21480bf01761f6205cd24310a602e48e547218e8a208c3904703887a1bce25484328b1b15d411843f380ea052a1a2c34522fe163c8b543458b1616348ba425b84b61e2c38183f3068916ee941874c87670ecc2dd45418d161502374c06b0ebd1b5e34586a889a71bcc26943c98d16124c1e446a9807e1cfa0bcc30b1aee21c441c88df0a22134c08e81790e4d19ee345873e89070f3c06a41318b1204c2225c483053d02762468957082e142c21e809c82db112c13388f102d904ae095883f2395131e150833103bd06f62e084c70379101e221827b1996109a13fc50d04fd0f761ee8406835718fc0d544cf8dc61e22067c59d019d0e7e03984ce86330d7418c4103802e040a147c68d051d04fe012813e841b0bac1064115873e0452330c0750d510abe08482ae89a31a2c26841bd805606f2060c6350181026e003809a8bc71b5c2f146078c7e181a1fac3d507e90b0600782c0858b0b143304237802a08da0ccc015033118a631f86e8830704240c1418786be061a2fac4bd0ec5139e36f86288943042425042db8ca60b6a217c01f085d114636c867a841f114410743018e7a17d439c405b89ce016c18047ad8a660c322fbc7410e72179c38385f70ae6) (q (ReplayFast.packedGroup 6 0x106c3fc82f0840b1c9c438850f0a1a413482587a904ca0812144c07500e22512140d15d1f22457c81b827d891e143c22b427791821e2a12dc491230902de131869f088a02da115c53b104d08a6021864c8407193c14441bd979a45f20c6c84109e50326064821c81ef03dc0ef88f4831301b40a5417580e2052a0b8c02301de194c85540ef81de42e484e86d7217d03be85e86470045016642a869e80a31c9c3d0404b8a620b72015c6e100b1008e025802b06e642e40b8802304460b44077805100e626fc1508fbd1f520e24246853d0aae161c7dd880704f901463af92170ec6437c1ca9068804705c420e804b06e61b7401187cd05a2076416285a909b613042f985ed03d21e3405a83a70669012e0158171217201441b9804b21c21624346822321723f044278402809714c416e804b0d1a088c7e1404b8a621e7c27b88df0a1e012a028c373217205d486e853d21b201440bf8fc082eb14c40c485310f3e230446f883f102613d40c6817504463eea0c6c4430fe611ac10141898d16088c16e8fbc82eb3ecc1408f1682e311a485b40e9891e1bfa015c02b2175037e3458188805700ac1b9825706e606f485c86df216e104485f876100e601bc270861680a71ccc5fb87b2805742ec85c8053005642f485f853d216d00ae1b9805301d200ac1158b2b055a0b440c6827701be1aea074c6e100a60dcc85c844902e24274074817482ff1a2c09d417582ea1a2c0ba8043045205fa0bad0d72196219c7de40e98892191402185910dc200ac02c81751072151c01582d108a6096a029c46901d20dcc85c8835216e1e7c46088b511a21154246841700a60b441118bab18f51156168822317563ef478f8247895a1a7a0eac0390ec105ee36d8872823729dc3a340e986e642e4074817b0236431a0bdc0e90dc20dcc85c8051089205ec34590cb1f7a0b444028bab0ac505ee0bd848d05a22eac0bf879f116a1ebc4e78efc82ff010c7da80730ec105ee7de813b8c5e1e7a08dd0d3023612b41118fb8823701447dc8073058503a61b990b90056221c07490d30d1601447dc80eb80e60622074c11b08aa060c370802b0c9a07540758043107204ec074860f048e1e5416882ad02f605fa234c21106e5107e301879e87770c2c3f6439b883e14121b9c00121550a268e791d90f9a09141218321057a07a443286c083cb0dcc1dd40c9a4461cfa025cd2320290006000804b217243142c4868d0e96485c40f9004813b01cc3374001a176027485c804b106a000484e90bf0192079408490b7217212343cf853d072622d4317806f139e105c7dd8f7912323c720f2c6df03ca08a624684110f3e21bc29e88b511a23de44e780530bae3c720f2c6df082243242399256819300e41c2409da172012c41a80010192428c869879f0e0a22d4487809d08f5032602580010192079485c8835217e123485b879f0e0a0edc45a88d1121e142c4e7841700a60274315843d04520b340378f1705121f1c80242899f7e12cc7be4229a1721b7c45641e5a17e152436f803905121dc40f240c98dbe104485c8835214a08a4064804324ad0326382874923e2233406442298dbe42e41148549007201cc14487711f610e162a486df01420a24282855d19da007c234404b80960e6c84e90b9070a1b5c3384385a1ae0e141db404b80020e6c84e90b9009642e42ee84d10c11012e3a886dd009619c6135900e8c13149c80845db851a017a18ec31d078117663a186ec89a31a2c286877488e7010c208878900e601bc3ce87f7116a31aa20fc6fd03b50e6e85d80010736112485f90b90086104424690b70f9a1e24039806f1f66185c16b8cad01fd0e6e000844900861f6401290bf03cb42e4345848d03ca01cc7d94229891a1a2c01c81e48097012c151829d057a08a48e791cb064214ba114c68b115e244404e404b891a1a2c114850b0fe20e6c3cc830900950f1e1908608878b18fc20881e0872b14cc691430f84ba1762056c53110a1000685c8001015a11ca170c68d0f3e23443a592170e0a47c42c4848d09a2105c20f8d22815b0f1c00084eb217202b485a81a70d1a1d2c90b881f200502b61e38001217202b417085890d1a1d2c90b881f200e04c6346813085c34054135c50f082902b61e283c7000242e417090c50d1a1624382874b0f3e481c8f8921711a2207c2ed90bd015a0994781821d003e0a8c187843d082e121c246862f11c502b690380ad04d642f2187c67108710b8686290b90b121a343a59217103e19d4781880d24861a34382920707d502b61318235015a2f3c336832506520e5418782e11c6e38cc93a467587c219c62968d22878b0f1c00084eb217219c41e241318a6204c21e2d0a90d1a1d2c90b881f2001000686190ab000242ec1e390b9213a0f1441a83210d49175e40c8fba878b0f1c85c88350789045608a86a6878b42e484e889b08220c8411a83c5068e19d436d90b70bae123485f46758f3e18bc45845d78f3e23440298674878b1c148f88321046a0d1c2a583e1078a175c56940c9a13e4294455889880030f1c34090bb2172427441088350e8e1e7c8e788d110da222c000888d2192435c06488ab891a014a410c8350e8e1c143cf91cf23e2234485e826519a609bc208888b217e2164491848d08ee31ac25492bb0c2d1a9623e90bc8d030f1c85d90b9106a) (ReplayFast.packedGroup 6 0x106479a843d036a0c747c941b5924e45ba0bec50f03c245cc0be915d02b206d4222806d1e6a20647c9417d8a1e192c1de856710e221ec496917107d60c2c6bb86f11e6a09743a1817c836b14c40da41c5a07206f603a80b58ec640fa020c1bd008205c405a810b04523f520dec04102e202d40de81c500e6080a0dec04102e202d4114810b0086003c33e88590c5e21ec42281e1057a06f2114c0030169080e393887b020e010c007814b108a420c15e8bcd04b507162c1916c82eb14cc16e40cf9a821bd2066c54b196502d60208171016a033402081710b0602d48b6817f230103362c18fd6816b01040b880b5070e211437a82bd038a03340678fd91faa149c7d340cf80e612b40ba80cf058645e2067c17f019d05d636e87cd02ea050a067c04b231503360e280cd1fa23f647ea840f0cc613447ed40cd838a211415e864700e60334067915f0d162ee479b80df803e037a0e2c38708221b842ce86630f2a0ecc0d140cfa2f2458c3708cb3055e033a066c17f0199050e36e87cd123a0b9a066c26b207d02d60208171016a026e208859d1966026c1c380cf0286004205acfd3019a01040b88387108a1bd415e82a322de210c79a82030dba1f3405a878f0b2a0ec456785a10ea2178c146845b08ce0712101d16b22e63a4c7478767207214c455487c70a1e125424c83e902b2355c46c84410962473c498871f114a090c94182ee836b143c2d741758c9210fa066cfd3019a45ac31f804102e245bc8b8850d070e211415e817520fe065c03d91731f260cc417341758c7e45c43188174819b45ac020817122ba103c248866322e645c40da907f019a14d44708a62836b4574207866322e2192c0bac6f5054640e48ae8511126a0ef443840418082080c0da84eb050208a403a837302ea010c00788850456096a140c041036a080c1d38043001e05d4138c5bd22c108a61628fd28407010411481b5808206d40018202841f212c8af41b5800645aa094c6e1023b11144a385a7116e02b62968cc909fd010602080ad0dc23f4c03a87611fb1027e107833a80a74214669918a808301c4094811d013e02b40da84ad00a61a2c1388041230106d60388129023a02b4140826302ea1c9c43886e1082240f48b08d770ca206d43b088768503047404f827182ea3ce2094c2c5023b047404f80ad025212b403888531186234c45b842300a609363458f3a8253047404f80ad00e21044429877f1186203c8e78663016e3c2c7a487c71e95047604f80ad023a0a0409480710e4e21c4056865b013e1b8420883c50cc61934126876104e221da126c6e10a9209342f7850484e341841388f54878f192c22443c5815a10440b786630c9a138c38a80710dc208f43b08347040e421418f81cf06562dea140c0ad0dc20abc094427184c635da094c0ad013e11a408ed15d0dc20abc3258071023a09c40e787dd0ebe22dc3bd81290a0a1424019c50b0b02106421e8433095200ca094c52d0a9220cc09442718dc20abc7fc90911e220f14138830b211d0476038907f0efe473c66982631e69027e056809f023a12b403886e10502014c16e868b0a5a14242c0803321090a06038841100361b3c25686e110a60b74469852d0a1216043ea411d80e240e439383c700e21c9c438875f106e1044331917122de0c2c49a85990a361ffc1518f93023a121c0098550813f02b42298281085e1b840ba9083003e10440349185104e14b404f925a885f1944015428188a60a02034c01f0142152421780690a0911ce296882688a701c405686e108a6251c23482af07c214b42a48679210a209c8c5446980e21b843b0916288ab031443b864c88a7457437082af07c214b42a4907f104e45ca21fc7510bc610fc39c441d806223d405442e78f9a1b7405a878f0b8a1eea056c0ad22d6080e173885303b719ec8bc41c58c921d72056c1c503b63f4c03a877f083a02b41c9868b04063faa20ecfd300ea214c470841d08a61a2c489852d0f9a229c2f18fee88a701d41c9441d9fa602b603a858b015a3f72102c2b30151076e0e280710fba234c0ed82050589080e1328202878f1e748b641db838a01c43ee88d303b6081625688050b16081423f84130721076e03887dd11c21f941e3841d125a45bc8b8850d14c60b34444852d0d2617640ed43c780e21dfc36c863f08a619243a887cd03b61ce429683c688a71f74470917307d2143c81c441d80e245cc8b887e1207108162c58710838b07147ea81c5040a45ac8af83950c5e100e3c58f36838b07147e981011fb10e9e7e9807506e7052c7eb41c5840a01c439381c502ea45b42019180838b01c43938373081e07142b383a708071a2c3cf43a78ebe485c4539188838b192c20780710ebe485c3b691f10ace0e540e291711e6a298c0c8852d054612241064395881e33621b9c071128e234c8ae83358bfe458a162c17522d90a060ba9160838b45c48b9880b038a00a483f41278952049a102c2051f2a0a243b6881722d645e48f3903a840b0a244a388d30ebe485c1408205058a17fc19a881f1ecd0cd64a388d30ebe485c393848f0e5211fc3c1843d095214b439d42c585121d7c90b82c50ebe485c3b688170e4e21c419a86e30db245bc154849b0f52479413288950c02412219ac0e309e50b1640f8f64840b0a242c58f930b161db48f8840f040a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c48e580010e4a0af43de87e70d820a8414e86bb08621dbc25b86d308ca142404d849d05760654052425b84b609de13880731fbd09c63b1918c84b71a34319880d04de1d1c08d924304ba24c43a191cb0e4a1a0c15e87bd085a1b02121d0630f023d5a047cce7011e142c2838f98811f339c047852a80731e7c45a8c6b007211dc77f83951eb908a64a38763045108ae10881c4845320348c641698dbe12440b480430a0907863cf88b5058e248c21e84a9083221a43d941db960a105a0e2cfc900e6251c33d9128837b234c45b84810e06105a09cc48f027106a6207870083230c84143418980e607520c1c06f107505a636e857880d31b7c03441658bfa0f7203fc7fd00fd055636f8624827f01bc36241398d1a198208ac3af0c4d041602184208013085c00440dd8ca2122a044c6330111033e2478456819b12a424240ada0de3ca43c090228127042c049409b8216164c28185cd07ed024e2c9851e811f042c30781c10b260fda027c48f0fe50096328840f027e12f42fa82d7004a1af406c829d09ca013c049810480a7002487940418216026a004c053019e0024020916d02d2133433d91808083014c06680410272042c0b8808f022a40e2047c14b00ea060c3ce88110216003c0058007023e023c79a865d027e4572047c33101ea03dc2f283f1054624e43024053811e037402980090082064408a86e1082202b40d9408f81ba062406e86e1001245b4037815480a7023c066804102ca045413280530f1620442c2903882cb05940478189813606240b84165811e04e6067811522d5023e004903d001245840668041004a00240679177082245b404d801102e2139c03a91850eda1c9c195881710f609145e68263057a06cc14e81a90546123c04740cd819e0024066888510b20fcc43f40cd80120334841811520fd033606680dd02ca04e4020811503231b842088f93015a206479a41398822010403c818902e2167409c8ce682cb0374004809b02e245b403a86e102ab1d848c040dd819e45ac004811522ed03360678009019a037442c80750296221206ec0cd008205540c8802502ca228425e854701360b5c06e4165882200242a584a1196605941384191819a05540049161013605961f9817082ab033c004804122be420420781c5027d05067c888191e6504ae7a988191f49033609580cf008205040b8916b20fe03348ae414190fe45ac83f915d0dc2152c282850b007e1e7445b87df0282014a067c003019d04ae004916c822b052c2c1807502e1033e02080cf022a052c2c1817100ea01b40c88164822b0104004916d022a04ac8b0411580120104067916d022a103c0d9903d04c610dc0aa91850df21b7432a863d10ee2cb445a878a822b1d9c037848f0e4e1db41748917102e143428791810d160aa41e48115109106ce7cb88191e7105f67d188191e8d059602986732071040600980f502c9033e0be8583019e05f40c8810102e106461328443007e22dc4868c010cce45bc348873e82fb0104067800922da04ae0c881018b1601d40be81b310a1033e02080090202033c0ed907f21063da40958583037a05c2067c00903b641fc841848f04ca3fdc28788930836162c45b81712446033a0edc041004a103c0088009038b009416b88a1097a17d42a180d9009e1312080d15d00820b5c42281710202458a095c77d1e1d014e0298f34801301040c88009008619340958075038a072e4a381da838b000c00441918f9e05c2095c0090082000c021800f03c207140958190838b457401c916e83233cd443f91730a760712095c043001e078433e816f0016001c8b5887f22e6042429d832b032201b47c9833101ee0fc4146874f02260af40a9812a832306442d3878501ea13f2004c0090f9e01020dac70d099e143c8bd4139827217340e540539f261df48ae40098012014c0b88041036a01d437080ad0ec23cec03a86e10ec2104440c865b207e11547cc41b58dc202b40da8f34815b1e2c0e288b5015906d62088819030606463b6881720723e4c32f916e830701b47c94009801205c48b5807503061c9c2014183801245ac0b88075008200244a388d322f21a2c24684810952191c16b829d0fce1af48fe80c58da60aea029c171008206d4062819104521b840c180250c96187c2a480750456098c393876110f6014a115c0750ec23cea114c0c502e206d40048f37037b01d41144191818a05c40da804100ea0b5c14e82a303223cca062c0410d2a01040b881b50012196c8af841110323e4481b80c5129e19320dac009008206f48b5915d036a3cd4370802504c618043ec91730656183468841bd801205c4020916b22ba10443be85671f2645c44309038836b45ac8ae818320fd06ce03a8853116e234c461858b072606cc23641798a1e1f0a048c28b012100260b880090ac206f2004c00902e2010481c907f0a1e05e48ae83b9036a1ac421e806d1e6a3e4c1e08331051a03da0bcc40f0ace45c40bc886104c63e4c1ca8f3484531c9c3c541c584ee2d0a004c171038a1584004417d9126214c1c887b311c222dc42684ee801305c40e280090c7e45bc3e39170801301040b881c50a1e05f4004840f22ba06d40368f930452129c79a42298662008407a85e50566080c0af85da84070cc41c184c6836b143c42988890e4e22dc24388710f16) (ReplayFast.packedGroup 6 0x2220e1c8230e4906f610e8293044106be3298022814b170c05241a9a2e614d483f40778a7620ac5e58076832b03d4009805e83131f74176417f8b8e167a0bdc4dd0491053e03982dd029e1eca0bcc50d10f905a6159829c82ab110c08d414b888a046e3a391d9084e332c034410d9966339c296850b25d903f6221850f02b103be25a902281d71f7c85c40cf8f3e230445a840680d70dec14c401f8002020c8b5800303520004041916b0006020c00f840f0d9e3e4c000916b2072143c108912300d645b41f0852d09e2485c37480ce80d7020c8788f93019e01ac0a5408381be06a404180df8002212a041c0df01d601bc041848f051e123c03780ef0012217480c40ef891e01bc42e904481d7020c00f840f0d9e3dfc0048f9f0d1a16240bc8f628107007c20786cf000243cc004917f0d1a3e54247806f0105037e06f8003004a007c20786cf019a037c1088f87204a123c42e40cd80e6033206fc0010422449206ec50f06b5033e0128fd2817b143c80e40ad9f3606d406740a18d1643da04fc48d0819023e3938871162500ce21e803280ef01dc3af40898386068a000c02500010156037876280a32884021822680671cfc921832b19a60c3c08d402d802e1efa015c76121ed000601580011fa500ae016802b0002190411380330b2e01448b74033800245d4016802b0c820f1a015c651005a02f4019802b0002103c8b985490dbe495c02180a10a0a1604285917522e202248b74033800200ac01680ad22e500ae0168001005600cc8ba907f0a9612843d38227087a3e4c8b787a109363452019c02b0ca201540168001065602f48b6917522e214fc79a8697003e0cac328873f104a1c84921852d0f7a2f3441c8439057a08dc36a86ba80571944000802b20fe01540008041217211cc019405580020844891402d80021944878802d0556027a016c0010422448c8788651005a042c04791730a921b7c0aa8505003e01542858f350aa645b2047c00121e20844891907f011e45b40bd809fa2e240e43e3916e811f0cac004917504ca1a5c137402d800241fc878912300123f4c0b8808f22e61b7c1178651008600b41c2408f80e21c9c43d88270656334c296888d04c645b41f08f348003023c00080dd0ca2112432080430dc23f64075868b00de1c148f8809e81bb023c06e868d1fbd037606e808f01be0002075c08f03aa3f6206fc7050f8a47c40378879045e010c04fcfd91fae3d74635809e81bb18cc0478001044e08a4066c06f1eb9023e075808f000202b6370840f100202b2047c00101d608ac09d868b23161a2c328802b210a1a2c328844900e60cac317887b126e023c5e68cd3003e005415e825d10720374296842b19ca1e12047c32b0ca21124320887b23022fe479d40698e2e1062000c001045600247e280690002023c056c6510892010c370840f0a920e6c0b4408f84560004328802b001241ac11580010012010407780330a5a209c87d40338fba22dc328844900861b845f680330a0901a6115865100021124015840f17ba01cc02180090dc202b403480ef0312023a034c07300d102b603986510892010c00486e1196603bc034c7dd0cf243da024c68b0d1a447a000c22b047a13ac00086db009219542a482ab015a037c7ef8fad1fae1a34034800b09f6033421d40699f4e152428280690a161f2477f40df80e61b6c06f80fd03aa43da07ec62f0f39037e0ea9180815b19541558054813f0e5477f404981d63f747ef868d04563f1400084eb0ca20aac4068fad2486133419584fb046a223477f80ad1fad00063288000807304343cf40018092000404f83751f5a0b1c21e879f116a037c7eb80391fb1037e48d8fc6813f0004039809f0136078204fc13b0d161a3484b4049845608f402486df055e0152024c001045601247d68fdf1fb20b1c3d0843d116a246a024c09b00e601240f0809b210a3834835908b1c124224843879b06520c943a488f300e60edc35382c30ff616b428982a7054a12ac25788a8809301cc02481e120d5012603981e1210a08d406f8f0e8003103c00086df0092191492b404980021b7c115811f047a012202ac6df0093103c92b802d8a920f8436f80431072028428285c100aa00b41a887530bf601241eb86ab01f9015602180a10dbe152428285c1013d0006115800106563f740bf918a8003015400080eb1fb90006115801f047a103c07583750e7e1d1c92184cd12622f3400082bd02161b3c14e80dd0fce0a8415d84bb07020bfc39540ad803e103c36783e10a5a06bc22c80eb06ea046c137874304ba1a1436980ac81d701cc114409b8d161a348c6405580aa08ac04d832b21f6461436b918a813708ac02a809b00e60dd413785e11f89026e11e82710d1a09bc1ed83b51e710156115809b00aa0cac8c9918b0d1a03ac7ee405580aa08aa056c6af0fce215a04dc22b013614b402a832b23263f748c5868d00e612344a381bc80ab09dc346880d0e92490c47991cb057a0a741518055046a43dc87c879b0d4d015679e8f3b091a015204dc22b01360cac7ee832b231e462c039811f091a1ffc29c409b81363f748c983fd023e08ac11e834700e606541038243015a31541859042832b462c3cd918e8137065404d827100e60d520cac25b0455026e300822b0016001408f823d0d1a20343a39243099a)) (q (ReplayFast.packedGroup 6 0x39c625405180a201bc00b864300da45e4178803508221b6c65d918080db0154028cf99091a3e5400b807b1ee201b400a805080f7005c32180750b461ca47cf84430c9a3e5a036cf950db6216c3b080cd14ba01462708efa806f0a146254033832e01b411e4017802e00cc00080372096022c82a4037802e40e400b803709a2410201bc0170066000481d4033802e00cc81b8017044e190481c903f0a7a40f2019c0172072005c016cf6300de02d200bc01722e2005c02880330a3645748b7801f0486040c8ba809b019600e4184916d0c8200b2019c033002e01448b582b7018e089c0818641020a45b43fa907e802f014400b803300f600dc05685270a1e46a404180df02063fbc08e8073031902b68ce91c301be1a2c3e280731fd100de03d8051056e00cc01b8527011500de8e184e10a7a3d4401b91c080f700cc28d8791082a45e2028c05122e2014428d8f9322de063c3fc807b21721f3c7e9405180a200cc056408b865e1052028c183051200ce000841101160adc086805122ba031c0208227020642e402186410d9245b40198fd2818f45c404d81e1116a1f5c34d8f35006e45b2028c00103a201448b29163099642da028c1d10116043415b80170822033c198822700a20a742f282bd018e040c00d81d500e60eaa0eac0430ec20a3c85f87e92109033e045809b044e010c06741d1800201040e89163051607548b441d18116010404d810b019d04363198226819f005c41482270c66033a045c001082207447cd917122ca01bc247808b2182168c01a919123061b8465e408b8082043408591711f3601bc000916523120b0c04584ad04e209dc7ed41d1850245bc7c9818f0082126c0e890b885030a040c18f9909963dc2140c04101360a0415284930c510a9604d82f10c510a668ae8f9100aa458a075c0eb1f250a4e8b29037188e458a147cfd91fb60de47d3428ba2c6311c8b242719e7609c479e42899ec60a1e7ca85271f31063e7c99175207245c40c7916e85033d8c7cd82711f3109ee07a801905be03540f785e484ef005452e40cb8f361a24065870484e31234314418f8a36063a045c4450f3e052c45a86db011645c2137c7170b49037e06f82d884db00c410d425ba35e1a248d5411ba3b2046a04dc09b22de1a248ba413f851204fc85c417f87be06940ce87d302fd05ee3a6817b0325086e10d829c849300c432787d1046623dc35d40e786da49b2067c2b7025a033c243848d014e039c07a8fd8819f10440a5812d019e3ce43648fd6848f123c67980ff1e7106ce0d98fd682fb05f47f14243803e3cd211ec7cf217108de235827a846700c436041978b2e3f4a05fc525017e065a117c38103da0692116c0310466086e15082b1070202a2044c3f90111040600c81008413080441e41958032065200ec22d00390806111801c83cb082497141af90f62ffa050cfc521e2028409d418f8d1221f2079c37b147d038e00090ee811f028487840338fba053a015c53b006603ca00ec0e321e23f14047801d21fa00ac87a868d095a0b445d580591e4100ae87e868d095a0d6200ec08f01c63f148788073003a194c37082c10055007607190f3011e061c013801d20d63c8457584a2829f22dc461854c825312d488640498092443c344910a8237422417b9082821b45c4346919081c708bc071808f0252046c0a78c77021a3f7c3468fd90e2e246a0a7c1291faa046c0718b211fbe1a34047839d046e3eb2094c08f023612b403987cb073e3cea08dc08f01c604a40a7810b0db63cd48b78445008245d4344811a829f04a404780e31e6a45bc8b58445164245d434481f322e6061c290800d20fe201c3d6916c8253038c0478f35029e45c48b780410251053e04780e31e6a2c840a74129a2ea04a481c414f830e009c0a7917b22f245fc094903a829f053c0c791890d6e42120c7c18f210e04a47fb418f8d6e1ac4820414fa3221adc845412d895a053a094c4470d7d04768e485892385038e0d7808f01c63f4c03a8c7706ee1ca2071c08f01c604a403887dd11860474256869f0fba234c0c788b700e2079208ec6db1e6a095c08e412980e21f743af88c30ef604a412384ad0fba234c0388f370b16207423f8413082904a68b58f35107e45cc290907f11aa04b48b683210fd6201a071c08f01c601c43ee88d3116e04a40c781e5095a01c43ee88b711a6230c12b842283cb3d04370825707163cea094c0710fca3cd40f08257025107868ba87a122dd038e04787dd11c222dc0f280e322d6111448d917881c71f7447081e101c614c429982010a42101410d907e8403229c8b941e59e6a3cf44538f3683c31f744699171095a15048c4418f895a0802047c21121de08447e8915d00e607940f09037047a090c0c78f33136e0a8c04783bb22c21b448b24243a2ba3e440c389b7003a0a8c799848f0e5d08f68ae9169216e163c34680730f6612a416889bf03b209b41504237804e061a0f2c21103c2457c7e8916922ba162434680730c5e1ecc4a884a905a207640f282a0845f00740c3c2d1136e0ab4167818705410236154849b011908ae247848d1f09078612b82110456457c7e881e100e2457437087dd0cf2458a115cfd122ba08ac039894711a60cd2115cb21216d038e48980e309e10786020817083ab22d43d040e782963cea044c59501ce) (q (ReplayFast.packedGroup 6 0x145a01cc01d055200e2067c01d01d1033600e81c6818f098419187c0818b010c0ab40bf803a146c10940b5803a1462056c01d02a9026e00b80090141023600e87c4806b211487e4027804e0b2c16d80a90666194c16d827304b1007604d801d015a00d404680af016a2c841688119027e06143b691f122ba3e4c2d2916e816b00d405a408d806a023489181ad006b02b401a822305a204644db82110542075c345801d005e3e647ec9163095a091a05ac08d224502b6100808d2246080401ac035011b026c00b808c812708044db82d10542075c32982c903b1023e13a8b6509aa095418c8238803b007404d408b8232080200ec08b011e024c00e824d1e6901fe1be8382803b1ff403f82270039024e111808b811e005c045408f811a023a00dc01b066e051a03dc07b01c9023e100808a811b0024047408b806a448a02ec3c3009d014e4d7812113b1013e2ac862d06fe291a024c207001a0804009819500be028428a80090c5a281c4d689c1021e4092023c5691a45011600b8025014100d63459128800f191c01a91770c9e19440228047006a001c0048049234200fc39f86892335012613286370c62110c11d844304ca0d2c01f850b118622dc486846d0cd201248d9871b10d5001e01a8047002e194432786470c724404050911108860174029804f1f02001c40c4053802e014a027c047002e191c01a91110ca244048838311009d01763278035008e005c88b8647222219448808f2502da014c1888746800f005c88b91110142440402e825d04ce001c104405d802e01741f140078016001c08983c10afa20b422f890b0c361acc0c586f6806b022c01a8047002e193c323808d2236443429e911c811b011c04580350c9e191c0468443069600fc3ce850f118622dc2128c010e4e11bc827408da37209ac82d408b806a011c00b86510c9e191c88291a5001200fc12d873e806b194401a8077a06e143c20a915c806b011c022853100ee110c17b8ba31172142c90388ed006a01263d18265061219a43a186c6806b01dc17b88bf242e00d42988047002e028416b8049002e21140b8891321e101de02380170c8e01dc00490f480ef191c01a91870d12460201ac531008e005c32886470c720c3401a800922da04c48c3403583e61114298830d000600d43729108808f1944329804722410116328864f0c8e194c0228077002e022c04980ad20a6407c004808d20b902b681d9037088605748214093802e024a045c0170c8e022c05a80ad222a00248e3803f101a46c2056c50f0ca2193c05680172206465c004835b235902d68e087730189022e323851b011602d4185838f237e146c185838f0ca2191c8d1851b082a0c2c1a78003001201e432786470c7205f47a391bb2372062429883e92172355c46c8253017e046a05ac51b002e191c06f91108117146c00b86510c9e18e404580a1016a445c88082690cd63c941f18818816b005c067408b8a360024063830b04ca1ae41ab84d3235e16248cc40778c5a01dc899914f229240ac8a6874508861a6c03488af116623c447c86650dda1a3c8a540778c72448403b824b0006022c8aa888f0a6223648ec883f1e5e20647e7827f2281022e045869a80ef01dc81640458ca2193c3238653008a005c31680b5206240ac813902d20661f8c44188b2816b194c323864f0ca2011400b862d016a454c8ac914d096a44e205ac653008a005c89286530ca2011400b862d2242005c32786470ca602d47c591550a622aa42479140816b005c32786530fc6022e459921707d244b2022c0450c8e1944327808b016a146c06680e7001203ac077835b235e1ae48d340ef8a36194432780ef0d724662077c6510c8e4652075c0e70616146c3238357082a45b2073c51b0c8e033c06fc4152211033e28d86510c9e105409490fe819b02d428d86510c8e03348889101088601a40298310819b194432780c70c8e45da063c30b0a361ae41ab919e816b45ec2878647016a031620a91b6816b19443279165015b143c221841502b246f2045c6510c9e191c0458093a0b2411c83190572042227417b408ba076194432786470a1a022c80d80ef203d022e323800901164174323808d8cb24122045c64f20860994328849f088640da022c6530c8e193c3288045008f193c323865300f50116316913321ca44d489d9139204e0c2c3a280450992011c238913080f74494812912d01fa449a03bc4b5206501b631084d90279015617d810080a30d6423787f28083031435e40398936113c04640358142110c1d688191f0500ce1d28778805b0cac39381af00ed00a67ea833f1fa1005e00b9039006a00b400bc03300a2010401c864b002e190c207929700021c548b5809b0a1e06ec20f8029035100e602880330002005c121916b22da143c01c8a6501350106028804122e5014600b8643044e00cc028864b0002103c00b8643252e01541144041808200ca028c03500660004028805580de0a1a028c0330002007c02881cb042a149c8c040519df6015479d4041881e0cb400b4033806600d643a801680670a640288f93002e190c020916f093600cc01a4041802e3e4c8b7809b10fa09bc3cf850f1e6a03ac8b580150216010201ac85d22d6193401a916c80a30144293827d1f31010636d84110c8601040498011022e0ad411687b90626) (ReplayFast.packedGroup 6 0x18c0508639012a02142e381c100460b54059c2a1079e02e4505899113f6276c05983ec810b0cf41f7800f030608bc95040638c7618d43a8813280370154009801b00c6021406480a70899032600d829d05460c2406680a0814f0cdc0af80d50d69021600d829d00c601540098085014e03242a7854503fa03c40af82b9015103c6082800d001e103c2ad86cd066e0a42064c00d001e18ec31c80c903f2052430885fd0f55032600e809b0822044431c8023014218ec0af8161030202a493387ab0e7a0ebc1d183f50642048c06d40a7810a0a8c031809b00aa1044082800d001e18ec20786390026029c0548291075e0e8c0ce84750346167c30c87650ab604d424b873c814f0154006863b081e18e4009833702be035439e85450ab6097400e80c9014102160318055001a18ec207863900260ae4054833702be035439e85450162156a031c0f9003618e4009806305f60c0c05380a30ba2127426b86bc80c7004c00d80f9001a018c1598307014e028c27285d10939006e0068013003603e417982f500c6029c05185d109be127200dc01b057a026c05084110c7202a407982b9147e008c08883a1017202140aa40b9813610441a240b18802104431d863506ca082c38585cb0bd1006e02a86390c76004c06a83370e7a151404d800f02be006c18082bd0c6a02c40c185c50b8202e2058c05502be0af400680130162021402f40b180aa057c15e800f0c7618d400980fb016207040d18297015617242e780b9886a081c1b8808584ba01b600e866c80ab003431d8639002601541f883f900da022404d80d501720404190835d06c20d7c0a2805f00ca03ec042873701e2057415e813c81e303c430c861508220444078824102de16ac0e086070e6227045038a47037226b20aec09b001e0a8414e8389022a067a042c00d00aa004c0368089017204041b0835f00ca10f402f80fb01aa0d74190840f01360fe420886390a5a179c0f38571010a03da080c01d081e035404d840107e21044006863b0c721cf418087070bce167c260842902c617ec0f3820b0e7e1cc44a38a4b148211e483f40b9803a004c02a806d01aa02242008411001a18ec207863901721cf418087070bce1304214816303ce0974146866d057a188a05cc01d0026015403680d501120284006863b0c6a0c841ae836106be01940a280b908ba15dc2b8870f0202048e23e833881730154009800d06c20d7c032843d0642048c208840f0c7202e42968555010b021415e87a48173003402a836100260d7c032805f01f6103c22f806d011203540a2843d06ba0c840918101014210440d583ed017214cc402916a828b18ec31c81448247004c02a806d01aa022404d80a107f2003431d8639014a0c841ae836106be017c03280fb02ba03dc42f812282bb0074208863b081e18d422e85770e1e03948af847d0ee6281a091c013011202941b0800d06be017c07d806506ba03541fc8411081e117c07b81ab01ca040650489cb0246268a07bc40f08be104430e85e708ce104420785e903561edc0728a0f14162844204876b2359029606a84110c76103c31c865701490356006840f06da0dbc3ab87550ab5029620083f10822003431d840f0c721cf418085e70aaa15d42b781e704160d940728a03139604844d14089882218ec207863900e204a439e83010aaa0a6c2c6407186da0dbc0ca406d882204142078559068e01c4036807108224204207907d014a0024835407180e241bc00480d480e3103c0389167003a0e748b94071882245f202ac41100e20154044917d081e459c8c9917305c2462a06ac4112132425484880dd1ffd0226208807100aa04141a3840f0ab201b4044907d014b41fc098908a81131044840406d8822103c1958a190a7614d48af40558136015403680330e9d01b602a809b07de03da02ac09b01ea003402a81ef05be035202ac09b01ea003402a803301b1015604d80f5001a004c036809b00aa003c1fd83e70112127202ac09b014a015405440a58026225c3bc85d1037e040413d80a90d3a12e424e4071801a01c40b6815d014203d406a81ef108a04141a080f5001e004c052415d82da01c4082800d001e004c004817f01ea03540f78341014b02940ae82eb015105fe0388159001205b403884110c76103c31c80130cae05fc0c28169015102960c181c10149060e208863b0c72060a0c2c411001e18ec31c81bf033a067c1d180ab0b86060e2cf80f10bd61d020bfc4110c76103c31c8657001205b4038800f070205fa0beca07146229445268699063d05b6038817d013605b20bec411001a18ec207863901ea1d3c06a811705a617da0b6c0710822044431c80230c760d144fd815905421f9c14e8a1b07120acc11f83d113c61ce414a86770d7501c6019807101e600c2019c01303be0ae4019829e80e318e4011816d00e201d47e9416d827602820aec1bf06361de20acc2a10fce0a741e5820482ab282c4f1821913d504f600e819a82770074166411d823a04a61b0835f032904761e58013062e02a41d18778823703d400683a102320f9424180a882330d9c1b28194822f00341e983d501a9044e00e813a821b00748149145067e44c2082c6350c7206641004103803a1a8c2db822081fb0e5c12840ef803a1c72075c01d0e8d03a600e870481cf00743cf40df803a)))) (q (q (ReplayFast.packedGroup 6 0x742404033801a0ffa018c01d00b100a600e87168047007439f401b803a1f5a009c819001b18d411380310052006c208863b081e18e40098049004600340af836106de058c02788630e79003600d8411020a4494082801b0092448c7e48031005200342078013006610f4032835f00a61da40278175014900ce40291208047006c208810500923f240188029001a103c0098033009a057c0298065087a015c02a84191166485c011810d02ce129489e853122b5015e00e9133227e12b40ed848d22950156276850f204e40d4127902880a700c402480a107e2006c009836d06be018c03d80b100a5008e009803101aa18e431d804d066e1cf4296815f0036104408280491f92028401183f100520034207863500a602c41b8806501320c2421e867f00f21b0c151805502061e64384850b069101568a1914b226e093c8ab405388220414207862d040e0f0c50380a70672039489580bf20490136024803107e200a400d8411020a0034007863b081e18e40098769009e035402985e70bd2013432b83010aaa0a6c2ba8065016218b44d68a170242174a026c411081e1c1c29680130062006c0148049009e03540828fc907f200341af835d009a019421e857101ee20548914053802600c400d80290092008c02780d501421044082800d001e18ec31a86390e7a1cdc1af814506ba0d8402f8065034a067c0e08095012e20bc14e870f0d5a18b42f8817c809f1044082840f068e15641bf8a19081e1044082837f0ab21da41fc83f1001a18ec31a805300aa013c1b28367135e019409089d903fe183c41787b908690156006840f06da0dbc3ac805a80a71044207805c809f103c208837f0ab21da431d8635009e0f0c38585cb0a4618442bd81ff00a5013e208863b081e18d4387804e809300c4200802900361044082863b081e18d4064860b036e046c038808902660172019c0310052006c2088105081e00cc06480890ab20122019c1050036015401480310142015c011803308020fc431d86350026018403c815506da082c097870a80f31044006863b0c6a004c1b2836900be019407d8079015607040b9882f0e1101e631d8635039a12742e4870880c326c41a6840107e200340078639005e0a5c03089fb01c208941b4805f13c6286c52c811505c60efc2b6819f057e292444881ff25e2047c0ad405588220152030c00d0c76103c31a81330eb20db402dc75b0ab5015e20881050c7618d41b7836706d6055409980558c5a0f0c525403388220414007863b081e18e4009829f034a068c0e080950066057c1b081370cae01261bf8a5280671044082800d0c7618d402f806106da0d9441781330c5a292a011c03107f20fc4014801b08220414006800f0c72008c08881a7071206dc150804902be26c40a3803306ba282a024cfc90ed207dc0764033803600a42088105034e044401883f907e20e24512838d069a004c03c802f02a600cc4e1810f03c6449481a90290b7240ba019c30907f2112c2088105034e0444006863b0c6a07240b9805f14b60db43858a590dce44aa018c2eb0822041400d80330052069c08886390046004c03c802f00620ae43f380b9053e118c05083a50742296c05189c3141605542df805b00ae28a44d8856b06a603f2018c0a9001a18e401882a102b202141e889db04661aec26d8881020a003c2078fc90982073c2f981510ed100ce07982eb006216cc054402980520cc4175841c805300cc00980550066057c01480a100f60d7c1b1835d001a004c03284110c6a01241e1857708a10126006801300be03ec00d8411020a18ec31a870f0c5a012450389e1043227a203dc15f08020fc400d8411020a0034007840f0026053436683a90e2618642b9856f03ce082c14683650c5a01ec50340558c7618e419b80d50a5d00ce198801b0c7618e401982eb083a0d841b783670a5e0152019c33100661074006801301f206c402f403380361044082876900523f2431d840f0c72004c1f8803300fe008c0e7809b0a5a156406a87cd03221ce204dc411081e08341bf89d880ff00a41f880330802006c2088105001a003c2078013108a1bd41c3819d022a06940e0805f00c2166c41781d306da0a6c10581e9009d00ce31d81f7034207fc1c387188053006c2088105081e00cc1f8811900e204a40148769011215641bf8a1900aa065411889af051a048429b89d90f9e07ea02ac411020a103c31a816308a20172019c03302d2080a00dc05500360324014c1b705d601fc08e815f00e200a4396809a81930b5c07a91fd01a6064a05cc3f900661f9a059c01d0725026e0ca82310c76103c31c87cd04f21e1c39c402981ea0414006800f032a08c4014857f029a018c08b8342805300340fa846101ad006e00d809b003a1e7c3178fdd003a104420780291f4d026e00e8411081e45cc81c915d067e45aa04cc00d081e20c42ad40858fce0a841e780a880c70034007815f06be053200dc01b07de0fc418a806300360fc41f782490911018e00d848900aa006c19e809b01421044007863900c6021406480230222026405c83cd079e02cc0a880fb0d4102e600e80a105420f6405c40c9801e07b41c0819c813300741f7809b0f6a10441e180a10c72008c08885d5013202cc1ec83cd0173036c28083ec8167026c20881110165021604d80550036) (ReplayFast.packedGroup 6 0x560028017002a05c416b87e70c16104406a877716d1005605a802a801f0064001800f1fee1f1c842400f803200ac00a848f001e016428d903e802b006400680150a363c1c0058f62802b006400686e300560edc00280090036002c79d4001802a1b6c00080e7116a0a4c015401580020064001907d005601ec7c8800b0065000e00a8005002e03a49038003008600640008021043a09948b087ef01c90086002801500320a8c10c8b4f00d9005600280e9240e013c47c800300861c5400c80090002031c10f822104ca097c00a832722d23a2c74391610fde458c8b282a70f36032c27c86ef0aca16ea00ac0e9240e006411082a3000a16c407540038006010c36f8005003200240158097011201ec00d8021002a1f1c7d380131e0d005600a8fda804300847ec401b9f36006c7b14003805600dc00e80430dbe1fbc0018019082200340664043803200ac208808d00e601bc02886db0092012c0028043208501460248005002e00ac046806f00e6006420880a500a20034029851d06aa3e740098f3e80a7026c7f64051811a0064015806f00e61044025c53b000a0cac05280eb012a04f403c91d90f7a0af4066816b0c8e32b2024c02b011a01bc0398019000a000420891671fa20cac03c80868087463c7ce8fdd01a2004c1318f3e806f044c0154019800a005c050801900263c8400280370056111401180ef006211bc4294019800a005c01b802b0456006402f80428033001400b80a1006e182c16b87e705760bfc17e82fb005608ac00c80d9095233cc02980ef00ea01bc21e802d1f06019c3428b6902ed010e002801700563bdc03780b2806f001400b80e28057010c0118005005600fc8b6402b808645bc0028037009218dc31986db0dbe45c48b9800f00563e4c83f800b001a3cd2024c04322de104428e91710f8e40e2021c005002e43c201bc00122b900ce0068f32802b005479e4027800a00fc062402180263cea00dcf9f07323e6200ac0131f35003e07492070552126c04282210dd6016a006c0df000b02340068653030e022c11189bf136e024c10082d1004e001409f826d108a0a8404783f109aa075c2fc80c30c2602ea006d123001e012c0288061002a0084006806f00e63f2400980d30f9e06dc3058f8b225e0dec0988f8f01220aea006c021002a0184007801b2246003425484ad1f92006400981b705ae182c00386bd01b20dec02082ff09d24a42006c061004201440259123128e0a0c02b88d3225e160402486d90f9e0e1c3cb8043001a027a010d123038a00540308051001e448c01087cf225e41c42998d2311ae02c48f88b2d2251008600a80610096003c00d87cf002300840f581b705ae182c040838102f62da43d882eb022a1ddc25f80a9006e030400881f10b3e18ec2e08434802b0234025864300c2003c891806f00e63f2411382d7006600547c684e11df101860259123011a01d4053887502e1017e22280ee8097012c028c01b2249012e025805100be448c05a909a80bf012c895800f2246018432080c900be42c2030c04b044e02fa02fc50d01ce22d402f823700e1014610b9123009602d40b8404b80a2012c3e78fc8809701441c386f5001e448c025814322590146897912b0cb2448a007c00f2241006e05680d71f9206dc30583a305ae104489180510c8e200c895801b00c23c14035801300823d84254806280c3008c91182a30a3624d406d80608037014432388032256448c270801b205d014606b8fc90c160a8c011922300a200bc222808901de1b6c0de80da80a3035c7e4912300a2004c797853d1e610146073912300a2039c89188a31f15036e891848d013e0adc87440d78226448a056c0012241000e00180ac81ab000c8f640cf80061bea066c00303650316001814e812f000c04b40898006022204dc0030255021e001814080f7000c03d408180060c12035c0030d91004e00180128023000c00840438006069201bc003033d00ce035821a805b005c0b8400d801a0592013c0270401005600a8036801700cc001c0030015003e01281c52245002e0408017001e042c00080cf0086002c0b88087014243bc878807502ae00b487d40878102005c007810b02e2033c0008043013603148ae9173065614ec04380eb0e4645b2062c0750275026e062800e8103095c00780e7021642ac39380752245003e10780cf0086003c06a80d721e6020400382f922fa0294015917681030354879903b22f606d4185808d013603a436580cd01023e5206bc2572249035612b80172249034606880e8819f000c0678107021242ec00180cf021202d48b540d381ce01460288726819f41fc001885900ea033c10080b320e1033e00b825720e101ae15a806a819302d489140bf811a029c8914083a1e23c8404190ee817345ac379917680ab14cc02a40b184024092055c589019e3e42053c0750a51007600e86e4814b007435440a3803a0cfa028c01d00a1026e00e8628813300740bc402b803a00aa04bc01d0259025600e81c2811300740a54087803a11f2034c01d00d1021600e887c80ff00746ad407b803a21ba03cc01d046901c600e835880cb00740ee4063803a1cd2030c01d010d017e00e868680bb00741ce405b803a1f6a02cc01d0815015e00e87b280ab00740dd4053803a1e4a027c01d0e95013600e87488093)) (q (ReplayFast.packedGroup 4 0x11400240118002001400b844500220064050910705ae001c305803109521af400d848d2225006e00086c30546005c0329112803300c40758445000a004400c8029082e16d4261826323b2203c8e78427016e00f401d8847048a14b42af85df02a6049417283210036079403e813a803700046e080cf1c2d0066222807f000200442228005002e028488382d7000e182c1519113091a019440480fe80231114034800501be001400b8445003602d401680190a1a143c0178021204200040028017014200447f94021800a005c05082d70a66011c01a401b800a005c05e4019800a005c05081b70a1e0e1c01680b520390056000807722bd000e0008003002e02bc79b915f21e645ac00980091f2a02e40378063002a12a40b880070c1606dc16b837b0081005600080e7116a013447988cd1036227c09c80392389003e00b8f2100123d02001c003001e004c00a801b00323d1406e8f088037004c00b8f21001204c41358f0c802b3d0c0518f0a801f000c00b800f002a02d40b887cf026200747cf4015802a006600b8009010500560559168801f457405190388007000c8b9800f04d64192007c0dd2085000e00b800921f500060008003006e003c7ed86db00321044013851d1fad000e0078001000600642088015210e1b6c28e80272105) (q (ReplayFast.packedGroup 3 0x1400b800101423c84009801121e10006000800b0c1606dc1d182d7000a001c00b80e70046234401f800300123cdc8bb80131f2a010409391788013001400c80150016008c01f800304d63c1c002801d0012004c7cc82e11f3d000e000800b0c1606dc1d18019000a000c00b8f3522d645b40098f93057645bc048809922e1002e0078fd3011a006c0078019002a3cd42cb800b20fe40e42878054803700048b5800f8002006400a80050012003c0898fd4801f001400e800f00363d7402e800b1f59006e00e809d02ea3e7c005908a801f003c04e8efe8033009400f8eff02263cd2008c01d1efd00360068011002a) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36498 : (runProg 6 (evenMask 217) (s36498,get4 s36498 0) p36498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 24] [63] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h25 h34 h50 h51 h57 h69 h74 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s36498 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3331,(R Z7188 u74 74),(R u1 Z13 1)⟩,⟨Z777,Z4421,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5409,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z6238,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z257,Z3512,(R (R Z7346 u25 25) u89 89),Z257⟩,⟨Z1025,Z4789,Z1025,Z1025⟩,⟨(R Z1894 u33 33),Z5674,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2677,Z6444,Z2677,Z2677⟩⟩,⟨⟨Z403,Z3771,Z7532,Z403⟩,⟨(R u96 Z1244 96),Z5070,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2125,Z5809,Z2125,Z2125⟩,⟨Z2989,Z6742,Z2989,Z2989⟩⟩,⟨⟨Z638,Z4001,(R (R (R Z7718 u25 25) u89 89) u118 118),Z638⟩,⟨(R u85 Z1506 85),Z5242,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2295,(R Z6036 u74 74),Z2295,Z2295⟩,⟨(R Z3131 u57 57),Z6952,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3380,(R Z7212 u74 74),(R u65 Z125 65)⟩,⟨(R (R Z908 u2 2) u50 50),Z4509,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5479,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6276 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z293,Z3615,(R Z7403 u101 101),Z293⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4871,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1973 u98 98) u101 101) u118 118),Z5697,(R (R (R Z1973 u98 98) u101 101) u118 118),(R (R (R Z1973 u98 98) u101 101) u118 118)⟩,⟨(R Z2755 u50 50),(R (R (R Z6516 u25 25) u89 89) u118 118),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z518,Z3829,(R (R Z7579 u25 25) u89 89),Z518⟩,⟨Z1360,Z5125,Z1360,Z1360⟩,⟨(R Z2183 u98 98),Z5855,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6795 u25 25) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4069,Z7781,(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z5266,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2343 u101 101),Z6100,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3166,(R Z7009 u101 101),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z173,Z3430,(R (R (R Z7245 u25 25) u74 74) u89 89),Z173⟩,⟨(R Z958 u51 51),Z4624,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 Z1820 34),Z5573,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2552 113),Z6324,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z321 u3 3),Z3649,(R (R Z7441 u25 25) u89 89),(R Z321 u3 3)⟩,⟨(R (R Z1172 u21 21) u55 55),Z4932,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z2025 u101 101),Z5733,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6602 u101 101),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z554,Z3862,(R Z7606 u101 101),Z554⟩,⟨(R Z1407 u89 89),Z5146,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2223,Z5872,Z2223,Z2223⟩,⟨Z3051,(R (R Z6838 u25 25) u89 89),Z3051,Z3051⟩⟩,⟨⟨Z706,Z4164,Z7820,Z706⟩,⟨(R u32 Z1578 32),Z5306,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6143,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,Z7080,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z189,Z3462,(R (R Z7285 u74 74) u118 118),Z189⟩,⟨Z991,Z4716,Z991,Z991⟩,⟨(R Z1866 u98 98),Z5633,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2647,Z6396,Z2647,Z2647⟩⟩,⟨⟨Z354,Z3706,Z7488,Z354⟩,⟨(R u32 Z1203 32),Z5028,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),Z5758,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),Z6668,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z600,Z3880,(R (R Z7699 u25 25) u89 89),Z600⟩,⟨(R u96 Z1445 96),Z5188,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z5974,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z6904 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z745,Z4288,Z745,Z745⟩,⟨(R u32 Z1627 32),Z5371,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),(R Z6182 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7145 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R (R Z7194 u74 74) u101 101),(R u65 Z23 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4448,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5415,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2465 48),(R (R Z6249 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z267,Z3528,(R (R Z7351 u25 25) u89 89),Z267⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨Z1927,Z5679,Z1927,Z1927⟩,⟨(R u49 Z2686 49),(R (R Z6498 u25 25) u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R Z7540 u101 101),(R u65 Z447 65)⟩,⟨Z1307,Z5078,Z1307,Z1307⟩,⟨Z2135,Z5813,Z2135,Z2135⟩,⟨Z2993,(R Z6755 u74 74),Z2993,Z2993⟩⟩,⟨⟨(R Z644 u9 9),Z4017,(R (R (R Z7724 u25 25) u89 89) u118 118),(R Z644 u9 9)⟩,⟨(R Z1515 u89 89),Z5252,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2312,Z6044,Z2312,Z2312⟩,⟨Z3147,(R Z6963 u101 101),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3392,(R (R Z7219 u74 74) u101 101),(R u65 Z129 65)⟩,⟨Z923,Z4572,Z923,Z923⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5501,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6290,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3619,Z7410,(R Z297 u69 69)⟩,⟨Z1114,Z4891,Z1114,Z1114⟩,⟨Z1977,Z5702,Z1977,Z1977⟩,⟨(R u119 Z2818 119),(R (R Z6530 u25 25) u89 89),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3842,(R (R (R Z7583 u25 25) u89 89) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨Z1378,Z5129,Z1378,Z1378⟩,⟨(R (R Z2187 u74 74) u98 98),Z5859,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3031,Z6804,Z3031,Z3031⟩⟩,⟨⟨Z676,Z4089,(R Z7788 u118 118),Z676⟩,⟨(R u96 Z1556 96),Z5274,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2347 u101 101),Z6108,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3179,Z7053,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z177,Z3437,(R (R Z7266 u74 74) u101 101),Z177⟩,⟨Z967,Z4653,Z967,Z967⟩,⟨Z1826,Z5583,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6340,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z3661,Z7455,Z333⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4981,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u48 Z2039 48),Z5741,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2862 u55 55),(R Z6620 u101 101),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z560,Z3866,Z7612,Z560⟩,⟨Z1411,Z5158,Z1411,Z1411⟩,⟨Z2229,(R Z5934 u118 118),Z2229,Z2229⟩,⟨Z3056,(R (R Z6858 u101 101) u118 118),Z3056,Z3056⟩⟩,⟨⟨Z721,Z4201,(R Z7847 u118 118),Z721⟩,⟨(R u32 Z1582 32),Z5318,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),(R Z6152 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3235 u55 55),(R (R Z7096 u25 25) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z193,Z3488,(R Z7302 u118 118),Z193⟩,⟨Z1001,Z4741,Z1001,Z1001⟩,⟨(R Z1870 u98 98),Z5643,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6406 u25 25) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z372,Z3724,(R Z7496 u118 118),Z372⟩,⟨(R u32 Z1215 32),Z5057,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z5775,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z6680 u118 118),Z2962,Z2962⟩⟩,⟨⟨(R Z614 u74 74),Z3884,(R (R Z7704 u25 25) u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1452 96),Z5194,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R Z6000 u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3107,(R (R Z6921 u25 25) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z749,Z4344,Z749,Z749⟩,⟨(R u32 Z1632 32),Z5376,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),(R (R Z6202 u74 74) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3317,Z7155,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3357,(R Z7199 u74 74),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4468,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5447,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2473 112),Z6260,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z284,Z3542,(R Z7375 u101 101),Z284⟩,⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z1932,Z5687,Z1932,Z1932⟩,⟨Z2737,(R (R (R Z6502 u25 25) u89 89) u101 101),Z2737,Z2737⟩⟩,⟨⟨Z472,Z3811,Z7546,Z472⟩,⟨Z1333,Z5097,Z1333,Z1333⟩,⟨Z2146,Z5832,Z2146,Z2146⟩,⟨Z2997,(R Z6771 u101 101),Z2997,Z2997⟩⟩,⟨⟨Z650,Z4032,(R (R Z7731 u25 25) u89 89),Z650⟩,⟨(R u32 Z1522 32),Z5258,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6066,Z2327,Z2327⟩,⟨Z3154,(R (R Z6983 u25 25) u89 89),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z158,Z3397,(R Z7224 u74 74),Z158⟩,⟨Z929,Z4596,Z929,Z929⟩,⟨Z1809,Z5526,Z1809,Z1809⟩,⟨(R u113 Z2506 113),Z6300,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z302,Z3635,Z7417,Z302⟩,⟨(R u85 Z1122 85),Z4910,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1995,Z5706,Z1995,Z1995⟩,⟨(R u119 Z2830 119),Z6576,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z541,Z3852,(R Z7597 u101 101),Z541⟩,⟨Z1385,Z5137,Z1385,Z1385⟩,⟨Z2203,Z5864,Z2203,Z2203⟩,⟨Z3041,(R Z6813 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z680,Z4104,(R Z7800 u101 101),Z680⟩,⟨(R u96 Z1560 96),Z5284,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),Z6116,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3184,Z7068,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z181,Z3446,(R (R Z7271 u74 74) u101 101),Z181⟩,⟨Z972,Z4668,Z972,Z972⟩,⟨Z1850,Z5592,Z1850,Z1850⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R Z6360 u25 25) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z345,Z3668,(R Z7466 u101 101),Z345⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4996,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u48 Z2047 48),Z5745,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2872 119),Z6632,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z564,Z3871,Z7617,Z564⟩,⟨(R u32 Z1420 32),Z5164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨Z3080,Z6866,Z3080,Z3080⟩⟩,⟨⟨Z736,Z4217,Z736,Z736⟩,⟨(R u96 Z1602 96),Z5339,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),Z6164,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3255 119),(R (R Z7119 u25 25) u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3495,(R (R Z7321 u25 25) u89 89),(R u1 Z205 1)⟩,⟨Z1015,Z4757,Z1015,Z1015⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨Z2666,(R Z6418 u101 101),Z2666,Z2666⟩⟩,⟨⟨Z378,Z3760,(R (R (R Z7514 u25 25) u89 89) u101 101),Z378⟩,⟨(R u32 Z1221 32),Z5062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5786,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6688 u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z620,Z3942,(R (R (R Z7709 u25 25) u89 89) u101 101),Z620⟩,⟨Z1463,Z5211,Z1463,Z1463⟩,⟨(R u112 Z2273 112),(R Z6010 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3114,(R (R Z6935 u25 25) u89 89),Z3114,Z3114⟩⟩,⟨⟨Z765,Z4369,Z765,Z765⟩,⟨(R u96 Z1644 96),Z5386,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),(R Z6212 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3321,(R Z7166 u118 118),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3373,(R (R (R Z7204 u25 25) u74 74) u89 89),(R u65 Z115 65)⟩,⟨Z894,Z4492,Z894,Z894⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5459,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),Z6268,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z289,Z3575,Z7397,Z289⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4863,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1941 34),Z5693,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨Z2748,(R (R Z6508 u25 25) u89 89),Z2748,Z2748⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3817,Z7551,(R (R Z481 u2 2) u9 9)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5105,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2155,Z5847,Z2155,Z2155⟩,⟨Z3006,Z6784,Z3006,Z3006⟩⟩,⟨⟨Z660,Z4045,(R Z7774 u101 101),Z660⟩,⟨(R u32 Z1532 32),Z5262,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,Z6080,Z2334,Z2334⟩,⟨Z3158,(R (R (R Z6987 u25 25) u89 89) u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3418,(R (R (R (R Z7240 u25 25) u74 74) u89 89) u101 101),(R (R Z162 u2 2) u3 3)⟩,⟨(R Z933 u81 81),Z4609,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u113 Z2513 113),(R (R Z6308 u25 25) u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z314,Z3642,(R (R (R Z7436 u25 25) u89 89) u101 101),Z314⟩,⟨(R u85 Z1129 85),Z4921,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u119 Z2013 119),Z5721,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z6592,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z547,Z3858,Z7602,Z547⟩,⟨Z1403,Z5142,Z1403,Z1403⟩,⟨Z2208,Z5868,Z2208,Z2208⟩,⟨Z3047,(R (R Z6833 u25 25) u89 89),Z3047,Z3047⟩⟩,⟨⟨Z694,Z4124,(R Z7806 u101 101),Z694⟩,⟨(R u32 Z1574 32),Z5300,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R (R Z6128 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3208 u118 118),Z7075,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z185,Z3454,(R Z7280 u74 74),Z185⟩,⟨(R Z986 u81 81),Z4700,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z6380,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u69 69),Z3699,Z7477,(R Z349 u69 69)⟩,⟨Z1191,Z5012,Z1191,Z1191⟩,⟨(R u112 Z2061 112),Z5750,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2924 113),Z6648,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z588,Z3876,Z7630,Z588⟩,⟨(R u32 Z1431 32),Z5183,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2239,(R Z5962 u74 74),Z2239,Z2239⟩,⟨Z3093,Z6886,Z3093,Z3093⟩⟩,⟨⟨Z740,Z4232,Z740,Z740⟩,⟨(R u96 Z1606 96),Z5359,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R Z6172 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7123 u25 25) u89 89) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3503,(R Z7327 u118 118),Z247⟩,⟨Z1019,Z4773,Z1019,Z1019⟩,⟨Z1886,Z5666,Z1886,Z1886⟩,⟨Z2673,Z6428,Z2673,Z2673⟩⟩,⟨⟨Z391,Z3764,(R (R Z7519 u25 25) u89 89),Z391⟩,⟨(R u96 Z1236 96),Z5066,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2112,Z5800,Z2112,Z2112⟩,⟨Z2984,Z6718,Z2984,Z2984⟩⟩,⟨⟨Z627,Z3985,(R (R (R Z7713 u25 25) u89 89) u118 118),Z627⟩,⟨(R (R Z1491 u21 21) u25 25),Z5230,(R (R Z1491 u21 21) u25 25),(R (R Z1491 u21 21) u25 25)⟩,⟨(R u112 Z2280 112),Z6026,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3121,Z6940,Z3121,Z3121⟩⟩,⟨⟨Z772,Z4397,Z772,Z772⟩,⟨(R u96 Z1648 96),Z5394,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),(R Z6228 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3325,(R (R Z7180 u74 74) u101 101),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3333,(R Z7189 u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4424,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5410,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),Z6240,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z261,Z3514,(R (R Z7347 u25 25) u89 89),Z261⟩,⟨Z1027,Z4816,Z1027,Z1027⟩,⟨(R Z1896 u33 33),Z5675,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2678,Z6446,Z2678,Z2678⟩⟩,⟨⟨Z404,Z3773,Z7536,Z404⟩,⟨(R u96 Z1245 96),Z5071,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z5810,Z2131,Z2131⟩,⟨Z2990,(R Z6749 u74 74),Z2990,Z2990⟩⟩,⟨⟨(R Z639 u9 9),Z4005,(R (R Z7720 u25 25) u89 89),(R Z639 u9 9)⟩,⟨(R u85 Z1507 85),Z5247,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2301,Z6038,Z2301,Z2301⟩,⟨Z3135,Z6953,Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3382,(R Z7213 u74 74),(R u65 Z126 65)⟩,⟨Z920,Z4512,Z920,Z920⟩,⟨(R (R Z1787 u3 3) u33 33),Z5480,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2482 112),Z6282,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3616,Z7404,(R Z294 u69 69)⟩,⟨Z1095,Z4874,Z1095,Z1095⟩,⟨(R (R Z1974 u101 101) u118 118),Z5698,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z2756 u50 50),(R (R Z6524 u25 25) u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z519,Z3830,(R (R (R Z7580 u25 25) u89 89) u101 101),Z519⟩,⟨Z1368,Z5126,Z1368,Z1368⟩,⟨(R (R Z2184 u74 74) u98 98),Z5856,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6797,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z7782 u118 118),(R Z669 u69 69)⟩,⟨(R u96 Z1547 96),Z5267,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R Z6102 u74 74),Z2344,Z2344⟩,⟨Z3167,(R Z7010 u101 101),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z174,Z3433,(R (R (R Z7246 u25 25) u74 74) u89 89),Z174⟩,⟨(R (R Z959 u3 3) u51 51),Z4625,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u34 Z1821 34),Z5574,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2557 113),Z6328,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3651,(R (R Z7442 u25 25) u89 89),(R Z323 u3 3)⟩,⟨(R Z1173 u55 55),Z4942,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2032 48),Z5734,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R Z6604 u101 101),Z2840,Z2840⟩⟩,⟨⟨Z556,Z3863,(R (R Z7607 u101 101) u118 118),Z556⟩,⟨(R Z1408 u89 89),Z5147,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2224,Z5883,Z2224,Z2224⟩,⟨Z3052,(R Z6848 u101 101),Z3052,Z3052⟩⟩,⟨⟨Z707,Z4172,(R Z7824 u118 118),Z707⟩,⟨(R u32 Z1579 32),Z5308,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6146,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3232 u55 55),Z7081,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z190,Z3463,(R Z7290 u74 74),Z190⟩,⟨Z992,Z4720,Z992,Z992⟩,⟨(R Z1867 u98 98),Z5634,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2648,Z6398,Z2648,Z2648⟩⟩,⟨⟨Z356,Z3710,(R (R Z7490 u25 25) u89 89),Z356⟩,⟨(R u32 Z1206 32),Z5052,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),Z5760,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z6670,Z2946,Z2946⟩⟩,⟨⟨Z611,Z3881,(R (R (R Z7700 u25 25) u89 89) u118 118),Z611⟩,⟨(R u96 Z1446 96),Z5189,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3103,(R (R (R Z6906 u25 25) u74 74) u89 89),Z3103,Z3103⟩⟩,⟨⟨Z746,Z4296,Z746,Z746⟩,⟨(R u32 Z1628 32),Z5372,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),(R Z6184 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7146 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7195 u74 74),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4452,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5416,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2466 48),(R (R Z6250 u25 25) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z269 u2 2),Z3531,(R (R Z7352 u25 25) u89 89),(R Z269 u2 2)⟩,⟨Z1034,Z4842,Z1034,Z1034⟩,⟨Z1928,Z5681,Z1928,Z1928⟩,⟨(R u49 Z2687 49),(R (R Z6499 u25 25) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R (R Z7541 u101 101) u118 118),(R u65 Z450 65)⟩,⟨Z1327,Z5083,Z1327,Z1327⟩,⟨Z2136,Z5814,Z2136,Z2136⟩,⟨Z2994,(R (R Z6756 u74 74) u101 101),Z2994,Z2994⟩⟩,⟨⟨Z645,Z4021,(R (R (R Z7725 u25 25) u89 89) u118 118),Z645⟩,⟨Z1519,Z5253,Z1519,Z1519⟩,⟨Z2313,Z6050,Z2313,Z2313⟩,⟨Z3150,Z6965,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3393,(R Z7220 u74 74),(R u65 Z130 65)⟩,⟨Z925,Z4577,Z925,Z925⟩,⟨Z1796,Z5505,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6294,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3620,(R (R Z7412 u25 25) u89 89),(R Z298 u69 69)⟩,⟨(R Z1116 u21 21),Z4900,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1981,Z5703,Z1981,Z1981⟩,⟨(R u119 Z2821 119),(R (R Z6532 u25 25) u89 89),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3847,(R (R Z7585 u25 25) u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨Z1380,Z5131,Z1380,Z1380⟩,⟨(R (R Z2188 u74 74) u98 98),Z5860,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3032,(R (R Z6807 u25 25) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z677,Z4093,(R Z7789 u118 118),Z677⟩,⟨(R u96 Z1557 96),Z5280,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨Z3180,Z7054,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z178,Z3439,(R (R (R Z7267 u74 74) u101 101) u118 118),Z178⟩,⟨Z968,Z4656,Z968,Z968⟩,⟨Z1828,Z5585,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6348,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z334,Z3663,(R Z7456 u118 118),Z334⟩,⟨(R u119 Z1181 119),Z4989,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2041 48),Z5742,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2864 u55 55),(R Z6624 u101 101),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z561,Z3868,(R Z7613 u118 118),Z561⟩,⟨(R Z1412 u89 89),Z5159,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2230,Z5946,Z2230,Z2230⟩,⟨Z3075,(R Z6860 u101 101),Z3075,Z3075⟩⟩,⟨⟨(R Z723 u74 74),Z4204,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),Z5335,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6158,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3236 u55 55),(R Z7099 u101 101),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3489,(R (R Z7309 u25 25) u89 89),(R u1 Z195 1)⟩,⟨Z1005,Z4743,Z1005,Z1005⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨Z2660,(R (R Z6407 u25 25) u89 89),Z2660,Z2660⟩⟩,⟨⟨Z374,Z3756,Z7499,Z374⟩,⟨(R u32 Z1216 32),Z5058,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨Z2965,(R Z6682 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z616,Z3885,(R (R (R Z7705 u25 25) u89 89) u101 101),Z616⟩,⟨(R u96 Z1456 96),Z5197,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z6002,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3108,(R Z6924 u101 101),Z3108,Z3108⟩⟩,⟨⟨Z761,Z4352,Z761,Z761⟩,⟨(R u32 Z1636 32),Z5377,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R Z6206 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3318,(R Z7158 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3359,(R Z7200 u74 74),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4477,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u34 Z1723 34),Z5448,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2474 112),(R Z6262 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z285,Z3564,Z7380,Z285⟩,⟨Z1040,Z4854,Z1040,Z1040⟩,⟨Z1934,Z5689,Z1934,Z1934⟩,⟨Z2742,(R (R (R Z6503 u25 25) u89 89) u101 101),Z2742,Z2742⟩⟩,⟨⟨Z475,Z3813,(R Z7547 u118 118),Z475⟩,⟨Z1348,Z5101,Z1348,Z1348⟩,⟨(R u34 Z2150 34),Z5834,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2998,Z6779,Z2998,Z2998⟩⟩,⟨⟨Z651,Z4033,(R (R Z7732 u25 25) u89 89),Z651⟩,⟨(R u32 Z1523 32),Z5259,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R Z6070 u101 101),Z2328,Z2328⟩,⟨(R Z3155 u117 117),(R (R (R Z6984 u25 25) u89 89) u101 101),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z159,Z3399,(R Z7225 u74 74),Z159⟩,⟨(R Z930 u81 81),Z4597,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1812,Z5529,Z1812,Z1812⟩,⟨(R u113 Z2508 113),(R (R Z6305 u25 25) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3637,(R Z7418 u118 118),Z308⟩,⟨(R u85 Z1124 85),Z4911,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1998 u55 55),Z5707,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2831 119),Z6580,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z542,Z3854,Z7598,Z542⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2204,Z5865,Z2204,Z2204⟩,⟨Z3044,(R (R Z6830 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z688,Z4109,(R Z7801 u101 101),Z688⟩,⟨(R u96 Z1561 96),Z5287,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),Z6118,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R (R Z7071 u25 25) u89 89),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z182,Z3449,(R Z7272 u74 74),Z182⟩,⟨(R Z983 u81 81),Z4676,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1851,Z5593,Z1851,Z1851⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6370 u101 101),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z346,Z3670,(R Z7469 u118 118),Z346⟩,⟨(R u85 Z1188 85),Z5001,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2048 48),Z5746,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2873 119),(R Z6634 u118 118),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z565,Z3873,Z7620,Z565⟩,⟨(R u32 Z1425 32),Z5167,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z5956,Z2236,Z2236⟩,⟨Z3086,Z6872,Z3086,Z3086⟩⟩,⟨⟨Z737,Z4221,Z737,Z737⟩,⟨(R u96 Z1603 96),Z5342,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),Z6166,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3256,(R (R (R Z7120 u25 25) u89 89) u101 101),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3496,Z7323,(R u1 Z207 1)⟩,⟨Z1016,Z4758,Z1016,Z1016⟩,⟨Z1880,Z5661,Z1880,Z1880⟩,⟨Z2670,(R Z6420 u101 101),Z2670,Z2670⟩⟩,⟨⟨Z379,Z3761,(R (R Z7515 u25 25) u89 89),Z379⟩,⟨(R u96 Z1229 96),Z5063,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5787,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6708,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z3973,(R (R (R Z7710 u25 25) u89 89) u101 101),Z621⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R u112 Z2274 112),(R Z6012 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,Z6937,Z3115,Z3115⟩⟩,⟨⟨Z767,Z4373,Z767,Z767⟩,⟨(R u96 Z1645 96),Z5388,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R (R Z6214 u74 74) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3322,(R Z7174 u74 74),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3375,(R Z7206 u74 74),(R u65 Z116 65)⟩,⟨(R Z904 u2 2),Z4496,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5476,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2478 112),Z6270,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z290,Z3589,Z7398,Z290⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4865,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u34 Z1943 34),Z5694,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2749,(R (R Z6510 u25 25) u89 89),Z2749,Z2749⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3823,Z7555,(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5110,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u34 Z2156 34),Z5849,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3009,(R Z6785 u101 101),Z3009,Z3009⟩⟩,⟨⟨Z663,Z4049,(R Z7777 u118 118),Z663⟩,⟨(R u32 Z1533 32),Z5263,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R Z6084 u118 118),Z2337,Z2337⟩,⟨Z3163,(R (R Z6989 u25 25) u89 89),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3420,(R (R (R Z7241 u25 25) u74 74) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z934 u81 81),Z4613,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1817,Z5547,Z1817,Z1817⟩,⟨(R u113 Z2518 113),Z6314,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z315,Z3644,(R (R Z7437 u25 25) u89 89),Z315⟩,⟨(R Z1147 u118 118),Z4926,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u119 Z2020 119),Z5723,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6596,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z548,Z3859,Z7603,Z548⟩,⟨Z1404,Z5143,Z1404,Z1404⟩,⟨Z2209,Z5869,Z2209,Z2209⟩,⟨Z3048,(R (R (R Z6834 u25 25) u89 89) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z695,Z4148,(R Z7807 u101 101),Z695⟩,⟨(R u32 Z1575 32),Z5303,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6134,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3210 u118 118),Z7076,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z186,Z3455,(R Z7281 u74 74),Z186⟩,⟨(R Z988 u81 81),Z4704,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1863,Z5618,Z1863,Z1863⟩,⟨Z2628,(R Z6382 u118 118),Z2628,Z2628⟩⟩,⟨⟨(R Z350 u69 69),Z3701,(R Z7480 u118 118),(R Z350 u69 69)⟩,⟨(R u119 Z1192 119),Z5014,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),Z5751,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),Z6652,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z590,Z3877,Z7632,Z590⟩,⟨(R u32 Z1432 32),Z5184,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2240,(R Z5964 u74 74),Z2240,Z2240⟩,⟨Z3094,Z6888,Z3094,Z3094⟩⟩,⟨⟨Z741,Z4236,Z741,Z741⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),(R Z6174 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7125 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z249,Z3505,Z7330,Z249⟩,⟨Z1021,Z4774,Z1021,Z1021⟩,⟨Z1891,Z5668,Z1891,Z1891⟩,⟨Z2674,(R Z6430 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z392,Z3765,(R (R Z7520 u25 25) u89 89),Z392⟩,⟨(R u96 Z1238 96),Z5067,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,Z5801,Z2113,Z2113⟩,⟨Z2985,(R (R Z6720 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨Z628,Z3989,(R (R Z7715 u25 25) u89 89),Z628⟩,⟨(R u85 Z1500 85),Z5235,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),Z6030,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3125,(R Z6941 u118 118),Z3125,Z3125⟩⟩,⟨⟨Z773,Z4404,Z773,Z773⟩,⟨(R u96 Z1649 96),Z5404,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z6230 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3326,(R (R Z7183 u74 74) u118 118),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R (R (R Z7191 u25 25) u74 74) u89 89),(R u65 Z19 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4433,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5411,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2461 48),Z6242,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z262,Z3515,(R (R (R Z7348 u25 25) u89 89) u118 118),Z262⟩,⟨Z1029,Z4821,Z1029,Z1029⟩,⟨(R Z1897 u33 33),Z5677,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2679,Z6448,Z2679,Z2679⟩⟩,⟨⟨Z405,Z3774,Z7537,Z405⟩,⟨(R u96 Z1247 96),Z5072,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2133,Z5811,Z2133,Z2133⟩,⟨Z2991,(R Z6751 u74 74),Z2991,Z2991⟩⟩,⟨⟨(R Z640 u9 9),Z4009,(R (R Z7721 u25 25) u89 89),(R Z640 u9 9)⟩,⟨Z1508,Z5248,Z1508,Z1508⟩,⟨Z2305,Z6040,Z2305,Z2305⟩,⟨Z3141,(R Z6954 u118 118),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R (R (R Z7216 u25 25) u74 74) u89 89),(R u65 Z127 65)⟩,⟨Z921,Z4536,Z921,Z921⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5485,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6284,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3617,(R Z7406 u118 118),(R Z295 u69 69)⟩,⟨Z1108,Z4875,Z1108,Z1108⟩,⟨(R (R (R Z1975 u98 98) u101 101) u118 118),Z5700,(R (R (R Z1975 u98 98) u101 101) u118 118),(R (R (R Z1975 u98 98) u101 101) u118 118)⟩,⟨(R Z2757 u50 50),(R (R Z6526 u25 25) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z522,Z3831,(R (R Z7581 u25 25) u89 89),Z522⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R Z2185 u74 74),Z5857,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6799,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4081,Z7785,(R Z670 u69 69)⟩,⟨(R u96 Z1548 96),Z5271,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u101 101),(R Z6104 u74 74),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3175,Z7025,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z175,Z3434,(R (R (R Z7247 u25 25) u74 74) u89 89),Z175⟩,⟨(R (R Z960 u3 3) u51 51),Z4629,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 Z1822 34),Z5576,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2574 u98 98) u118 118),(R Z6330 u118 118),(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3658,(R (R Z7443 u25 25) u89 89),(R Z326 u3 3)⟩,⟨(R u85 Z1175 85),Z4956,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2035 48),Z5738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2852,(R Z6606 u101 101),Z2852,Z2852⟩⟩,⟨⟨Z557,Z3864,(R Z7610 u101 101),Z557⟩,⟨(R Z1409 u89 89),Z5152,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2225,(R Z5887 u74 74),Z2225,Z2225⟩,⟨Z3054,Z6855,Z3054,Z3054⟩⟩,⟨⟨(R Z718 u74 74),Z4181,(R Z7826 u118 118),(R Z718 u74 74)⟩,⟨(R u32 Z1580 32),Z5309,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6148,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3233 u55 55),(R (R Z7084 u25 25) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z191,Z3465,(R Z7292 u74 74),Z191⟩,⟨Z993,Z4732,Z993,Z993⟩,⟨(R Z1868 u98 98),Z5635,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6400,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z357,Z3716,Z7492,Z357⟩,⟨(R u32 Z1209 32),Z5053,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),Z5764,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z6672,Z2958,Z2958⟩⟩,⟨⟨(R Z612 u74 74),Z3882,(R (R Z7702 u25 25) u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1450 96),Z5191,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z5996,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,(R (R Z6909 u74 74) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z747,Z4333,Z747,Z747⟩,⟨(R u32 Z1629 32),Z5373,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6190 u25 25) u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7147 u101 101) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7196 u74 74),(R u65 Z27 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4460,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5417,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),(R (R Z6251 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3536,(R Z7371 u101 101),(R Z270 u2 2)⟩,⟨Z1035,Z4843,Z1035,Z1035⟩,⟨(R u34 Z1930 34),Z5683,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2698 49),(R (R Z6500 u25 25) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3800,(R Z7544 u101 101),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1329 u25 25),Z5087,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u34 Z2144 34),Z5815,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2995,(R Z6763 u74 74),Z2995,Z2995⟩⟩,⟨⟨Z647,Z4025,(R (R (R Z7726 u25 25) u89 89) u118 118),Z647⟩,⟨(R u32 Z1520 32),Z5255,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,(R (R Z6058 u25 25) u89 89),Z2314,Z2314⟩,⟨(R Z3152 u117 117),(R Z6966 u118 118),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z139,Z3394,(R Z7221 u74 74),Z139⟩,⟨Z926,Z4581,Z926,Z926⟩,⟨Z1798,Z5508,Z1798,Z1798⟩,⟨(R u49 Z2501 49),Z6296,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z299,Z3632,(R Z7415 u101 101),Z299⟩,⟨(R Z1119 u21 21),Z4903,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1990,Z5704,Z1990,Z1990⟩,⟨(R u119 Z2822 119),(R Z6572 u101 101),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3848,(R (R Z7586 u25 25) u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1381 u25 25),Z5132,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2189,Z5862,Z2189,Z2189⟩,⟨Z3035,Z6811,Z3035,Z3035⟩⟩,⟨⟨Z678,Z4096,Z7795,Z678⟩,⟨(R u96 Z1558 96),Z5281,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6112,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,(R (R Z7057 u25 25) u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z179,Z3443,(R (R Z7269 u74 74) u101 101),Z179⟩,⟨Z969,Z4660,Z969,Z969⟩,⟨(R u34 Z1834 34),Z5586,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2605 113),Z6350,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z336,Z3665,(R Z7462 u101 101),Z336⟩,⟨(R u85 Z1185 85),Z4992,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2044 48),Z5743,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u55 55),(R Z6626 u101 101),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z562,Z3869,Z7615,Z562⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨Z2231,Z5950,Z2231,Z2231⟩,⟨Z3077,(R Z6861 u101 101),Z3077,Z3077⟩⟩,⟨⟨Z724,Z4212,Z724,Z724⟩,⟨(R u96 Z1600 96),Z5336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6160,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3248 119),Z7100,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3491,(R Z7312 u101 101),(R u1 Z199 1)⟩,⟨Z1008,Z4746,Z1008,Z1008⟩,⟨Z1874,Z5652,Z1874,Z1874⟩,⟨Z2664,(R (R Z6408 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z375,Z3758,Z7500,Z375⟩,⟨(R u32 Z1218 32),Z5059,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z5779,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6684 u118 118),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z617 u74 74),Z3886,(R (R (R Z7706 u25 25) u89 89) u101 101),(R Z617 u74 74)⟩,⟨(R u96 Z1457 96),Z5198,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),Z6004,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3109,Z6932,Z3109,Z3109⟩⟩,⟨⟨Z762,Z4353,Z762,Z762⟩,⟨(R u32 Z1642 32),Z5380,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),(R Z6208 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3368,(R Z7201 u74 74),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4481,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5451,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2475 112),(R Z6264 u101 101),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z287,Z3566,Z7381,Z287⟩,⟨Z1041,Z4861,Z1041,Z1041⟩,⟨(R u34 Z1936 34),Z5691,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2743,(R (R (R Z6504 u25 25) u89 89) u101 101),Z2743,Z2743⟩⟩,⟨⟨Z478,Z3814,Z7549,Z478⟩,⟨(R (R Z1354 u74 74) u89 89),Z5103,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u34 Z2153 34),Z5836,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2999,Z6780,Z2999,Z2999⟩⟩,⟨⟨Z654,Z4037,(R Z7770 u101 101),Z654⟩,⟨(R u32 Z1530 32),Z5260,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,Z6074,Z2331,Z2331⟩,⟨(R Z3156 u117 117),(R (R Z6985 u25 25) u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z160,Z3412,(R Z7226 u74 74),Z160⟩,⟨(R Z931 u81 81),Z4601,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1813,Z5537,Z1813,Z1813⟩,⟨(R u113 Z2509 113),(R (R Z6306 u25 25) u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3639,Z7422,Z309⟩,⟨(R u85 Z1126 85),Z4912,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2002 u55 55),Z5712,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2832 119),(R Z6582 u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z544,Z3855,Z7599,Z544⟩,⟨Z1395,Z5140,Z1395,Z1395⟩,⟨Z2205,Z5866,Z2205,Z2205⟩,⟨Z3045,(R (R (R Z6831 u25 25) u89 89) u101 101),Z3045,Z3045⟩⟩,⟨⟨Z689,Z4113,(R Z7802 u101 101),Z689⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨(R u48 Z2359 48),Z6120,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3206 u118 118),Z7073,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨Z183,Z3451,(R (R Z7273 u74 74) u118 118),Z183⟩,⟨(R Z984 u81 81),Z4677,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1852,Z5596,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z6374,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z347 u69 69),Z3680,Z7471,(R Z347 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5002,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u48 Z2050 48),Z5748,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2892 u118 118),(R Z6636 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z567,Z3874,Z7621,Z567⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨Z3087,(R Z6876 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z738,Z4228,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5353,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2399,Z6168,Z2399,Z2399⟩,⟨Z3260,(R (R Z7121 u25 25) u89 89),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3498,(R Z7324 u101 101),(R u1 Z212 1)⟩,⟨Z1017,Z4763,Z1017,Z1017⟩,⟨Z1881,Z5662,Z1881,Z1881⟩,⟨Z2671,Z6424,Z2671,Z2671⟩⟩,⟨⟨Z380,Z3762,(R (R Z7516 u25 25) u89 89),Z380⟩,⟨(R u96 Z1232 96),Z5064,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5788,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z6712,Z2978,Z2978⟩⟩,⟨⟨Z622,Z3977,(R (R (R Z7711 u25 25) u89 89) u101 101),Z622⟩,⟨Z1476,Z5217,Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z6020,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3119,(R Z6938 u101 101),Z3119,Z3119⟩⟩,⟨⟨Z768,Z4385,Z768,Z768⟩,⟨(R u96 Z1646 96),Z5389,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),(R (R Z6216 u74 74) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3323,(R Z7175 u74 74),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3376,(R (R Z7207 u74 74) u101 101),(R u65 Z117 65)⟩,⟨(R (R Z906 u2 2) u50 50),Z4501,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z6272,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z291,Z3613,(R (R Z7400 u25 25) u89 89),Z291⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4866,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),Z5695,(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨Z2750,(R (R Z6512 u25 25) u89 89),Z2750,Z2750⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3827,(R Z7559 u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5116,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2159,Z5852,Z2159,Z2159⟩,⟨Z3018,Z6787,Z3018,Z3018⟩⟩,⟨⟨(R Z665 u69 69),Z4053,Z7779,(R Z665 u69 69)⟩,⟨(R u32 Z1534 32),Z5264,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2340,Z6092,Z2340,Z2340⟩,⟨Z3164,(R (R Z6990 u25 25) u89 89),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3424,(R (R (R Z7242 u25 25) u74 74) u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z936,Z4617,Z936,Z936⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),(R Z6318 u101 101),(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z316,Z3645,(R (R Z7438 u25 25) u89 89),Z316⟩,⟨Z1148,Z4927,Z1148,Z1148⟩,⟨(R u119 Z2022 119),Z5724,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6598,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z550,Z3860,Z7604,Z550⟩,⟨Z1405,Z5144,Z1405,Z1405⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨Z3049,(R (R Z6836 u25 25) u89 89),Z3049,Z3049⟩⟩,⟨⟨Z697,Z4156,(R Z7815 u101 101),Z697⟩,⟨(R u32 Z1576 32),Z5304,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),(R Z6138 u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R Z7077 u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z187,Z3456,(R Z7282 u74 74),Z187⟩,⟨Z989,Z4712,Z989,Z989⟩,⟨Z1864,Z5623,Z1864,Z1864⟩,⟨Z2645,(R Z6384 u118 118),Z2645,Z2645⟩⟩,⟨⟨(R Z352 u69 69),Z3703,(R Z7481 u118 118),(R Z352 u69 69)⟩,⟨(R u119 Z1193 119),Z5015,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),Z5752,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R Z6656 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z591,Z3878,(R (R (R Z7697 u25 25) u89 89) u101 101),Z591⟩,⟨(R u96 Z1440 96),Z5185,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2241,Z5966,Z2241,Z2241⟩,⟨Z3099,(R (R Z6890 u25 25) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z742,Z4241,Z742,Z742⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),(R Z6178 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7126 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z251,Z3506,(R (R Z7344 u25 25) u89 89),Z251⟩,⟨Z1023,Z4775,Z1023,Z1023⟩,⟨(R Z1892 u33 33),Z5669,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2675,(R Z6432 u118 118),Z2675,Z2675⟩⟩,⟨⟨Z398,Z3767,(R (R Z7521 u25 25) u89 89),Z398⟩,⟨(R u96 Z1241 96),Z5068,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2115,Z5805,Z2115,Z2115⟩,⟨Z2986,Z6733,Z2986,Z2986⟩⟩,⟨⟨Z633,Z3993,(R (R Z7716 u25 25) u89 89),Z633⟩,⟨(R u85 Z1501 85),Z5236,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z6032,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3126 u57 57),Z6943,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z774,Z4409,Z774,Z774⟩,⟨(R u96 Z1650 96),Z5405,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6234,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3327,(R Z7185 u74 74),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R Z7193 u74 74),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4444,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2462 48),Z6244,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z263,Z3527,(R (R Z7350 u25 25) u89 89),Z263⟩,⟨Z1030,Z4828,Z1030,Z1030⟩,⟨Z1924,Z5678,Z1924,Z1924⟩,⟨Z2680,(R (R Z6497 u25 25) u89 89),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z443 65),Z3793,(R Z7539 u101 101),(R u65 Z443 65)⟩,⟨Z1250,Z5077,Z1250,Z1250⟩,⟨Z2134,Z5812,Z2134,Z2134⟩,⟨Z2992,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2992,Z2992⟩⟩,⟨⟨(R Z643 u9 9),Z4013,(R (R Z7722 u25 25) u89 89),(R Z643 u9 9)⟩,⟨(R u85 Z1512 85),Z5250,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2311,Z6042,Z2311,Z2311⟩,⟨Z3144,(R (R Z6960 u25 25) u89 89),Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3385,(R Z7218 u74 74),(R u65 Z128 65)⟩,⟨Z922,Z4553,Z922,Z922⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5499,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6288,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3618,Z7408,(R Z296 u69 69)⟩,⟨Z1113,Z4878,Z1113,Z1113⟩,⟨(R (R Z1976 u98 98) u118 118),Z5701,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R Z2759 u50 50),(R (R Z6528 u25 25) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z531,Z3832,(R (R Z7582 u25 25) u89 89),Z531⟩,⟨Z1377,Z5128,Z1377,Z1377⟩,⟨(R (R Z2186 u74 74) u98 98),Z5858,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3026,Z6800,Z3026,Z3026⟩⟩,⟨⟨Z671,Z4085,Z7786,Z671⟩,⟨(R u96 Z1549 96),Z5272,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u101 101),Z6106,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3176,(R (R (R Z7042 u25 25) u74 74) u89 89),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z176,Z3436,(R Z7262 u74 74),Z176⟩,⟨(R (R Z962 u3 3) u51 51),Z4652,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1824,Z5581,Z1824,Z1824⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6332 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z332,Z3660,Z7454,Z332⟩,⟨(R u85 Z1177 85),Z4969,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2038 48),Z5739,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2853,(R Z6608 u101 101),Z2853,Z2853⟩⟩,⟨⟨Z559,Z3865,(R Z7611 u101 101),Z559⟩,⟨(R Z1410 u89 89),Z5156,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2226,(R Z5922 u101 101),Z2226,Z2226⟩,⟨Z3055,(R Z6857 u101 101),Z3055,Z3055⟩⟩,⟨⟨(R Z720 u74 74),Z4197,Z7831,(R Z720 u74 74)⟩,⟨(R u32 Z1581 32),Z5312,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),(R Z6150 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,(R Z7090 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z192,Z3467,(R (R Z7296 u25 25) u89 89),Z192⟩,⟨Z999,Z4734,Z999,Z999⟩,⟨Z1869,Z5636,Z1869,Z1869⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6405 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z359,Z3719,(R Z7493 u101 101),Z359⟩,⟨(R u32 Z1210 32),Z5056,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),Z5765,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R Z6678 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z613 u74 74),Z3883,(R (R Z7703 u25 25) u89 89),(R Z613 u74 74)⟩,⟨(R u96 Z1451 96),Z5192,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z5998 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R (R Z6912 u74 74) u118 118),Z3105,Z3105⟩⟩,⟨⟨Z748,Z4337,Z748,Z748⟩,⟨(R u32 Z1631 32),Z5374,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),(R (R (R Z6192 u25 25) u74 74) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7151 u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R (R Z7197 u74 74) u118 118),(R u65 Z32 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4464,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2472 112),(R (R Z6252 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3539,(R Z7374 u101 101),(R Z272 u2 2)⟩,⟨Z1036,Z4846,Z1036,Z1036⟩,⟨(R u34 Z1931 34),Z5684,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2736,(R (R (R Z6501 u25 25) u89 89) u101 101),Z2736,Z2736⟩⟩,⟨⟨Z471,Z3810,(R Z7545 u101 101),Z471⟩,⟨(R Z1330 u25 25),Z5093,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u34 Z2145 34),Z5816,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2996,(R (R Z6768 u25 25) u89 89),Z2996,Z2996⟩⟩,⟨⟨Z648,Z4029,(R (R Z7730 u25 25) u89 89),Z648⟩,⟨(R u32 Z1521 32),Z5257,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,(R (R Z6060 u25 25) u89 89),Z2315,Z2315⟩,⟨(R Z3153 u117 117),Z6969,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z141,Z3395,(R (R Z7222 u74 74) u118 118),Z141⟩,⟨Z927,Z4589,Z927,Z927⟩,⟨Z1800,Z5511,Z1800,Z1800⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6298,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z300,Z3633,Z7416,Z300⟩,⟨Z1121,Z4904,Z1121,Z1121⟩,⟨Z1992,Z5705,Z1992,Z1992⟩,⟨(R u119 Z2823 119),Z6574,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z539,Z3849,(R (R Z7587 u25 25) u89 89),Z539⟩,⟨(R Z1383 u25 25),Z5133,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2193,Z5863,Z2193,Z2193⟩,⟨Z3038,Z6812,Z3038,Z3038⟩⟩,⟨⟨Z679,Z4100,Z7796,Z679⟩,⟨(R u96 Z1559 96),Z5283,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6114,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3182,(R Z7060 u101 101),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z180,Z3445,(R (R Z7270 u74 74) u101 101),Z180⟩,⟨Z971,Z4664,Z971,Z971⟩,⟨Z1843,Z5591,Z1843,Z1843⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6358 u25 25) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z343,Z3666,(R Z7465 u101 101),Z343⟩,⟨(R u85 Z1186 85),Z4994,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2045 48),Z5744,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R Z6628 u101 101),Z2866,Z2866⟩⟩,⟨⟨Z563,Z3870,Z7616,Z563⟩,⟨(R u32 Z1419 32),Z5161,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2234,Z5951,Z2234,Z2234⟩,⟨Z3078,Z6863,Z3078,Z3078⟩⟩,⟨⟨Z735,Z4213,Z735,Z735⟩,⟨(R u96 Z1601 96),Z5338,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6162,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3251 119),Z7101,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3493,Z7318,(R u1 Z201 1)⟩,⟨Z1014,Z4751,Z1014,Z1014⟩,⟨Z1875,Z5657,Z1875,Z1875⟩,⟨Z2665,Z6416,Z2665,Z2665⟩⟩,⟨⟨Z377,Z3759,(R (R Z7513 u25 25) u89 89),Z377⟩,⟨(R u32 Z1219 32),Z5060,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5785,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6686 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z3938,(R (R (R (R Z7707 u25 25) u89 89) u101 101) u118 118),Z618⟩,⟨(R u96 Z1458 96),Z5203,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6008,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3113,Z6933,Z3113,Z3113⟩⟩,⟨⟨Z764,Z4361,Z764,Z764⟩,⟨(R u96 Z1643 96),Z5381,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),(R Z6210 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3320,(R Z7164 u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3372,(R Z7202 u74 74),(R u65 Z67 65)⟩,⟨Z883,Z4488,Z883,Z883⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5453,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),Z6267,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z288,Z3572,(R Z7391 u118 118),Z288⟩,⟨(R u85 Z1070 85),Z4862,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1940,Z5692,Z1940,Z1940⟩,⟨Z2744,(R (R Z6506 u25 25) u89 89),Z2744,Z2744⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3816,Z7550,(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1355 u89 89),Z5104,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u34 Z2154 34),Z5837,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3005,(R (R Z6782 u25 25) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z656,Z4041,(R Z7773 u101 101),Z656⟩,⟨(R u32 Z1531 32),Z5261,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6076,Z2333,Z2333⟩,⟨(R Z3157 u117 117),(R (R Z6986 u25 25) u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z161,Z3417,(R (R (R Z7239 u25 25) u74 74) u89 89),Z161⟩,⟨(R Z932 u81 81),Z4605,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨(R u113 Z2512 113),(R (R Z6307 u25 25) u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z310,Z3641,(R (R Z7435 u25 25) u89 89),Z310⟩,⟨(R u85 Z1127 85),Z4916,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u119 Z2009 119),Z5720,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2833 119),(R Z6584 u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z545,Z3856,(R Z7600 u118 118),Z545⟩,⟨Z1396,Z5141,Z1396,Z1396⟩,⟨Z2206,Z5867,Z2206,Z2206⟩,⟨Z3046,(R (R Z6832 u25 25) u89 89),Z3046,Z3046⟩⟩,⟨⟨Z693,Z4121,(R Z7805 u101 101),Z693⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),(R (R Z6126 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,(R Z7074 u101 101),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z184,Z3452,(R Z7275 u74 74),Z184⟩,⟨(R Z985 u81 81),Z4689,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1853,Z5597,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z6378,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u69 69),Z3697,(R Z7474 u118 118),(R Z348 u69 69)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5007,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u112 Z2058 112),Z5749,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2921 113),Z6644,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,Z3875,(R Z7626 u118 118),Z573⟩,⟨(R u32 Z1430 32),Z5178,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z5960,Z2238,Z2238⟩,⟨Z3088,Z6881,Z3088,Z3088⟩⟩,⟨⟨Z739,Z4229,Z739,Z739⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z6170 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R (R Z7122 u25 25) u89 89),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3500,Z7325,(R Z218 u21 21)⟩,⟨Z1018,Z4767,Z1018,Z1018⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨Z2672,Z6426,Z2672,Z2672⟩⟩,⟨⟨Z385,Z3763,(R (R (R Z7517 u25 25) u89 89) u118 118),Z385⟩,⟨(R u96 Z1235 96),Z5065,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z5799,Z2110,Z2110⟩,⟨Z2979,Z6717,Z2979,Z2979⟩⟩,⟨⟨Z626,Z3981,(R (R Z7712 u25 25) u89 89),Z626⟩,⟨Z1482,Z5224,Z1482,Z1482⟩,⟨(R u112 Z2279 112),Z6024,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3120,Z6939,Z3120,Z3120⟩⟩,⟨⟨Z771,Z4389,Z771,Z771⟩,⟨(R u96 Z1647 96),Z5393,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),(R Z6224 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3324,(R (R (R Z7177 u25 25) u74 74) u89 89),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3378,(R Z7209 u74 74),(R u65 Z118 65)⟩,⟨(R (R Z907 u2 2) u50 50),Z4505,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R Z6274 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z292,Z3614,Z7402,Z292⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4867,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1972 u98 98) u101 101),Z5696,(R (R Z1972 u98 98) u101 101),(R (R Z1972 u98 98) u101 101)⟩,⟨Z2754,(R (R (R Z6514 u25 25) u89 89) u118 118),Z2754,Z2754⟩⟩,⟨⟨Z512,Z3828,(R Z7560 u118 118),Z512⟩,⟨(R Z1359 u74 74),Z5122,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2168,Z5853,Z2168,Z2168⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6788 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4065,Z7780,(R Z666 u69 69)⟩,⟨(R u32 Z1535 32),Z5265,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u101 101),Z6094,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3165,(R (R Z6991 u25 25) u89 89),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z172,Z3427,(R (R (R (R Z7243 u25 25) u74 74) u89 89) u118 118),Z172⟩,⟨Z941,Z4620,Z941,Z941⟩,⟨(R u34 Z1819 34),Z5561,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2550 113),(R Z6320 u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3647,(R (R (R Z7439 u25 25) u89 89) u118 118),Z320⟩,⟨(R (R Z1170 u21 21) u55 55),Z4928,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u119 Z2023 119),Z5727,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6600,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z551,Z3861,(R Z7605 u101 101),Z551⟩,⟨Z1406,Z5145,Z1406,Z1406⟩,⟨Z2217,Z5871,Z2217,Z2217⟩,⟨Z3050,(R (R Z6837 u25 25) u89 89),Z3050,Z3050⟩⟩,⟨⟨Z705,Z4157,(R Z7818 u118 118),Z705⟩,⟨(R u32 Z1577 32),Z5305,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6142,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,Z7079,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z188,Z3460,(R (R Z7284 u74 74) u118 118),Z188⟩,⟨Z990,Z4713,Z990,Z990⟩,⟨(R Z1865 u98 98),Z5624,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2646,Z6392,Z2646,Z2646⟩⟩,⟨⟨Z353,Z3704,(R Z7482 u118 118),Z353⟩,⟨(R u119 Z1194 119),Z5019,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2067 112),Z5753,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,Z3879,(R (R Z7698 u25 25) u89 89),Z599⟩,⟨(R u96 Z1444 96),Z5186,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z5970,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R Z6893 u101 101),Z3100,Z3100⟩⟩,⟨⟨Z743,Z4245,Z743,Z743⟩,⟨Z1624,Z5368,Z1624,Z1624⟩,⟨(R u48 Z2406 48),(R Z6180 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7127 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z255,Z3510,(R (R (R Z7345 u25 25) u89 89) u101 101),Z255⟩,⟨Z1024,Z4779,Z1024,Z1024⟩,⟨(R Z1893 u33 33),Z5671,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2676,Z6440,Z2676,Z2676⟩⟩,⟨⟨Z400,Z3769,(R Z7531 u101 101),Z400⟩,⟨(R u96 Z1242 96),Z5069,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2116,Z5807,Z2116,Z2116⟩,⟨Z2988,(R (R Z6737 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z634,Z3997,(R (R Z7717 u25 25) u89 89),Z634⟩,⟨Z1502,Z5237,Z1502,Z1502⟩,⟨(R u112 Z2287 112),(R Z6034 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3127 u57 57),(R (R Z6948 u25 25) u89 89),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z775,Z4413,Z775,Z775⟩,⟨(R u96 Z1651 96),Z5408,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6236,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3328,(R Z7186 u74 74),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36498 ok36498)
