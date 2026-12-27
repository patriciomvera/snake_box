import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s18047 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 1098966830100152346) (lf 2113546) (lf 2113546)) (lf 9076653869361651925158) (lf 1827037) (lf 3187075)) (node (node (lf 1187857) (lf 8559982881516640485388) (lf 1187857) (lf 1187857)) (lf 1564857) (lf 16846348531) (lf 7379400274593406222360)) (node (node (lf 10551960982613844549646) (lf 9076897040647423164430) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 122609439695047) (lf 1144052860663513274) (lf 7896044219945569435678)) (node (node (lf 1425580) (lf 13557448754) (lf 1425580) (lf 1425580)) (lf 16711884953) (lf 3309861) (lf 9372080996614564446262))) (node (node (node (lf 4899282961) (lf 1157552658723962918) (lf 4899282961) (lf 4899282961)) (lf 16711622825) (lf 1990885) (lf 878304192522305566)) (node (node (lf 14295474309) (lf 8560181039900245147660) (lf 14295474309) (lf 14295474309)) (lf 1663171) (lf 139104933028053) (lf 7379409283991684235292)) (node (node (lf 1319057) (lf 8560235090792355086362) (lf 1319057) (lf 1319057)) (lf 14027399313) (lf 9445881521099733975230) (lf 9372026940224896368670)) (node (node (lf 11745419407) (lf 13557612614) (lf 11745419407) (lf 11745419407)) (lf 9224371956933029675210) (lf 3408193) (lf 9372026965513663807564))) (node (node (node (lf 9887797121270329483274) (lf 1157552660871446598) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 4094074909) (lf 66528037642313) (lf 6198808649475800924176)) (node (node (lf 100066162573446) (lf 9076897039547911536652) (lf 100066162573446) (lf 100066162573446)) (lf 8486466154191170060422) (lf 69826975031351) (lf 6863008536317934354460)) (node (node (lf 1368103) (lf 108862657576996) (lf 1368103) (lf 1368103)) (lf 14564368595) (lf 3227907) (lf 8855401018067335692328)) (node (node (lf 32439284441139) (lf 1108013065238921320) (lf 32439284441139) (lf 32439284441139)) (lf 14832853197) (lf 3195219) (lf 801729253753634828))) (node (node (node (lf 43431850270731) (lf 17248993398) (lf 43431850270731) (lf 43431850270731)) (lf 8523341879) (lf 9150666052578913616040) (lf 7895990169053459496976)) (node (node (lf 50031738740763) (lf 8560181040999756775438) (lf 50031738740763) (lf 50031738740763)) (lf 119860459299010) (lf 9372063017957162926262) (lf 9372026939125384740892)) (node (node (lf 2751782949) (lf 1098989370893828134) (lf 2751782949) (lf 2751782949)) (lf 9076798002144061571270) (lf 3178765) (lf 9371765743541136310324)) (node (lf 12416622757) (lf 8523603999) (lf 3342697) (lf 945844441963970574)))) (node (node (node (node (lf 13020217476) (lf 801730904430362660) (lf 13020217476) (lf 13020217476)) (lf 8120639541) (lf 1826977) (lf 3473789)) (node (node (lf 5436219409) (lf 7748371178268217606156) (lf 5436219409) (lf 5436219409)) (lf 1548473) (lf 16846315699) (lf 7379409281792660979736)) (node (node (lf 122608365592731) (lf 7748380193164053757978) (lf 122608365592731) (lf 122608365592731)) (lf 999913480378728646) (lf 2072701) (lf 9297996769550045495326)) (node (node (lf 3020201997) (lf 8560235103986494619698) (lf 3020201997) (lf 3020201997)) (lf 138003542139091) (lf 3260711) (lf 9150566947541339553850))) (node (node (node (lf 1006739467) (lf 1107976778603741222) (lf 1006739467) (lf 1006739467)) (lf 16845873339) (lf 133056343867586) (lf 918841538581725238)) (node (node (lf 116558702772356) (lf 1044946173620453388) (lf 116558702772356) (lf 116558702772356)) (lf 21743960140) (lf 139104664461493) (lf 8855148809891132719132)) (node (node (lf 160531650773029) (lf 127553684439066) (lf 160531650773029) (lf 160531650773029)) (lf 185823505580115) (lf 1056895) (lf 7379517376979811090472)) (node (node (lf 3288702993) (lf 115462009143366) (lf 3288702993) (lf 3288702993)) (lf 9224362949183415074970) (lf 3547567) (lf 9372026969911710318676))) (node (node (node (lf 112710479126669) (lf 115462277578785) (lf 112710479126669) (lf 112710479126669)) (lf 12685107381) (lf 1621361844068098088) (lf 6198817656675055681552)) (node (node (lf 117659959279750) (lf 84671925010446) (lf 117659959279750) (lf 117659959279750)) (lf 598087) (lf 140204444672215) (lf 8043618171436002656284)) (node (node (lf 161631833538599) (lf 13557334052) (lf 161631833538599) (lf 161631833538599)) (lf 1761367) (lf 3318163) (lf 9372080988917983051816)) (node (node (lf 168229171806259) (lf 2048202) (lf 168229171806259) (lf 168229171806259)) (lf 16980353237) (lf 3391829) (lf 1157540562351046668))) (node (node (node (lf 25840603750411) (lf 141304023400566) (lf 25840603750411) (lf 25840603750411)) (lf 12819325103) (lf 1024045) (lf 7379535378184181071888)) (node (node (lf 981886983952629915) (lf 945866981952339982) (lf 981886983952629915) (lf 981886983952629915)) (lf 114912724082829) (lf 113643749955258445950812216) (lf 7379481342685233922078)) (node (node (lf 101716168335525) (lf 9002956955159259398182) (lf 101716168335525) (lf 101716168335525)) (lf 5973385241) (lf 3457297) (lf 8855337975369133785142)) (node (lf 9002857885867424759972) (lf 14967070879) (lf 3277173) (lf 1098966829294845966)))) (node (node (node (node (lf 1171591) (lf 17248321572) (lf 1171591) (lf 1171591)) (lf 12416639157) (lf 1810593) (lf 3383707)) (node (node (lf 936845490254913678) (lf 9076536751577721241612) (lf 936845490254913678) (lf 936845490254913678)) (lf 1515697) (lf 68727597867093) (lf 8043618169236979400728)) (node (node (lf 1318945) (lf 97866870046746) (lf 1318945) (lf 1318945)) (lf 5436416017) (lf 1153060609606779068) (lf 9150485867354883948574)) (node (node (lf 11611185293) (lf 1126027462137675826) (lf 11611185293) (lf 11611185293)) (lf 122610245066955) (lf 3195187) (lf 9150503904843137646664))) (node (node (node (lf 15944059559947) (lf 891810593559330866) (lf 15944059559947) (lf 15944059559947)) (lf 12550824091) (lf 16577798375) (lf 918844288233209928)) (node (node (lf 10671562887) (lf 137452510609420) (lf 10671562887) (lf 10671562887)) (lf 179226167328839) (lf 9298276040563618382004) (lf 6862945485923151052828)) (node (node (lf 95119098552453) (lf 909818395200110628) (lf 95119098552453) (lf 95119098552453)) (lf 1089988771796639938) (lf 2105599) (lf 9371765736944066543656)) (node (node (lf 11879702697) (lf 135253218738246) (lf 11879702697) (lf 11879702697)) (lf 6241869853) (lf 3293509) (lf 9372063014101892137072))) (node (node (node (lf 774704907479523460) (lf 17249026250) (lf 774704907479523460) (lf 774704907479523460)) (lf 16980091061) (lf 136905372803273) (lf 7895918111459421437968)) (node (node (lf 1777817) (lf 7748380186566983991310) (lf 1777817) (lf 1777817)) (lf 1044953874766045382) (lf 140204310323415) (lf 9371783744745506291740)) (node (node (lf 127004935774343) (lf 115459727441956) (lf 127004935774343) (lf 127004935774343)) (lf 14564384967) (lf 3449251) (lf 9372026947921477763116)) (node (node (lf 133053122248883) (lf 135254024044626) (lf 133053122248883) (lf 133053122248883)) (lf 16980353181) (lf 3440993) (lf 1157559254048997388))) (node (node (node (lf 96216999387271) (lf 909805199449767948) (lf 96216999387271) (lf 96216999387271)) (lf 12819292319) (lf 7583932461) (lf 7822320286348798918672)) (node (node (lf 85837127663781805736280076) (lf 1107996568537972750) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 114362968260748) (lf 136905641107641) (lf 8043591150937750011934)) (node (node (lf 128105521160357) (lf 16778575910) (lf 128105521160357) (lf 128105521160357)) (lf 14564384981) (lf 3391773) (lf 9150539923744552026166)) (node (lf 12416639143) (lf 17114587343) (lf 3277175) (lf 738678859909857306)))) (node (node (node (node (lf 1630343) (lf 891803996489564198) (lf 1630343) (lf 1630343)) (lf 12416622761) (lf 2105553) (lf 878288799225069596)) (node (node (lf 14295474329) (lf 909824990659362828) (lf 14295474329) (lf 14295474329)) (lf 2105521) (lf 1675407239156768852) (lf 9372080980121890029592)) (node (node (lf 270353) (lf 9002902905366661087258) (lf 270353) (lf 270353)) (lf 14027448465) (lf 14093889002893308837950) (lf 8855419026968287068190)) (node (node (lf 1433647) (lf 1126034059207540786) (lf 1433647) (lf 1433647)) (lf 138003407855819) (lf 3391797) (lf 9150548940839411433544))) (node (node (node (lf 24740957921293) (lf 137450900168754) (lf 24740957921293) (lf 24740957921293)) (lf 4094124085) (lf 16577781927) (lf 5829855753602429288464)) (node (node (lf 14429659271) (lf 9076842996352382992396) (lf 14429659271) (lf 14429659271)) (lf 127007083520135) (lf 2023543) (lf 8043555121041219354652)) (node (node (lf 810742502202318980) (lf 97867541135396) (lf 810742502202318980) (lf 810742502202318980)) (lf 5973385299) (lf 3162371) (lf 7896107275837910876200)) (node (node (lf 16174686381) (lf 1126035160061362246) (lf 16174686381) (lf 16174686381)) (lf 8389369933) (lf 3260743) (lf 725164211797442572))) (node (node (node (lf 918828892453707908) (lf 17248878696) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228341807) (lf 9150666052579048063176) (lf 8043537100045640073232)) (node (node (lf 50029859676187) (lf 909824990793580558) (lf 50029859676187) (lf 50029859676187)) (lf 1044953874766045382) (lf 9372063017957968363734) (lf 8855419025868775440412)) (node (node (lf 1035923583082487942) (lf 97867675353126) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 135804116164807) (lf 3178761) (lf 8855337970971087274030)) (node (lf 64324987412517) (lf 6376054863) (lf 3539297) (lf 747686058359308302))) (node (node (node (lf 783713206245908614) (lf 6051225687487578062860) (lf 783713206245908614) (lf 783713206245908614)) (lf 17114325151) (lf 1153054011328954544) (lf 9372062961325334003728)) (node (node (lf 14832345243) (lf 9076842997451894620174) (lf 14832345243) (lf 14832345243)) (lf 1695823) (lf 139105067032763) (lf 9371765731446508404766)) (node (node (lf 1044936280432255142) (lf 108863597101106) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 14564368585) (lf 3408159) (lf 9150666024534118629430)) (node (lf 16577388723) (lf 761945) (lf 3424633) (lf 111061480194074))))) (node (node (node (node (node (lf 1106053) (lf 1107974029354909722) (lf 1106053) (lf 1106053)) (lf 3825655833) (lf 1827033) (lf 3219847)) (node (node (lf 1140973581) (lf 84671790792716) (lf 1140973581) (lf 1140973581)) (lf 1564849) (lf 16577880275) (lf 8043483061248158040088)) (node (node (lf 10671579279) (lf 7305649328194964455450) (lf 10671579279) (lf 10671579279)) (lf 113813078204559) (lf 1144052860663316666) (lf 8043618172535514284062)) (node (node (lf 1523884) (lf 1098989371699134514) (lf 1523884) (lf 1523884)) (lf 1794139) (lf 3326245) (lf 8043681238323460374586))) (node (node (node (lf 4899282969) (lf 11141390374) (lf 4899282969) (lf 4899282969)) (lf 1531963) (lf 1876163) (lf 900827138461597726)) (node (node (lf 14295670941) (lf 108861046964236) (lf 14295670941) (lf 14295670941)) (lf 1728707) (lf 139104933028021) (lf 7822131141761518780444)) (node (node (lf 1351717) (lf 115459056353306) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 1153061709118423230) (lf 7379481348182792060968)) (node (node (lf 12819226767) (lf 1098989373041311814) (lf 12819226767) (lf 12819226767)) (lf 8191345281055680184474) (lf 3440961) (lf 9372081008709192351820))) (node (node (node (lf 9887797121271134789642) (lf 13288874054) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8389107765) (lf 66528037642281) (lf 6862891436130552741904)) (node (node (lf 117658348617862) (lf 6051225688587089690638) (lf 117658348617862) (lf 117658348617862)) (lf 8486466157489704943750) (lf 1684412239320891446) (lf 7896026204447548293148)) (node (node (lf 1324087980348211239) (lf 9002902910864219226148) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 16443416787) (lf 3260675) (lf 9150548923247225389096)) (node (node (lf 1378133375436881971) (lf 137454524383336) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 16980353243) (lf 3277139) (lf 891801246301208588))) (node (node (node (lf 25840603766799) (lf 2048161) (lf 25840603766799) (lf 25840603766799)) (lf 4228243487) (lf 1024113) (lf 7379508356586416799760)) (node (node (lf 120409073885339) (lf 108861181181966) (lf 120409073885339) (lf 120409073885339)) (lf 119860593516738) (lf 9372058511608756486326) (lf 6862945487022662680606)) (node (node (lf 57727112241189) (lf 1107996570148585510) (lf 57727112241189) (lf 57727112241189)) (lf 8120901719) (lf 3244301) (lf 8043618184630142189620)) (node (lf 16443187381) (lf 14967070935) (lf 3285391) (lf 1044923633766301710)))) (node (node (node (node (lf 1155205) (lf 891802896977936420) (lf 1155205) (lf 1155205)) (lf 3825541145) (lf 1810649) (lf 3506557)) (node (node (lf 82209907429036952849072140) (lf 8560027917512914272268) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548465) (lf 16309182643) (lf 8043492068447412797464)) (node (node (lf 12819095695) (lf 91269800181786) (lf 12819095695) (lf 12819095695)) (lf 999913480378728590) (lf 8389566557) (lf 9371783745845017919518)) (node (node (lf 11879686309) (lf 115460666966066) (lf 11879686309) (lf 11879686309)) (lf 121510733439131) (lf 3309863) (lf 9298140900131284402234))) (node (node (node (lf 1812045835) (lf 1157560355305472038) (lf 1812045835) (lf 1812045835)) (lf 12819325107) (lf 16443580645) (lf 1144021519950659638)) (node (node (lf 116560313417880) (lf 13557137420) (lf 116560313417880) (lf 116560313417880)) (lf 1630279) (lf 134705544077493) (lf 9150296715071022415900)) (node (node (lf 160532187643941) (lf 9076843004048964386842) (lf 160532187643941) (lf 160532187643941)) (lf 185823505596499) (lf 1056893) (lf 7896026211044618059816)) (node (node (lf 3288670225) (lf 127556637229126) (lf 3288670225) (lf 3288670225)) (lf 9224371956382669815962) (lf 3178821) (lf 9150666042126304673878))) (node (node (node (lf 112711552868493) (lf 115462278226002) (lf 112711552868493) (lf 112711552868493)) (lf 12685107373) (lf 1621357445551554600) (lf 6862900443329807499280)) (node (node (lf 1253401) (lf 9002704740385986658318) (lf 1253401) (lf 1253401)) (lf 7047028807) (lf 140204444672183) (lf 8855274910680699322396)) (node (node (lf 100617059377319) (lf 1098989370759610404) (lf 100617059377319) (lf 100617059377319)) (lf 48934106587207) (lf 3326211) (lf 9371765739143089799212)) (node (node (lf 102816619602099) (lf 137455329689716) (lf 102816619602099) (lf 102816619602099)) (lf 14832803997) (lf 3318163) (lf 1044923633632083980))) (node (node (node (lf 43433863536651) (lf 6051171644292049518604) (lf 43433863536651) (lf 43433863536651)) (lf 12819325087) (lf 630829) (lf 8043618164838932889616)) (node (node (lf 119859250954395) (lf 1044946173754671118) (lf 119859250954395) (lf 119859250954395)) (lf 121509793849485) (lf 113643749955258445145505848) (lf 7895990176750040891422)) (node (node (lf 128104447402149) (lf 127554489745446) (lf 128104447402149) (lf 128104447402149)) (lf 8120901705) (lf 3408153) (lf 9150485880549023481910)) (node (lf 1499191) (lf 14967038159) (lf 3309941) (lf 1157559254183215118)))) (node (node (node (node (lf 11208351879) (lf 137449960644644) (lf 11208351879) (lf 11208351879)) (lf 12416639145) (lf 1777873) (lf 3408255)) (node (node (lf 936845490254913676) (lf 91268860657676) (lf 936845490254913676) (lf 936845490254913676)) (lf 1515681) (lf 68727597867061) (lf 7527172385566955733016)) (node (node (lf 270367) (lf 7748524308352129875994) (lf 270367) (lf 270367)) (lf 7583965201) (lf 1153060609204125884) (lf 7896134291938117009438)) (node (node (lf 12684992653) (lf 134152364916786) (lf 12684992653) (lf 12684992653)) (lf 138003676356819) (lf 3277107) (lf 8855365006862502707272))) (node (node (node (lf 24740152582155) (lf 111062621102130) (lf 24740152582155) (lf 24740152582155)) (lf 16845856947) (lf 15638257863) (lf 981894683016511560)) (node (node (lf 12282224793) (lf 115458116829196) (lf 12282224793) (lf 12282224793)) (lf 118211393167559) (lf 9150688575524852891828) (lf 7379454319987958022172)) (node (node (lf 125905692598437) (lf 91270471270436) (lf 125905692598437) (lf 125905692598437)) (lf 1089990970819895490) (lf 2105597) (lf 8043618178033072422952)) (node (node (lf 11879702673) (lf 16778838086) (lf 11879702673) (lf 11879702673)) (lf 6241820749) (lf 3342661) (lf 9372081028500401651824))) (node (node (node (lf 918820095555379332) (lf 17248698450) (lf 918820095555379332) (lf 918820095555379332)) (lf 16980091053) (lf 136905372803241) (lf 8043492064049366286352)) (node (node (lf 1269787) (lf 91268994875406) (lf 1269787) (lf 1269787)) (lf 118761216090310) (lf 140204310323383) (lf 7527172387765978988572)) (node (node (lf 127005875364007) (lf 9076843009546522525732) (lf 127005875364007) (lf 127005875364007)) (lf 16577667287) (lf 3482023) (lf 9372080991117006307372)) (node (node (lf 133053390684339) (lf 16778936402) (lf 133053390684339) (lf 133053390684339)) (lf 6376087639) (lf 3473761) (lf 1107974028415385612))) (node (node (node (lf 113809185431687) (lf 7748272099076415275020) (lf 113809185431687) (lf 113809185431687)) (lf 17114325175) (lf 8389238829) (lf 9150485859658302554128)) (node (node (lf 10478164998020239958028) (lf 137452510625806) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 990906280989769868) (lf 9445854497302812229816) (lf 6863008537417445982238)) (node (node (lf 828759099802173604) (lf 909835988325941298) (lf 828759099802173604) (lf 828759099802173604)) (lf 14564384969) (lf 3440925) (lf 9371900852629469298742)) (node (lf 16577405111) (lf 14966972575) (lf 3342711) (lf 747686059164614682)))) (node (node (node (node (lf 13356032135) (lf 1157533967026012198) (lf 13356032135) (lf 13356032135)) (lf 12416622745) (lf 1712289) (lf 878304192388087836)) (node (node (lf 12147957893) (lf 97865930522636) (lf 12147957893) (lf 12147957893)) (lf 2105505) (lf 1675405039931916340) (lf 6198817663272125448220)) (node (node (lf 1319071) (lf 9076689881661633511450) (lf 1319071) (lf 1319071)) (lf 14027432137) (lf 1720445434923302974) (lf 9150566932148176764958)) (node (node (lf 11879702695) (lf 1126035158719184946) (lf 11879702695) (lf 11879702695)) (lf 120410684874907) (lf 3522871) (lf 9372026963314640552008))) (node (node (node (lf 42333143965709) (lf 141304022843442) (lf 42333143965709) (lf 42333143965709)) (lf 4094124077) (lf 15503777959) (lf 6862873421732043227152)) (node (node (lf 14429905049) (lf 134149814779916) (lf 14429905049) (lf 14429905049)) (lf 127007486173319) (lf 69827109511255) (lf 6862972507520915324956)) (node (node (lf 1026915284316102788) (lf 909835987386417188) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 7852433491) (lf 3187075) (lf 9371846801737359360040)) (node (node (lf 11879653521) (lf 14094516306) (lf 11879653521) (lf 11879653521)) (lf 6241755165) (lf 3293511) (lf 738678858970333196))) (node (node (node (lf 1171471) (lf 137454524047464) (lf 1171471) (lf 1171471)) (lf 4228341791) (lf 9150666052579048063144) (lf 7379472327789397770256)) (node (node (lf 32437539397643) (lf 97866064740366) (lf 32437539397643) (lf 32437539397643)) (lf 127557846040777) (lf 9372063017957968363702) (lf 9150566931048665137180)) (node (node (lf 1035927981128999046) (lf 108862791794726) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14430134471) (lf 3211529) (lf 9150485876150976970798)) (node (lf 11363716799950966136868) (lf 8523604055) (lf 3178857) (lf 801729253887852558))) (node (node (node (lf 927828394321764486) (lf 6567734521552385032204) (lf 927828394321764486) (lf 927828394321764486)) (lf 516153) (lf 16577896691) (lf 5829873772398985314328)) (node (node (lf 8117414157133615939724) (lf 134149948997646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912858300615) (lf 140204578660539) (lf 7379535385880762466334)) (node (node (lf 1044936280432255140) (lf 9002902918560800620594) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 16711885013) (lf 3178789) (lf 9372026953419035902006)) (node (lf 12819292327) (lf 1056857) (lf 3449251) (lf 945844442769276954))))) (node (node (node (node (node (lf 1597573) (lf 137449759260698) (lf 1597573) (lf 1597573)) (lf 8120639543) (lf 1827025) (lf 3391869)) (node (node (lf 3288473615) (lf 1125984578633416716) (lf 3288473615) (lf 3288473615)) (lf 1564833) (lf 16577880243) (lf 6198817661073102192664)) (node (node (lf 12819095707) (lf 90170288537626) (lf 12819095707) (lf 12819095707)) (lf 122609439694991) (lf 1135045111048782010) (lf 8855274911780210950174)) (node (node (lf 1523886) (lf 1107996570953891890) (lf 1523886) (lf 1523886)) (lf 52232909905947) (lf 3162407) (lf 8043735281518988918842))) (node (node (node (lf 145140367032336) (lf 17248337958) (lf 145140367032336) (lf 145140367032336)) (lf 12685107379) (lf 1990887) (lf 981891931754414110)) (node (node (lf 14295670917) (lf 9002902897670079692812) (lf 14295670917) (lf 14295670917)) (lf 21743894600) (lf 136905641074869) (lf 7895918118056491204636)) (node (node (lf 29140078370853) (lf 9002956948562189631514) (lf 29140078370853) (lf 29140078370853)) (lf 1522266157846528083) (lf 1153061708849987774) (lf 8855220874082240544808)) (node (node (lf 855780697969049742) (lf 1107996572296069190) (lf 855780697969049742) (lf 855780697969049742)) (lf 9224371956933029675162) (lf 3506497) (lf 9150666037728258162766))) (node (node (node (lf 95117487743109) (lf 17248600134) (lf 95117487743109) (lf 95117487743109)) (lf 4094009373) (lf 62129453998121) (lf 7379400270195359711248)) (node (node (lf 117659959279768) (lf 7748326143371455447054) (lf 117659959279768) (lf 117659959279768)) (lf 1646665) (lf 1684415537855774774) (lf 9371765730346996776988)) (node (node (lf 161631296618535) (lf 9076689887159191650340) (lf 161631296618535) (lf 161631296618535)) (lf 16443449557) (lf 3285391) (lf 9372026945722454507560)) (node (node (lf 168228903354419) (lf 16376217716) (lf 168228903354419) (lf 168228903354419)) (lf 14832853149) (lf 3293523) (lf 111061480079372))) (node (node (node (lf 43432789811215) (lf 2105594) (lf 43432789811215) (lf 43432789811215)) (lf 8523341855) (lf 925773) (lf 7379517363785671557136)) (node (node (lf 102265185861787) (lf 9002902898769591320590) (lf 102265185861787) (lf 102265185861787)) (lf 1679437) (lf 2039929) (lf 7379454321087469649950)) (node (node (lf 7046766631) (lf 137452510822438) (lf 7046766631) (lf 7046766631)) (lf 5973401625) (lf 3211535) (lf 9372026952319524274228)) (node (lf 12685058213) (lf 14967070927) (lf 3457393) (lf 10805690382)))) (node (node (node (node (lf 11074117765) (lf 111061681578020) (lf 11074117765) (lf 11074117765)) (lf 8120639529) (lf 1810641) (lf 3539325)) (node (node (lf 97316511015053) (lf 90169349013516) (lf 97316511015053) (lf 97316511015053)) (lf 1548449) (lf 9224480056519836713138) (lf 8043537104443686584344)) (node (node (lf 14966579343) (lf 7305712378589747757082) (lf 14966579343) (lf 14966579343)) (lf 999913480378695822) (lf 14020102025498824769596) (lf 7600959365160463040542)) (node (node (lf 11879686285) (lf 1126015367509590066) (lf 11879686285) (lf 11879686285)) (lf 138003542139083) (lf 3326247) (lf 9371927876426256826426))) (node (node (node (lf 1812062219) (lf 137450094862374) (lf 1812062219) (lf 1812062219)) (lf 12819325083) (lf 15638241445) (lf 918841538850160698)) (node (node (lf 116560313385092) (lf 1098989369148997644) (lf 116560313385092) (lf 116560313385092)) (lf 179225630408775) (lf 9298276040563618513108) (lf 9297870667660967264284)) (node (node (lf 160532187676709) (lf 134150754304026) (lf 160532187676709) (lf 160532187676709)) (lf 120410953392339) (lf 1056889) (lf 8855256902879259574312)) (node (node (lf 7583703057) (lf 9003056051943247773766) (lf 7583703057) (lf 7583703057)) (lf 6241869909) (lf 3195205) (lf 9372026971011221946454))) (node (node (node (lf 112711552835717) (lf 115462277963858) (lf 112711552835717) (lf 112711552835717)) (lf 16980091067) (lf 1621361843598065704) (lf 7379409277394614468624)) (node (node (lf 1261056277933719577) (lf 7305649321597894688782) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 860233) (lf 136905775308983) (lf 9150422815860589019164)) (node (node (lf 127005338443943) (lf 1107996570014367780) (lf 127005338443943) (lf 127005338443943)) (lf 65426781003847) (lf 3350935) (lf 8043618180232095678508)) (node (node (lf 133603213631667) (lf 127557442535506) (lf 133603213631667) (lf 133603213631667)) (lf 16980353229) (lf 3375457) (lf 10805673996))) (node (node (node (lf 43433863667727) (lf 6124958620587021942796) (lf 43433863667727) (lf 43433863667727)) (lf 17114325179) (lf 8389533773) (lf 7527172381168909221904)) (node (node (lf 119859250970779) (lf 13557153806) (lf 119859250970779) (lf 119859250970779)) (lf 120960239378634) (lf 113643749955257345633878072) (lf 8043564129339985739806)) (node (node (lf 128105521160359) (lf 134151559610406) (lf 128105521160359) (lf 128105521160359)) (lf 5973286937) (lf 3424537) (lf 9371846809433940754486)) (node (lf 65424633258023) (lf 17114587351) (lf 3211639) (lf 137449759162382)))) (node (node (node (node (lf 13355835527) (lf 801732003941990438) (lf 13355835527) (lf 13355835527)) (lf 12416639129) (lf 2105561) (lf 3506559)) (node (node (lf 10537345157) (lf 9002758782482003574796) (lf 10537345157) (lf 10537345157)) (lf 2105529) (lf 66528305913909) (lf 8043681219631762702360)) (node (node (lf 270365) (lf 8560181047596826542106) (lf 270365) (lf 270365)) (lf 14027448525) (lf 2089087) (lf 8043735266125826129950)) (node (node (lf 103915460010125) (lf 135251876560946) (lf 103915460010125) (lf 103915460010125)) (lf 138003676356811) (lf 3309875) (lf 9150512912042392404040))) (node (node (node (lf 42332338626571) (lf 11946696754) (lf 42332338626571) (lf 42332338626571)) (lf 16845856923) (lf 15638257831) (lf 1144046259834699888)) (node (node (lf 14429708441) (lf 9002956940865608237068) (lf 14429708441) (lf 14429708441)) (lf 127007486189767) (lf 9298262528114529304756) (lf 8043537106642709839900)) (node (node (lf 99517145063557) (lf 7305712384087305895972) (lf 99517145063557) (lf 99517145063557)) (lf 1089990970954113218) (lf 2105593) (lf 7527172394363048755240)) (node (node (lf 11879686313) (lf 9076897071433748742214) (lf 11879686313) (lf 11879686313)) (lf 8389369941) (lf 3162439) (lf 9372081032898448162936))) (node (node (node (lf 918828891648401540) (lf 137453047652434) (lf 918828891648401540) (lf 918828891648401540)) (lf 16980091037) (lf 132506789159081) (lf 8855148803294062952464)) (node (node (lf 17044376608779) (lf 9002758783581515202574) (lf 17044376608779) (lf 17044376608779)) (lf 127557309112518) (lf 140204310192311) (lf 8043681221830785957916)) (node (node (lf 127005338427527) (lf 135250937036836) (lf 127005338427527) (lf 127005338427527)) (lf 122609976631495) (lf 3514795) (lf 8043618181331607306286)) (node (node (lf 133053390700723) (lf 135255500439656) (lf 133053390700723) (lf 133053390700723)) (lf 8523604059) (lf 3490145) (lf 725164211931660302))) (node (node (node (lf 113811198697607) (lf 8559928838321111941132) (lf 113811198697607) (lf 113811198697607)) (lf 12819226783) (lf 13577380161131920359472) (lf 7896134284241535614992)) (node (node (lf 10537361549) (lf 115458251046926) (lf 10537361549) (lf 10537361549)) (lf 120960038027404) (lf 9445854497302006923448) (lf 7379517371482252951582)) (node (node (lf 8560118009301034123428) (lf 7748524321546269409330) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 16711885015) (lf 3490077) (lf 8855401025763917086774)) (node (lf 12819292339) (lf 17114587295) (lf 3375481) (lf 801729254693158938)))) (node (node (node (node (lf 2751668241) (lf 945847192018108454) (lf 2751668241) (lf 2751668241)) (lf 16711622837) (lf 9445732885817342951584) (lf 900827138327379996)) (node (node (lf 14295441541) (lf 909835985775804428) (lf 14295441541) (lf 14295441541)) (lf 9445588753034933305504) (lf 1675407238955171892) (lf 6641539521041959993372)) (node (node (lf 1319069) (lf 1126008768829112346) (lf 1319069) (lf 1319069)) (lf 14027432081) (lf 140204578889951) (lf 9298140884738121613342)) (node (node (lf 11879702671) (lf 945866985710436422) (lf 11879702671) (lf 11879702671)) (lf 138003407855771) (lf 3350935) (lf 9372062992111659581512))) (node (node (node (lf 42334217707533) (lf 945864784204152902) (lf 42334217707533) (lf 42334217707533)) (lf 4094124061) (lf 1108013067185733798) (lf 8043465042451602014224)) (node (node (lf 14429708423) (lf 135249326424076) (lf 14429708423) (lf 14429708423)) (lf 7896134315035445444742) (lf 69827109511223) (lf 7379481341585722294300)) (node (node (lf 1026919682362613892) (lf 7748524313849688014884) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 12544308438262711230546) (lf 3195139) (lf 8855364989270316662824)) (node (node (lf 16174686377) (lf 15570911336) (lf 16174686377) (lf 16174686377)) (lf 8389369885) (lf 3342663) (lf 1157515273583230988))) (node (node (node (lf 17043571204107) (lf 17248977012) (lf 17043571204107) (lf 17043571204107)) (lf 8523341883) (lf 9150634525732254580904) (lf 7527046280379342618640)) (node (node (lf 50029725442059) (lf 909835985910022158) (lf 50029725442059) (lf 50029725442059)) (lf 120410416455883) (lf 9372063017957968232630) (lf 9298140883638609985564)) (node (node (lf 1035927981531652230) (lf 1044946175365283878) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16577650899) (lf 3293449) (lf 7896134300734210031662)) (node (lf 12416622771) (lf 6376054815) (lf 3211625) (lf 891801246435426318))) (node (node (node (lf 927837190414786694) (lf 7305604284502109274124) (lf 927837190414786694) (lf 927837190414786694)) (lf 96718788214909369626001440) (lf 16846332147) (lf 6198808653873847435288)) (node (node (lf 52228882915343) (lf 135249460641806) (lf 52228882915343) (lf 52228882915343)) (lf 114912858300559) (lf 138005018534075) (lf 7527109338470707314718)) (node (node (lf 12550791341) (lf 1126008770439725106) (lf 12550791341) (lf 12550791341)) (lf 14564368537) (lf 3195173) (lf 9298276005921082507318)) (node (lf 16577454263) (lf 729121) (lf 3506553) (lf 10805788698))))) (node (node (node (node (node (lf 1597575) (lf 141304022646810) (lf 1597575) (lf 1597575)) (lf 3825639449) (lf 2105567) (lf 3416479)) (node (node (lf 5435957263) (lf 7305649320498383061004) (lf 5435957263) (lf 5435957263)) (lf 2105535) (lf 16846315731) (lf 6862900447727854010392)) (node (node (lf 122606218076303) (lf 9076536759274302636058) (lf 122606218076303) (lf 122606218076303)) (lf 122609439662223) (lf 1144052310303523002) (lf 9150422816960100646942)) (node (node (lf 1417261) (lf 137452510920754) (lf 1417261) (lf 1417261)) (lf 121510733439179) (lf 3211559) (lf 8855419042361449857082))) (node (node (node (lf 145140367032344) (lf 1157559255793827878) (lf 145140367032344) (lf 145140367032344)) (lf 12685107355) (lf 1892547) (lf 918841538447507508)) (node (node (lf 98966516727940) (lf 945866981818122252) (lf 98966516727940) (lf 98966516727940)) (lf 21743960136) (lf 139104664461525) (lf 8043492070646436053020)) (node (node (lf 1315079681447624741) (lf 9076743924857162055706) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 185823237144659) (lf 2105473) (lf 9150368779262130241576)) (node (node (lf 3288719377) (lf 137452511084614) (lf 3288719377) (lf 3288719377)) (lf 9224371956933029609626) (lf 3522881) (lf 9372026966613175435342))) (node (node (node (lf 112709673787525) (lf 141304023007302) (lf 112709673787525) (lf 112709673787525)) (lf 8389107741) (lf 66527500509225) (lf 8043483056850111528976)) (node (node (lf 117659959230598) (lf 8559982882616152113166) (lf 117659959230598) (lf 117659959230598)) (lf 7047028807) (lf 136905775538391) (lf 7822257242551085383708)) (node (node (lf 161631833489447) (lf 1044946175231066148) (lf 161631833489447) (lf 161631833489447)) (lf 1098999269854716114) (lf 3293443) (lf 9372062974519473537064)) (node (node (lf 168229171789875) (lf 16510435446) (lf 168229171789875) (lf 168229171789875)) (lf 14832804045) (lf 3342675) (lf 945844441829752844))) (node (node (node (lf 43433863553039) (lf 1157560360539963508) (lf 43433863553039) (lf 43433863553039)) (lf 12819325111) (lf 1024077) (lf 9371765723749927010320)) (node (node (lf 119857371906203) (lf 1126008768023805966) (lf 119857371906203) (lf 119857371906203)) (lf 630797) (lf 66528440393833) (lf 8043537107742221467678)) (node (node (lf 7046766629) (lf 115459861659686) (lf 7046766629) (lf 7046766629)) (lf 8120901717) (lf 3440913) (lf 8043618185729653817398)) (node (lf 16443154597) (lf 17114587355) (lf 3178869) (lf 17248141326)))) (node (node (node (node (lf 1351813) (lf 945846092506480676) (lf 1351813) (lf 1351813)) (lf 8120639513) (lf 2105565) (lf 3359103)) (node (node (lf 7674638256168252850316) (lf 9002749775282748817420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2105533) (lf 2007157) (lf 9371765728147973521432)) (node (node (lf 8191210140627843104910) (lf 7748434236359582302234) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5436465169) (lf 139105067245757) (lf 8043681222930297585694)) (node (node (lf 12684992677) (lf 127555295051826) (lf 12684992677) (lf 12684992677)) (lf 121510733373595) (lf 3162419) (lf 8855355999663247949896))) (node (node (node (lf 1155085) (lf 141304022745126) (lf 1155085) (lf 1155085)) (lf 16845889723) (lf 16443547813) (lf 981891933633462330)) (node (node (lf 116560313417860) (lf 1107996568403755020) (lf 116560313417860) (lf 116560313417860)) (lf 179226167279687) (lf 9298276040563618513076) (lf 9371657643955939688476)) (node (node (lf 99517413531813) (lf 16778477594) (lf 99517413531813) (lf 99517413531813)) (lf 981902380739748034) (lf 1056881) (lf 9150404808059149271080)) (node (node (lf 11879702701) (lf 134153707094086) (lf 11879702701) (lf 11879702701)) (lf 8389369947) (lf 3260741) (lf 9298276023513268551766))) (node (node (node (lf 112711552966797) (lf 2105546) (lf 112711552966797) (lf 112711552966797)) (lf 12685058221) (lf 136904835915945) (lf 7600770206279531741200)) (node (node (lf 1515673) (lf 90169483231246) (lf 1515673) (lf 1515673)) (lf 128107668906183) (lf 140204310421719) (lf 9297996768450533867548)) (node (node (lf 127005875314855) (lf 137452510806052) (lf 127005875314855) (lf 127005875314855)) (lf 14564384979) (lf 3416479) (lf 7527172396562072010796)) (node (node (lf 102266796671155) (lf 134154512400466) (lf 102266796671155) (lf 102266796671155)) (lf 14832738461) (lf 3408225) (lf 17248124940))) (node (node (node (lf 9961593105863934074890) (lf 7305550241306580729868) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 12819292335) (lf 8389533741) (lf 7600959357463881646096)) (node (node (lf 1286173) (lf 1098989369283215374) (lf 1286173) (lf 1286173)) (lf 990906280989769868) (lf 136905775554793) (lf 6862999530218191224862)) (node (node (lf 128104984289445) (lf 135251071254566) (lf 128104984289445) (lf 128104984289445)) (lf 8120901657) (lf 3490073) (lf 9371864823832450269238)) (node (lf 11437512784544570728486) (lf 14967038111) (lf 3252619) (lf 141304022548494)))) (node (node (node (node (lf 1368199) (lf 1157522971909570598) (lf 1368199) (lf 1368199)) (lf 16711622839) (lf 1777825) (lf 3539327)) (node (node (lf 12147990681) (lf 7305712370893166362636) (lf 12147990681) (lf 12147990681)) (lf 1450145) (lf 68727329169461) (lf 9372026936926361485336)) (node (node (lf 270361) (lf 108861986488346) (lf 270361) (lf 270361)) (lf 14027448521) (lf 1720445434923499582) (lf 8043744273325080887326)) (node (node (lf 846773498580074636) (lf 16778674226) (lf 846773498580074636) (lf 846773498580074636)) (lf 122610245001371) (lf 3326259) (lf 8855401035659521736776))) (node (node (node (lf 42333143932939) (lf 17248436274) (lf 42333143932939) (lf 42333143932939)) (lf 9224227824150620029082) (lf 16577781959) (lf 5756068777307456864272)) (node (node (lf 12282175623) (lf 127552744914956) (lf 12282175623) (lf 12282175623)) (lf 127008023060679) (lf 9298276040562678857908) (lf 7379472334386467536924)) (node (node (lf 125906229502117) (lf 909824992269975588) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 2105585) (lf 7600959370658021179432)) (node (node (lf 11879686289) (lf 1126034060549718086) (lf 11879686289) (lf 11879686289)) (lf 6241820701) (lf 3211591) (lf 725157614727577612))) (node (node (node (lf 918828892453732493) (lf 141304023105618) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228341815) (lf 136904835670185) (lf 7379454313390888255504)) (node (node (lf 32437673631771) (lf 7305712371992677990414) (lf 32437673631771) (lf 32437673631771)) (lf 127557845983430) (lf 135805189939383) (lf 8043735265026314502172)) (node (node (lf 819750800968704134) (lf 16778559524) (lf 819750800968704134) (lf 819750800968704134)) (lf 14967038163) (lf 3547567) (lf 7600959373956556062766)) (node (node (lf 1482805) (lf 9076897090125446414440) (lf 1482805) (lf 1482805)) (lf 6376087583) (lf 3514795) (lf 738678859104550926))) (node (node (node (lf 113811198828687) (lf 78074720927756) (lf 113811198828687) (lf 113811198828687)) (lf 17114325167) (lf 140753663295664) (lf 9372026932528314974224)) (node (node (lf 12684861595) (lf 127552879132686) (lf 12684861595) (lf 12684861595)) (lf 120960239378572) (lf 9445854496202495295672) (lf 8043600158137004769310)) (node (node (lf 1044936279962468516) (lf 8560181060790966075442) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 14564384921) (lf 3359007) (lf 9150548930943806783542)) (node (lf 12282388647) (lf 778329) (lf 3408249) (lf 891801247240732698)))) (node (node (node (node (lf 4899151889) (lf 1157540564095877158) (lf 4899151889) (lf 4899151889)) (lf 12416524441) (lf 1892581) (lf 981891931620196380)) (node (node (lf 14295670937) (lf 7748524300655548481548) (lf 14295670937) (lf 14295670937)) (lf 1630403) (lf 139104664576213) (lf 6862900449926877265948)) (node (node (lf 1319065) (lf 13557252122) (lf 1319065) (lf 1319065)) (lf 16174948553) (lf 140204578889919) (lf 9371927861033094037534)) (node (node (lf 12819226791) (lf 1044946177512767558) (lf 12819226791) (lf 12819226791)) (lf 138003407790235) (lf 3375425) (lf 9372081006510169096264))) (node (node (node (lf 42334217805837) (lf 1044943976006484038) (lf 42334217805837) (lf 42334217805837)) (lf 8389107771) (lf 1908841) (lf 5829873768000938803216)) (node (node (lf 14429905055) (lf 16778362892) (lf 14429905055) (lf 14429905055)) (lf 8486430125394151096454) (lf 66528440148023) (lf 8043591149838238384156)) (node (node (lf 1026919682631049348) (lf 8560181053094384680996) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 134704738771155) (lf 3219847) (lf 9150512894450206359592)) (node (node (lf 1466419) (lf 1099005865984163944) (lf 1466419) (lf 1466419)) (lf 14832853205) (lf 3162451) (lf 747686058225090572))) (node (node (node (lf 25839664226315) (lf 16510099574) (lf 25839664226315) (lf 25839664226315)) (lf 4228309023) (lf 9150666052579047833768) (lf 7379481334988652527632)) (node (node (lf 50031738724379) (lf 7748524301755060109326) (lf 50031738724379) (lf 50031738724379)) (lf 113263389532354) (lf 9150697582724241866934) (lf 9371927859933582409756)) (node (node (lf 1384489) (lf 13557350438) (lf 1384489) (lf 1384489)) (lf 16577650887) (lf 3326217) (lf 9150666020136072118318)) (node (lf 12148170917) (lf 6375989279) (lf 3309929) (lf 111061480095758))) (node (node (node (lf 927837191354310790) (lf 7748326142271943819276) (lf 927837191354310790) (lf 927837191354310790)) (lf 1564861) (lf 16443662547) (lf 6862891440528599253016)) (node (node (lf 52231030431771) (lf 16778379278) (lf 52231030431771) (lf 52231030431771)) (lf 114912858267791) (lf 1144052860663513306) (lf 7822257243650597011486)) (node (node (lf 12483674284) (lf 1044946176170590258) (lf 12483674284) (lf 12483674284)) (lf 14564270233) (lf 3260709) (lf 9372062982216054931510)) (node (lf 16577388711) (lf 106390194915959185433296928) (lf 3539321) (lf 17248239642))))))
set_option maxRecDepth 524288 in
private def p18047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d86236874b8a6e14c434b874500461e6a398c46d08e61d422e4c42b0a6e14d42998a7f08b2028c2e446c58a6e14d420c841505320a540b982d3086a1162347c56f01990dae20c829b05320a541b581728ccf0aa4315ca7b025517e60d081588bcb11642e4c425095d171620c841505320a5452d4593885e079c2c944b788320a6c14c8092896314c429b87a10a66118c3d144618aa617921b5c01301210836230841f08bd076e25b8421096103c6006800881a714c429b877b0a661e042e285310a6e1dec299878108da1dbc29880d30d1e17e43b6801f0b92199a069c0f10a6214dc3bd85350efe17e43b6844106d614cc3c0852705320a3c315820d013e02643b086c50486082427680d30bee065c2a7812303b5083607885310a6a1dfc299820d0f0118ae29885370ef614cc2e28780841b124c10640d3805e14c429b877b0a6a1dfc2fc876d08820dac299878101a611b4333804b0edd083604f876081e314cc29887810a6a1dfc3b985370ef617e43b684410c561064207829508da1dbc17b802f08de1d2c025804d009e199c36280f1041a082439887610012005c5334a7f8a6e14d4299842b095a109422c45f98a6214dc3bd85330f0217e4236876e8df3002c2b345f98a6214dc3bd85330f0218ac20c8415081e11bc3a582f705a601342b3c019001103f6005800881a714cc2988781048e0ef429b877b062606b408c85350efe149c14d80d281e314cc2988781048e0ef429b877b062606b408c85350efe149c14d849106ce034e27685f70bf2153c2a885710ace1744078808b07fe034c07e805b0b9a1be253ec0170011181e4f285b48c0b181c30245c988320a6c14c85c893f327e422d45c98096024a19ec33d0b9217da53dc58114f3172c2d84a7783ce12ba53ac28f050e112411b4a1b890e286a539c32b14e300042e185e30a8529be20c841505b529b601285850ab318042ac4a1b8a6614c427f839d089116362c68a1b055d29ae1ad8a6094d300645304a67836a04bc0b94a61853e0b0a52ec31b05a5183e53080f282ef05e40bb81b514b917361438407021d16661ff85190c1e17320edc59903b52996216813c88f314dc23c47578b4209f2386c70d00ce0194374470d8e1a018c3ab4a6382e605ec21a815c8b3f167c13e44e1825e05ea26ec4dd084a13822ecc5570bb129861ff85710c0e173a52fc11d079e013c07d45c98c0e17222eac5550baa0ffa52ec42f027d167e2cf860f8c22183a52dc17900360b6251fc01b147d296620582da94af067c0c24a55825e065a529c45709ed29463de87bb0539293e1338184949b12042144a4b88fa10a2524c12f049e07a2523c4350851291612781b50539290e1e68512948307840b4813c947f10ec0ae4a3d83be074a51dc1df014d28e62448428946f091c5174a3585420b8a519c2e500a528c61198184945f14ac1de827d01e61684516c6070ae128ae0c88050945310bc2144a2788320a6c14c804b011d1df6241877c8b77172c2dd4a2583d603222a6c58d065615342e34a238af616123d5c5370a6a1eaa510c0010a8f15242a34a1f8a9a163250ec58d0562286e2a685bc943316dc15845658c06159250bc35b0032032250ac337015d14fe29f814893eb07b44fa89f08ef314dc29a8445088e1de23d5c445088e1eaa509c34d14230ac419584bb8b6e180c2e044498a6614c4224850309fe088c23e8481090e122425d4a0f80561dc6154853b8b5614ec29cc5390001176e0c8813e8b8b11bc3a544bb82820a1c14a8201106e21840f681c90b2a15242e2885310ba14d42988415081e0d1c19d83270ee212ec3b944498a6614c422485db0842140411988368b0715342c145db8bb6112420784070b0e0e8c1508429091220da506c489141708cc28045db8a6614c421285010466176a4eec9e50b7d176e2248836892b00044ee812c8893161c1c185330a62125420f84250a02088c22485da941302940044a0782ca051a2edc5350a66214c42e84ad095e0cdc0eb8a0488930e0c224449986920caa224c22310a6281c19d841f065216fc2e2853b0a92176c2f38595093612640e489eb03ae07b4408846310c2003c218813d10b2057c2244a07883e050414c8295140e0cec19485bf0b8a14ec2a485e70b2a12740e489eb03ae07b44088861001e10c40bc813c940f124c2488a05838e27fc1944a038b9617124fec5e30b85164e007813e8a8b0b2c15744958b0e27f423e848109fa214c42e8a03028206fc143829504020e0c24a85450b1206140cc8148892b14d429985930b86071424a8328940707b443049fd8b0e103c20383a3070614d429985310a02088c4fe81eb03da136c4304a01865607244ffc5c50b9616524fec5350a6207242ca85490b8a214c19589fd069213624fec141037e0a1c14a8201039216542a485c50542101c14d832b069221841a6884500320b0c181810f01911df629a853106ba13622c3c399109d125624a84970ef914fe2c3853f0b2207224fdc00f015d27e620f85370a6a106420a843305a611824fbc00f001127d60a489f393b216424f8c1ed039127be2c7857b8c0215ea4f6c071001127ae0ec81c68ac318042b049e98bc6164a2a0c5410001279e00a800893cb18042d549e3813a00224f0c0110011277e00089dd8af6180429c49db8c0616da4ecc6030b0d) (ReplayFast.packedGroup 6 0x110c3b5454d90d220ec42b81ed069a15340a445a190d227d441d459b8a6e14d4396872f08821ca22c6c7750e56110c3bb45798e7a1cfc22087368aef14d429885530e8d15d6008810300fd15c6220874285b3106420a82d88adb040c076456b8832101c21d83088ad31c34337449f893e129c21442d787ce149216ac2d508260b5a2abc31b0782107223ac52f08e91556299821d094613ca2a7c48506690bce200840505e50eee00880788233003c53240f3823200ec1dd80f28a4f11fc151834306651386107836f07fe15a406644bf89021402258c58d028d12ae0d0818487bf0a6c20c829901210f7623d842b06c710c421442c386b6030a0bbc117041e0dbc06685d309d9034e2eb857481770a7c20c841505860af405ac43305b5023e04786df0da20384357408f811e1c2c06c878c81330a7c18182e2811f037c06b871e810b103c04740498092103c042808f88320bda042c5310a6e106414c829b0092024c33b80850dc218d40478745003a1a5c04a80990011023e298853708320a6414d8049012619dc04781770a661ecc29a87b1016a1d9424987d101061fac024828f0a6214dc31a8299032e02de00789e0816b0a641478a548137072c11b408f895612c2042c5310a6e106414c829b0092024c33b80850a9e15c429987b3048e0ef4207808700760bdc2584087822a03ca042c5310a6e045429a87b10ad6021434b836f041e0332042c0490a6214dc20c829b053202140498676810b14c429a85370f62023c3d683630b9e15e429987b3077a0454293808504f6081406980b30e420f741ff8087020102162fb85310a6e02143b285350f62023c3d683630c6a149c2ab809b09d212fc069809f816e0022047c5310a6e02143b285f70b4214cc3d98247022a012429a87b10a4e106414d8299016a02ec39080d3040a097c13e8557013e024c3d4867706ce06ac0d484ed0e8a1d4421f84e0810b15e42b585310a6e045402485350f62106414d829907be1a5c2aa83f706c61eb405a80bb0e42034c12f810100b6023c33b85310a6e14d43d8855506c61eb41fb856b07be1a5c10485a10af214cc3d98247022a149c05a80bb0e42034c12f827d010a04022aac5310a6a14dc3d882090a661ecc24985270bee13b421f85310a6a14dc3d8863505320a54537855302f205ec2a8c01713ed0f7e104811506de03321dcc117077a15da058c00b032204ea051c5fb0ad902262d1827c809314c429b800b0b3614c429a85370f62022434b820f06de14cc3d9852701620ef41da83b90dc21ea425880a300921d9433b8493017213b421f801f003a1e6c2e287448173045c2fe85550d1d02c629885350a6e1ec40448697041e0dbc08b802f0a661ecc2938419080e0a6c0088019019a15ac2b6854f0aa215c42e885770dc203d42e6872101620ffc1ef830d0f4d02c6298853708320a6414d80910cee105418882d30f35022601785330a6214dc3d985350f62149c20c829b0532179405880b70172004404c872101a61eb404886e10226081412f836307ba19dc1de8247146e022430745e5801614dc298859b8c6a00222abc5330a6214dc3d985350f62124424987a9013e1d920f7c5ff03de155c2cd40998a6614c429b87b30a6a1ec404c87310f52124429885350a6e1ec405b80b901a613743d684bf10cd174e2fe856f8bae15ba2d8c013001115de12380f28aa714dc298855308821a622a9c5370a621cec3cd44e185320a54270408b87fe022c2a985d28ad315b42fd85d08aa7154c2b445498c2215da2a1c6030bd90dae2a1800082ef12c40bb85490b62105420c82d306d516c6166876e8a93105420c82d30a6e14d4299842b041a1164362842514ed0dae29b85330a621db43cf41778a6e14d414f836b085610cc22d8459058a05da255c5370a6614c42f284ab0f6511c62578a09095905de0bb84b108e2079c07e8299051e065c2f2867888e3057c0bb85350a66076c19b84b10a6e14cc29882e708e203f44fb87bc88e30a9c2d885490b0204a423884730f650dae14f817709620dac3a4874b813600223a4c5350a66278c0ed4699888e1d122e4c42f02790dae14f8299052a0dac4fb817a86d7106420a82db0a6614c43a5846d0f3e1a64011874882ef17240bb873106d612c414c82950ea6005c0bc47538832105416d87608e77110c39d47318a6a14cc04c809703b517260bb8419082a172400c82d286d7006429985310a6a1ed429b87b30832105416985c90ee61e7a0bbc177000614dc29a85330832105414c829506d6079c21784af027a006400b842502f20b4c22c436b800612c41b580530cf10dae29985310a6a1ed429b87b30832105414d829906d602443a4801508860b4c10688588cf314cc29885370f660a641478197095711c43a94177800612c429b85350a62106420a829b05320a540bb80af002e079c0b9801900220b4c0488a7f0ef611b43d84177896212ac0bb45e58a6e14c43984177802e000c29b85350a66106420a829b0532006400882d3012205dc21585e482ef105420c82d30a6a14c414a81770ef61e743a380210cf11dee20a841905a614dc298877b0ee61d1401086768ef714dc298876d88da1e6a255c4b103ce12ac04f80170ed91dce220876f859221023b6c5370a6a106420a8299052a05cc3b689f905b51db614a829902e6)) (q (ReplayFast.packedGroup 6 0x2564328095090e14c4299858709fd05460058a7c812b025403385350a6614c4207840710ca0a5424082d909fe136c11a83a303fe054214ac845109e0a8443280b3052a1064203883710a611c420a830d0fce0b8c1c1839f06561ffc2e1802d0bc60daa20ac067097e12ac0f58223140207241c18591146a180c17c8a18856b0ab44ed857c852b21942038419056a0a8414a830d05c61634412429590ca02cc14382950402105420383610192183a15ac86501660a1c14a8201082a101c1b08299104a112411a845e83b7065c0c04095812a211205dc223030e060a04ac09503b602ea0aac1a1002601fa0a9c2310309025605d809500ce14d4299853102a6219424082d909fe136c26c8223070607ac1a481ff102e280440f40bb8a6614c442780bb10ca121c15a40bb909e0a8405d82e30706216442984710656125c2e040bb909e0a842038419061a0be40aa81a100ce0604009815905320a5405d4155853602544108155102d0cd615183348a9b06842ba44c1809a002225fc1a100260572220c2a10851025604a844110c902562608094896f08d40c244498892214224bc6030b6e1512222c6010b560aa2220c449046a0b662998531097d054e03385350a62054a15cc2a30851025604a844508820b6422282b903090b660a08287052a080420a840706c20a6416c444188921102222c0b308830a844284095882a101c1b0814105320a541438441012a0804222845f85b20612222c141050e0a541008415080e0d84207828f08920e9442281850332060c41d8851100e21a42d084b70a9a0b840f680df14be1b0a04ac095088a211204ac441082a101c1b0814105320a1c0c28095034911160a08287053211040598185034a0664203840f074a10541b0885105c60be403a8077096e28942fb444185360ae216cc0c903490ae653a823510c90a6e059886482a30a840a841db80ce1df20aac82b103614cc2988415080e0d8440f8571056216dc30185910b820cac193838302aa071c1118503105d055619b85350a66075c0ed882709ce125c3d7415180ce10a42168299052a05cc0a84153890a07e426d415180ce14dc29a8419082a0b4c22f40b38a6614c4506406781660a5421d80670532054a059c0b300ce05340a88435084e0a6414a8181017719bc00440b38ad602ec059805b084e10642038299050e0c340d28185109e20942e28a7482a710cc0bc40678c2210d442c861108722184308806702a6055421d8407083202cc02d830d0176109c29a829b051e0a1c16c85530af2166c42784bd05be0ae42e282370b9a060c51385f1058e211216cc2d90c21019e30882d900cd0556308843510b2184405d82d90876101c20c80b300b60c3421384250536213c2e285cd00ce054c0aa81d10e960302033c29b0166016c21380bb0c2210ec2038419061a15e442785c50b9a0b7c29b81810882289c033806d0caa1934222864885b310ec21a82d88be31c4403286728af314dc2bc85f1088e110c3c945f18a6e14d43d284450f2917161cd82e28983286c43242bb83220bda15cc0bb084a0ade2998531056b0e6427f41358bc617c2098c009013a030a05dc13508760a64219829502f204d426082b902620adc1a480ba826302cc02d813508760a1c14c81a5030210cc2138295056a0aec260817502620022260c13508760a1c15b843708660a5443088590aa613042cd856b040116361cf8448856f04d421d829908660a540bc858d026a0adc21b843b08660a541438861104a21642b58201106e07b42cd458d826a10ec143843708660a54430882510b215ac100883703da163209ac6110872105420383610a62109429988650a0208d420784ff07460a6c059805b0b9a11c42138407083202cc02d830d05be10d420a85c5029a216416881348b8b02cc02d81810b8a289c2fd871300c619d2238c47110c117ee033806d0ca1110629a84408af314dc29a85788b1b14dc29a858c8ba30e7c27f44b7908e12dc43445718ae220aa2e2c05b0536106414c875d0dd601940488660888317142e8872708821c8a2bbc23103a915c640d834d103d04d629a81350c6915ae43284250a6614c450544b7869a215a238c845069a214a09ac5350aee1eac2b840b38fce14c42128533026a13fc308843b084e0a6c20c82990342004c0c0800901660e642b585fb00fa064404940b3884e18440098009001e19dc14a8611026a14c421285330a0208cc0d08013084e002420a84b7016608d420f85350536103c1478471001607a41a380fb015519de3088427002600240d08181086a0a6414a866f02ad04d609a828f050e18443f781a1030a08dc21380130012040c25bc4b700f119be098817a826b04d43f746358aee1e642218738826b18440d0801303ee04d2308c4250a6614c44328501046a183e22488248bf710642038299051e0c2403e8045808a065a2fbca1d029117b64ec85ac896f002c25b45e585f228d22e2c5370a6a17122ebc02b0292151e00085470b15032600880c88ba7066429f45778a6e15da09ac427026915de3a087ab0f2d154e29a85310092154c2bb84450f3904d6004842503a20a6414a8157026a298a2e8c443088a1d6a2e2c75f0e4a111c3ac40c98206032204ac1030022002407280950185168e15880010b6e180c29e459b8a6e14d42cd87790ed2) (ReplayFast.packedGroup 6 0x60a3acc43b00361d623adc18104ce084c3a8475982b2084c0c282670ea706140c08751836a092c024474b842601223a4ca4f02ad1d1e0c581808e7b004c39e41db8236047c0ed47458236047411880e48e87048408d873c8e83003c08e811f14751c8639082a88e7f08cc1d2473d834201e216bc43705ad1cee208841b05ed161e090811d0b0e1ade00580508b0f047408f8587066e1a3e00580a88b0f00bc08d811f0b0e000c0618349064e171c000811b023a1a3c3ed802d0fea1adc0be80e48e43277419446b7805a1fd425b88388d1f048408d83bb034220540be81990236047435b87c100561a3a35bc187032220242f7c161028a17bc2c2468f81ca1fd22c3c121023a1f0451982a88aaf047408f80a88a7b122c19845358b76177a299c43b057d14c61b883eb87d6019a022c1b7008913f604981b3030112f61ba84f487fb0fe41fd83fd04ba1a3a249c35d09060cc2104c2210a6900fe104849309d100f601e803b007e196a01ec6b7007a191220ec165089a1c840a343938016029a16bc01906be298215bc39905c10a760c082690305093e1e083c70665024602c8053036e0242020c041049d0a6e02082d6850f01041c940958082155a042c0410b0d019e020841c80930a74020c84f10ca0adc429886500ce010442782a108521204430886500ce010442782a1085211f442e829b106e0cec29988650a6202141118503070602540c282870e760ca42e385790b7e14f40e285d10936118c25e8048810b21940338041109e0a8421480950e7a13f41708019109e0a84042473d90ca02542998531030a140c14383830e760cec502473b909e0a840ec89f7102117961c185e48e730b9417c82de8e6f088c0c246c3854227da315c0d90d9d17ae0148a208ba312741948a030bd5166631582a68b1b057c09e456787c209942cc4565846a060a20cc1650289103e5018328880f0d7c10043df8f16035c36e429986b60cd2037c56500dd076e0fb80c082670cec15340b393d20712020c84f10ca025402081870842019c299853109fe14042c680b3044605f441288370d86006c0f581590392057c099858f102215ec094404183b6103c20380950306010414c82e505ce0b7c17087cf06060e941ef80e300ad0a662b380950832103c14c800b001e1f3c17b88110126062416f865d0606020c3f34567812a06041438423001101060c08095084214cc29884ff0b1a174441281a10ace1ffc3f3802d0016003c3e7881105ce062402045678846159a398c57b02591cbe0cc81808e5b002c07a80ae8e5715ec2ce45d1884214cc29885d0810b03f4042472987360b8236fc2f701ea039a0edc06703b615c404a41db83b60d6c04a428f86860cc20edc42308420cd4394800905ba0e6c198840705320a3c098800f00161b7c0ed472980320252393c16302891c964ee83268bef0be42fb472394460512390ca1f0bc119860af86608b97172c51a42b7890e0ada143c299050e005400d81a48e3f18141ff471380520102388c57d0e1727640a34607854a181c15646eb842e13d2370c3bf074d1b7e16f807704e91b464f0810e8d8b122451e46c38036057213ac275021d1abe243839d06651a66007813a8d2f01fc03d81b30125130e27284c28d1f143430287568cf307ac0ad467783da051a33ac337066118461ce85e8849f093c0d7829c8787141c28083c30c2119ce3e487c7053919be0f681c4837306e423b466183ae04f22eec1ed028e057c2ee813c8b3f10d42cf437781820ddc1b04655869a0aba2cfc16b02b1146e2cf851a8ca30cdc1c183288c6b0c9c162834905810b5e1ad857105820c5c16085e9059e0e4a139c5050a0209cc16b424d8a0e13fc12685128c230944289460f842e13ca301c2a514f604a2300c349055d0e4e1c48393083917c6282851304fe14422f7c57b0b9917a62438334811b023402845e3886a178a2f3c53b0549178e0b681f102b5169600d85a48bbb075c0e245d993d207222e7c47d085610a22e6c1610251172e1c1832a8b8707640e244478986111c0a345b789760c9a2d5c595038916a618e809087030e0405645a783ca04fa2d2c29f01f9168616482ae8b3b059c094456384a6144a2a0c32713fe0712020c0830a82158c020459b838a165e4f7812c8a2b11f451444e1853e159a262c4c5065614541c18506822f045c2704115822a28ba0bbc52d02ed161e10c8a448a6b14d452944ed8a5a13b2275c52d09d5146629485188a3714a428d45178a52145a274c52d09d1033608b80cc8a1b14ac28640018b3a00022bcc59d0b2d157e2ce855e8abb172c2ae45758bc617a22b1c5ef0ac5156e30185dc8a97180c2ad453d8c02179a1ffc5cf07fd09f62d2827c8003152c00041138a7a0002080c11302010b5e29882d68a9f0a8c2a74571803229aa2b5c37914b9154e10c8a668a6f003451545258a66290a291c219149114860078a408127048404940918242024207dc11d01f50b7e15082de88ef14dc23b433185460cc2197c2a3065d0b0614f82c0857b0a7c15e42bf853e0afa199c2a306650b8615082e08a2714cc28944f78a6a13da288c5310a4913d629a84f489e714d4279410f8236043a24bc5310a4511c6298852088bf14cc288444984fa0ffc2ec85a6882b03d407542e384fa16a42d342d9820601ea14ac01514c1))) (q (q (ReplayFast.packedGroup 6 0x17e16f82e50242047429b805f0fae01a4184c2cd02ce180a034c121023a061c35b405f805a1ff41cf886280af015c0188323082e102408d811f014607ac018805700be01a41508323082e1024149811b08220a5c142811f0b0a0c241d285cf086a10cc1008361018600440d28a308613047408d811f0706039418481cb07250c26111829302360a1408f82010a9a005c3ed830901851616208840900620c8c150811b023a047c1c18585086a005c0fb85cf01860e941a480e50656088c2df8a0113ca161a2c2c05b00620c8c1498297050a08040d287450812104451883a4841b0d2406140a38182031400c836080bf048408d80a300620e0c02f820d005200b43e987b90e8a1f0408d811d023e039411189f50f7e005c2b9c0c1018607ac184c3491401017e02f820d8f6e00ac3ea839f0fd901a6034873b05bd01a602b8417052613cc16f82e50242047429b83090242047429b84170526046c20d82970c8a1cf4169817308ee083202bc2df05ca0a840188323082e0474208811f07ba10c403484290e760d1c216830900ae0134054430980620c8c20b8411068e0a4c08e828d023e15cc3f4802d061220022b9c03107061e5a184c74505ad01a61c18031090a1044204832309020e940348323082e1044090811d068e0a34149811f0a6e0b5e0f480aa80d30b5c03480898236047c00b81ff018101ae3e180290fb901a6090811b00d21f0c01480a30fb901a6090811b00d21efc01480a30fb101a608d811d006e161424080890fda017e090811b00d201ac02f864e811312140e1811b023e022429f81eb0189070e3e080290fb5022621084310692131c19585c113b627641578145058a057c22e40378242046c05140318242046c01b80a30ae61f3404482dd0056022401b8645082e106c16981c3006100de0448037005600a42ec40378ae602243db802d061100c6090811d006e19b401886d28c8b048408d8015060601ea2ecc7e107361f522c2c22301c915ce2b980890b0a1f8401687fb073e21522c2c57301120e642c2802d0fd916161cd8399100915ce044812102360b0c16e80a286130a4c1468297050a19cc1cd87b88387070c1cd82c91079070e16487f680af048408d811d00a2015c00182dd00f502260448121023604743ef8029005a1f143fc8537101a03943a282231066002c090811d023e01440c381c303ae029a161c121023a04920e1c597038d050e20d841105d9049600580528147004403d40898242046c008807b0812106c184884b010f046c08f82c280bb002c02e4079819a028c0444063848e143202ec12102360174326806302861bd42c2801d0dca052c374800300f21edc02f8293051a0a5c142800f14a2047408f812480bb161432280630d66021c00e8285052e0a4c146800f14a2047408f805d024b288400085810b661af2043c6450286003c2c28005000604843328669024a198c5048671076e0da404381cb0f81021e142829705260a3452881c30b22163c2a5857b004a04b41058245010e15cc05180cc824b018c0078003023a047c0eb80ab066e04942af82a6824b0a1414b8293051a2944090815f02ce1f2c21a8159024a05f432d4585823e0474340811b0d121acc0a185850f821a541c1800301860d2450087c706b61f0c15785d90b711ace08d811d0446035c07287b88b0b018c00181da8287000c08d811f0fa1017602e87b700061d0a031c0030526048408d828d052e0a1408f87bf0d66003c52881610cae1b94031858502861f460f580c08b0b047408f858b0b0a29e42bd86bd854e04ac19b81d70155018e00181210236018a34ac11f02361a2408e80e70d2a03643dc40638332018c03c87b68d670a4c14b87e68c8b0a4c090811d052e047c3228681003a1acc35e87d102961f9e00781728fa3047c08d800301811af608e811b0d420484322800300f21af403187b6806f048408e8035006e19123e7c21502b51f2610c821102b5177e16684e7054e177c22645a7831e169a23ac1ad062611d23dec06304c604023dac2130362052c0bc43e9841e13a205fc48b017e0754135810f06ae0fa205fc48b04e202fc08783e987d20cd23d9c2a101f91ec61bc837105811ebe19389dd054d177e53c85de8f5b0c0c16f41fb802e07ec0ae47ab82b609bc10880408f5306440c145218a4201223d3c01702b51e9619b80ac8f470c6c52c82f68f4300340f081388f3f03ec055479d830606140c7818b033e0122058c1910161181e16486068f3729e43b94799885a10c452640b18302060c14e80b08f2f0cec390479585920ab23c9c40105ed1e3613b826d03091e2e1378a4e8f0309dc1f8477f8a061df6283847d0a250dce1508008857f0b7c51a82bf14c20f8c1b9477787de09d2058c00d032202c43b78777027d1c7e38f850c84d3000c0c18181027604fc3ba824904d11dde12487768ef708d4075477983060604134c2690eef06c40244775827e086409d4773859a0a923b7c191001a02c410c813e8a67006c299476d810600922afc55f004916a6164897685eb006c530405980b20142178c2f5081a0bc202cc5a900b10dd626d84e306ea13da2afc55f0b651dae16482a487e30fc42884769843e030229ac4e70a6a11323b2c4350b9d1d861cc85e88ebf0614125818081ef089c07b80e486e70dcc04a475d8452) (ReplayFast.packedGroup 6 0xf7a066c11f0d22047436481210cd6046c3818417022209f43ab856f0c0a007c3c1820901b61e141b480cc81b7123c25083df077a1432069c1210cd606ac0d6873308a61e1a01fc1210236044408e85c5007e035c11e865301a60fdc1fd83f906d20d941b6836f0e2a1c5c387871b029a096c04780db04ba0b8c0d581ad0dce08e438c425d882e046c10582070dce1bc4252820881b7105c149811b0c2e183428c84b909e6123c25080da84b7102414284c90a21053608d811d04ae097437b8259011d034e08d803f01ae048432985c501a6007437340d3823600fc06b81210ca61714088811d051a10440a680d304f6080c10782070dee1c6c37884530e320c4c12c808f04b612e4266871707b6146430a85d50bb20d9e251851284b7046c06b81210ca608f420b82930aaa13d430785d90e3a10fc247850d0c12118423a425988120a14265851081a700fc06b811b0c4a0474069825904ae097437686f7011e052e0a5823b88120a1411d414b82961024149828d08220a5c142845f0a2606e40ba851109a6145211dc5110892125a069c03f01ae048408d865308360a5c06981ad08ee1c6206dc50d0e39034e01f80d70236171409086530222053411e827d003e034c06d80f381e6179a11cc41b052e115423c414d823614bc296871908a61c6a01fc11d051a104408f803f0dba144c0a684a3094202aa0a6c411051a047401f86dd08be144c23e811b0d4e096c09086470c3e171420d82970db60d9c23c86d909aa11bc11d82390d721afc25484290cc60a4c14b812f02ea05340c2446f823a048432381ad06de083c296848f0812044414282e30bfe11bc1f444d5823a00fc36e8411051a11c63be845e876b11f42834367823a1044146845f0a2611f430f85070373102414283dd0a2100fe08d811d0d4e096c09086470b8a106c11f83b50db6083c1b7803f06ce10fc0dc85090a060dbc107852b0812044414282e30bfe13ac237c4b90a210d9e107852b023a0484323811108360a5c23c86d9035a09f42b7836688931204282436786de083c066403f8a560474090864702361a9c204811108360a5c142803f08e2023c1f08367087e11e436c81ad0a350d9e08d811d0d4e0f8429581210c8e04441b386d9035a0c4c17184490bfe142c276436788360a5c23b403f8a56047409086470222106c25c803f087e13ac2ff82e3037306a40d686b903721b6201fc4b90a5604740908647082e046c088841b08220a5c23c885b0db206b4221846f05c61ad435c86170bfe145c2748367007e023c24786d70d7e148c1a3848503aa13542a743b5847e14ac08d811d0d4e096c09086470b8a105c149811108360a5c32d808f0cca11e427a84f70db212e424781ad0a2e184c30b860505c6143410383b50d7e129436b4665823a0484323801f003a1b5422b86b48cc7007435a465b8a12105c2048293050a196c23884f308fa141232dc11b023e132c26480c48c9f048408d864b035a1c12315c11b023a1c1c06c86cc8afb046c08e857c8bcb046c08e811f0cfe036434345d981ae0ef438e45c58236047408f868b01ae1a0a229c41b052e114c23c41018a9204022bec62b0e1115ce00085bd0559156e3d880668a7f16b42d789db13fa0ab42f28328892309dc0d284390a2106be0d7819686cf0d9c24884e8878b0f1407d4531843a129427b4469836e024a1c9c02d00010c5e160831714c10c56234849c849f0b8418a8a34841b156c2be41c38462003c0ef81cf03a610840a98183027a06bc137818f0e95068e1188182833b0a842e241258346067402440b58806101453080b5057901d609680bb038d01ae18a8487049e121c2f485310665015e13f822f0f1a1dfa018c05708221024018832307460e8408e811b046a039202bc0310242046c08e811f0706015c16e806b00ea0cdc09283930052070c106805f0e8a1f6c05381d701ca088c50241c380ae0e0c018811d02420b740928003041a070a1c9c33705f20e4c08d811f06920d3406287d303d607fc0fc87bf0f820ca42e085c713b212ee2bc85868387046c08e811f00be1d1407281c3044615ca03ac075041b01ac02b82f90062046c08f83830586000c106407580ae0b74090811d024a01d2203c11b023e000c0614393856212ec19242c385422782106c20d142101d602b806b05f200c41c1811b023e01d40f580c50692284203ac05f023a046c07282230e8a070c08f8a010692030c00180a880d700c403a82c30726017c3a281c300d6006c08d811d023e0e0c0728223080e02ac19b83290b8e15e43e881c8880f017c08e811b01ca088c3a281c3023e075c0e385951406083419543938242046c39e42c380ae0b74161407580ea015c16e87ad0586017c3a2806880eb015c16e82c31032015c090811b023a01ac3e1802b0fee1d1441880e504460eec08d811f033201d43e8853e80d30a4c08d8285023e006406084070185017e02f8029005a1ee202fc7b700561f5202bc03705be0b9402b805f0fc600a43e5839300d20aa22c3c149039216160cc8736872716bc4fe803107060ca4034c337023a047c347405f85be0b94018811b023a047c1c1805f072600a401687b90e8a070c166806905490e4e16f82e50f6e00ac3ea874503861dcc08d811d023e01a62d985af0af227f41948337015603940eb8223038d)) (q (ReplayFast.packedGroup 6 0x1b82160c35b05810f5607a80a887a7090403382fb05bd0ef61808240877304740908050876f15742c043b193fe0c9a1d7c2c90b310eb62de82ae85d30b242f3424185d209021d5c1670bbd0ea651a824f07d50e1600b81f10ed2056a1b7c5b3054d0db608f811d014d02ce09580b30afd09de13b849686cb160c2bc8364847b08f419443678b0216541b2c365025504b60ec8367055216cc2c18579025a02ec4f5436785ca0b841c183290ba216fc239873086cb057c33c81c4869f0cf41a342cf80320b3c1a882c086830d1c1be80a6867b0efc1e382e0864b0d3c1a0833086230c441924315801602b2189c39906650ac615882f90b9504461198110862311142df42b7856e0bd62c0858b05db05842e6814505c7061c39742b794f20a6e16482a680d70e6415b806b146909f611881d284f70d7c132c0190581098e11a850684bf098c12f82a884c711ac233812d093a15d42bf42618b0a052212fc5b30b5e160c2ba8315025909760c1825b853a08da12cc2c902c21662123c2c9048b14fc153424383261d72120c2eb00cd08fe1d2801c847b0e0c17282e084770a84368423988660a6a105c19f0e91082623484fc840f1d6451f420383361d1a01dc431007506e600985f8835b122c19a41ab891628f20a6c2770a21036e00b80da819b09b4066414b86f614c2043c019010d045e21d82f4822b005c2f141118916074a080c33b0caa0d342db40ff859a0a9a079c41305ed038612983c908bd037e1d584010751036e21c81ff02b9034e24281f903a1033627d83e7092d023e20482850862144203cc5050a0612041f8406389060d6419a403f8836104415082ec807710ac277845a803b046c08e80e90ffa046c08f8409050a0074031851109a2134c062401d851a104400e8513019a104414685130475007603c811d007e00ec07081210236037c31f801d0d520c4c0d6852f023e19ec088848f01a61ab41d7823f0a1a182c2ea836906ca0dbc35186a50d56129412d869d011e081c1fe40d3823a00fc01d80e10236037c30c828d0822117c23e80d3095210a2069c03f0076038406f811d0236186408f849f015501e601f803b01c2047408d80df0c32047c204828d08220a141e983d50d4a023c2888497099e134421485050a26129c25480aa803b00fc01d80e101be046c08e81210c7e047c33d801d003e1a8200ec11b023a048431f811f0cf608e400e869a8077048408d841b052e01e4325803b062611dc382403b8076018e146841108e2033201dc03f0bca00ec315836f041e034c08d811d00f21a7c1d8840902220a3420d8411052e0a1403185d50bfa11dc2888705097213a4247851308c615f2031c03f007618ac08d811d00f21a7c1d885e507a60e14380836f02361884204828d08220a1428884970972134426785050852144c24784a707d20cf437f403b81a6046c03c803f023a03cc01d806307a60f54380825b011d034e08d80790c420474146841b08220a5c29785290a561c14047870908f206e4289403b823601e408e869f007e179420b829306d20d941b686ff0e021bec12d808f01b6193c01d80d309ea13dc29884cd09421bbc379857d0486081c130811481a7046c090864b08ae034a01dc11b0242192c08e869f08361044017803b05ee1bf206dc41b052e036a079c11b0242192c20d829706260c4438286fb01b7114423c4063807e046c08e80790d3e0ec4090864b0bca044420d82970baa0ffc3058a2d00c61c1423c8451003e1bea031c03f0236047403c869f01ba0ec42f2828d08361044031848f0a2615f423686fd077200bc17b40d3803a1b8a031c11b0242192c08e869f051a104403187090a26128c3778241003e03ca03cc07908220a342388079019b140c4314079823a00fc06c841b052e01e423b86ca80f300fc06c811d00f21aec090864307ae1794204828d08220a14288849701a612e4240862b06de036c1d786cf0a26123c1f485f50a921ef203cc079007e0f5c06c85e5081204741468411052e0a14288849709721204069862b06de036c1d786cf0a26123c06683e9092217d402d810081b700fc2f2836f041e048408e80d90c860c4c29783d702220a3420885d50bfa13a424785130a09034e08d811f04b2096c06240cd823a186c1468411075e0eb436786c7093e144a03cc121023a00fc06c86430c36179408d826504c6097c04786bb0d8200740a586b0807f00fc20d829701a6047c01f8691019a1e241b7820f029a18bc08e86c9024219ac08d8703052604441468411052e036c1ef845f0a2611f407f8079048209143b1874d09520074399812f0aa6291c0bd40ff8c5e047c34881210cd6046c381811d04ca098c12f808f0eaa1d9c0dc801d0f6a1cca03cc1ad00f1036e0d6836f041e091c06d80ff00f1036e1de8313022d03360a6803f023e1a4408e86c9024219ac08d8703082e0a4c088828d0822036c066820b0406081c39987670ec6114c12c8787011e0c4c1f081ab0a2613cc10483df09721e0c1de836d0acd06ae08f8691023a1b2408d87030222123c25284a30f0a0f7c1db83690e3d053601f841b052e14bc069c4770f0d033601f811f0d22048433580cd003a1cca066c03f029a036c06980cc829b046c381811d04ca097c04782590ecd036e08e803f0d92046c381828d08220904123876306ce) (q (ReplayFast.packedGroup 6 0x2ce20d841700d20aac00382d1091e0a4c08d8297023e030406181ff099a02cc211842f005f05d423c84eb0012048408f811d051a106c208829700ba00bc17b8197007a1e44349878f0e6a110c0bb40b38236047c0df823f0182030c26b854f0236047c0df823f0182030c26b841b082e01a4155800705a2102408e84110746292c00284eb0b9a187431980d90ff1001e0df811b023e001c06081ff09de10c421580690556105c149841b052e0b4c22e856902e5001e218842b047e001c52540a9882e1024149811b050a047c1b08201002e030a034c2d70bea06fc08d811d023e02a414f801900d20304061843b0bc607ac1a480b3066e0c9c2e385790392088c072823f08fa127c13940b388760a7c2b481bf0812046c08e8297023e02ac0eb81c50b2a280c195838301ce08fc525847d085612a40ac814d09fd02a616b8569082e102408d811d023e202c1fc80a90156000c20381d701820d840f581ff0166058440c43f985ae15a440585f5066e15041b6800b080e1f0c1a482e707f1150619b8121023a075c0528541002e004440c87dd02c2199c09582e50b02014c2f587c28a83046c08f80c1018607ac1a485408beb20f42fa8019053e002416b85690526048408d828d052e0a1400586730e7a1f84041828505260a3414b8673101e048420d8411032e0bdc17381890cb90b5e0df841708220d1c08e811f0152003c16b423f881208fa2fac1bf00d10eb600083ac8bcb102408d811d0822007407283a289cf046c08f84e68bc7006c08d811f06be030a273c1f901811076273841c8bbf06642fb45dd8236047407345d58186146619680a88287102408d811d0822039c07282350741013620d841105760a3414b819702861464150841b08220aec172804d001200642ea8031030e145c174880a8bab0a840048031002e0ba440c45198836104415d81870baa0134172811b023a039c1508009002228d400c82f90a320be43038017103117660f4836c8a33181c40587f70a321f722eac41b08220aec1468297032d15a600781e706d901b6090811b00d913ae16682c9107d01b638684eb0cbe01b432644eb8242046c2b441ef83de13aa2e9c2210ba306d40bc414f884a053c0e841bb82b606c40ae40938376024a138c271018d1736311800887a30f4428945cb845a06122a1c5eb08e5111e2a189d913b60d340f684470ca914be2ae8a79004e14bc15345c983fe1e9a2e2c0a7015a0f2c07d43f7869a0fda2dbc1610e4604aa2d3c2330d89156e2ad830c8b3f08ac52b4599802e03021abc35706690ea619e83a8874f060409c81d1085a1ed216ec3c105ba0e9a06fc59901bd166e15d82de8b330e941e082de8b1b122c0e845878026055a048c01703ee055a039c053063201cc0484585884a0b841998335078e0ea61b883a887030e04259457f877e0d0c1d2457d86761eba2b7c33b0479098e13184448acf079c2e443cf849e0f3c17b405981ea01622aac43712a5154e1648161096108e600c82388a9f0a8452644cb885a132a2a4c00f0b4d0b3e21982ce84f710dc13d41db802e076a29fc2a113cd14c610d81e88a5f032c3d2452d853e279a295ca070bda03fa294c2cd02ce1db2292c16309e902c600680b08a4700b447643f180260fc2290c7390549129e00d84a68a370a843b2416d802610d40b64519805a145e4ef85cc8a1b10b4214412d867604b21b2c01b067607641b2846c8997001400384ca847b171c2d9823c852b0c0c14a446f802a11ba264c65503da1322285ca1f0bb90ec61a683b082db1d0c0d084ab03720604117816d0ea111861a681ed08c20ac2264c4610b790ec61d883270b82171c4ec85790cde075c0e084c887630d341d889f088ef0dc426f41bd88ba06f423b44cb886a132a171ca1f05c5098e13184b68a13061c238c4710305098613089f089fb09e428844fb8b4e1482235c33b08d508fe1428411051a08dc11f44f58e2204a2171c16305c5125e1f6849689e7075c2cd44d588f61352276c02b005a21da26ac4ef0965134e0c8859289a313bc26c44cf89de04fc25980e181c212ba0bfc049024a08b40bf44cb8b3e05ac09e87ab027513262c6814689871f2402044bd84da144225dc3cd05ed02c605881910771129e3a181a1040d087625a84ad043a12f2252c4c30965119e233842f085a26b2251c907085a24aa16bc11f08220a3408e8293082e0d1c16b44a1832211c43d4449d859a179a17fc30705fe019a248c39f05c101d60ec807484c71e041cf826288eb00ac43844738b16051a1e9c2e700521dc21dec3bd072a0e341e944718302088c2e943bd946a0ef4170423d847a0aa2237c3030c8a0afa236c5c70b6611ae31a82a688d3268c215899e88cf24fc2158942842f085c27b4465845e0612231c4210499118650f84ba88bf00a4461445785ce283a22ac02b00010f9e2178421073e159411a82e1031e0f9a229c58b0b2a161a228c02b1441112e4f981c4889305e409c4445873e28d21ffc1630b02162c171c12905c61c9a1fec39506190fee0c8856487f31c9415442b18b7a171c15843f783da12c21f8c743083e068425f81b90eb612aa03ac5830af201d21efc33b07bd0fae0d080da82b305640ae821302f50fa6232844a87cf149428243e18a7603fa1efca3505be0e0c172872087b706340c143d787ca) (ReplayFast.packedGroup 6 0xc5c1c58036824b0fd413c83eb0a21048619883d70669047e14482190b8904761b88360823718c42144107800a10a2003c0070985039e00383a881bb001c2c240d9800e156a06bc0070995035600384fa81a7001c0bf40b9800e0bfa054c007077901ae003806a8147001c1204095800e070a047c0070f3902260038124810f001c3a94085800e1de2033c0070ea1017e003826880bb001c15f4053800e081a020c007008101260038238807f001c143403d800e025201cc007010900de00380668063001c0244023820e1a5a010c16501cd007e166801d80520b9c2f34007803a001c0ed801f103a00dc3a287f30236047c1648819053e006406180fd06921efc0158038803f00dc00381db010e0b2440c401d82b200dc08d811f0062021c00c80c103d6008400e803f007a007c0118684807f048408e811f0c82007c33e401d8236047c00380190182021c14f81db0e8a10241498411052e05cc0bc8433085a28e41d2801d039a10a201ec031010e008408d811f000e006406081eb03b60a4c0908297004600f4324402381aa02a2010c037000e1d14204812102360474208811f0042008c31b863901b2035c31e873f0c7500c60038031007e1d04405403f859200da01ec74102e500c601b800703b60a4c08e8297023e048c0b08173007a00c401f801f0cfa0374346403f8062048408e864101ba196201ec1611442001c20b84090236047c2c0858b028e05140f581990302061c09381d701a616340514037800e1d14090811d007a1d0401b800b06da014c1dc81d7030e00fc07e801900221fdc40587dd005a125201bc00703b61d0401e8745006e016c02f805d0f862064405808302c201ea02ec0070e8a00dc02d805f0e82076c08d811f003203040f5805d0f7e1eec0b080a880f70094032c5590a71017601b80830236047c0038019018207ac0618349010e1d1402d805f0e82076c032805d103a00e65398383007205d202ec16100b9019608f811b000e00640618349010e203c5398383003a08cc409405d94da051a01bc03d000e1d1402e87f7006e1f5202ec00703b600f4090811b023e017400883bb018206640f580370f86175c40c403780220a7c01b405d800e1d0401e81db0e8a046c08f87dd00be1f643eb801902c20304026ca2103d611ca01cc233003900de004811b023e006406180870242106c208803707760acc02e86450bca05f41778038807b0564026811b023e00f40f580c506920abc1c985bc809b046c08f803d03d603040088003000e076c3ec80650aad00f600381db104601ec003811b023e00f41a484070186004402687e10a7a019619b800706da075c044404d807a0d2404785bd055a047c08d80c5080e0aac20b841b05a60be400381db05260a5c3a0836d02e6072c032818302c2203402682de811f047c08d8007018a101c50f80b8807b00f4003808f055e16f41c98158817305240cc80b90309056600387450ff900f608d811f00221f4401e407b80f60aac00381db0e8a105c20481210236047408f832306c2028c06181eb002205643f987d510060d3432a84b10b7a058450f87f1029214dc2fd805f0ae5056603d8159069a217a0acc11f0236001c20b82ab081201ec19183610186004405181eb03b60abc2dc85bd13fa04d450f8177091208cc51884c503320524414407b800e07e424281d5046605640ba85b50af6276c2de84e70022000c06981d70e8a05dc03d805f022501ee00387450242047429b83b90fe2061c03d417787261fb20bac00703b620b20acc007023607e408f86010189053617c82e50c0d001e003883482870d2453940e78a8e051205cc1cb06d9023e3a085530fad02263a082590fad01ee0b08126807b0044090811b0776177c03d4007800e021c01e884280cb048408d865700ca1b9201ec293000e021c047803d002e13ac0448031037e046c142811f01720d24062820109260cdc000836e8173001c043808f09d6022401883ac807b001c01e80890236047408f85d4807b001c05c80888073048408e803d0da619b401c874e811f001c044808f0173046c08f80030182101c19681eb0062047405581d7016728842d5408f8112001c08d811d023e175404480070236047408f808f002e001c0df8293050a0804249843109060a8c0df8293051a0d0c1b6850d03d1023e28c80c48113001c15181bf051a0a1400e85dd046e121c05c8143011202cc04784ff051a104407340b385260a3421485cf0165050e00385e906ba121c151840908220a1421a84290b9e144423140b9800e021c2758285051a06fc00e85dd046e121c19983370bd20d2415785b513ca02e2073c5270a2502e627582a6816710b42ec4089800e06fc149811b050a047c001840701820d74100406d82c2277c095406986760eba003c00705ad00be10780b909d1001e03482ab037e105c204811b023e01b4003811b023a039411a811b023a001c01780e7002202240348409082205341d0402f800e022423d80690556046c08f80c10186135c266802f0882050a017c48f082e0a4c20d8297084610bc21582d1005d02a63858112800f06fc03482ab082e102408d811f000e01b605480a2800f01a415584170812106c14b8285000e0b440598017002213ac18681a500da1f920a6c2ab0812106c14b8285061a069416f804d0301))))) (q (q (q (ReplayFast.packedGroup 6 0x2512225c43708dd106e20d803d119e107601683ae8837106c01e82a10df2250220dc03d082e0f44446803d0542106c00480191281106e29c8001059e156420d848112a9106e20d856f083a233c4aa827b08870b1400e441d919a119c1a3c165068d106e0838941086e255220bc02b005a21aa208c555127d092e164824a87f300ac24e43df886611ba1e8c03d03aa24e21d7c2c905d30ba439c85728097012c079403d866a00f205dca210b2a076405d89ea866b0b2412582f4863b0cec22b4311805600b443a421d875e125201ec03d07a20a8437c40f386460602036c33505ee1eb201ec3d107f202641c187ad05ca11bc2198437084a107c19a8303002a0bcc03683df01e600dc01e831d057a01f41a48311066e104410e83ed005622ea208c25309f2060a1fcc4ed07db288417a43d187a20d5c1fc43d187a20fb2204c16307fe0b8c53c85e107d31dcc16683e887a30f4403681d5081204b44bc44098542173c4d74407800215ba1e8c3d107f30bfc45143d183aa0d5c1e883ed93560fe447143d1886225e44d883b983da05841dc43c9805a0b3a1abc2a1039501b6036806b06ae101a179c30105e50e6601582ce86af10cc1ab87ad081227321abc2e5139a0d563b98a7907fd0bfe01583ec859f28841a040a9859e02a2031c3130ec2121c1cc806306aa0bfa036c2a107a2173c03589a908de273c47a802d03aa262c0ec806c85ff0bfc1e4850506ae13fa1e8c3d1080e11bc035840987f223d2203c06b13510fe601681ba87a301ac4e641bb94420ffa0dcc1bb07a102ee05d849480cf12fc0d081b90956019c0c0436783b228841b343f58b6611aa1f7c00b0a5d0fb60c4851685db16d417685bc87af0a7c37c43d182f60ccc060c0c10eee031a1e6c4390b910f1e1a685a087830d3416585350a8907d60ef81f504f10ef614f89f6855f0a7c15743b98a1213d2080c2c902010ede2418363885a0d8a15cc42b08fe0ae207fc0ff0bda1062197c35b065d0ebe0eb804286ff07b42258148842f136410b84e285db15ec50f82ec821f0dfc061c10f0185098617e82608753122c08b42d980220b621d2c01505790e8e04188f485ff093417f85f08717002c29643598866173a17dc2df05c20bec196435786b20bfa19ac7ad0782026201fc487006e00fc1ab429985320d6c2128a68822f10ec198811706690e1e1cd80dc87030b9c152432d87220cb21bdc47d0a1e12ba1b8c02d10d90dbe0cd82250061045e00d811686db14242924361810e08ac2554257869a0ac2102c2c9026507be24d8257040a07ba0d9c57b13b20bb202cc18100a206cc005805880ff004403f425384a606ba10ac421042a086c0e84347859a1db21a0c1ed08a509861828036835307b4130406580ca009a019c0330352022a199c21f0f9d095612a83d085c7160c17141bd837a1162196c387006d071625784b506f61baa05ac1c50ad6005405a4117877e1ec408b403b89de10ac218803b08ba0c7c16940938022024a05ac40501690a461a28380844f0b241134287831e0a1a042c2910109008e2028022862b101418a41178036045a06ac00f01a901460058050846711ec1194313890e0c4a16ec3e505b9084e21584d480cf084c033428f89060a3a0e2c37903890c9e1fa84fc81ab080c06a425189de11ec21584ad04a21352191c1b3053a069218ac41303fa0d82183c347015d0bfe1f684bc85e70e5451a42ef87ca0e3417d803685b7165c4f542d780320c5a168ca79140611aa118c4830669089e2af876a839f08c40e741938512064c113405181ea01420e1c5590af6279401380cb038503be0c18503079a158a021c56113ca010c15480ef142900f601e839505e50b060f3859304e6174c25942bf89be136c1368496856b0e6429342b3883e10942594241858e09042a2407380e60b7a157c01913ed0a5e1e5834683f7067c0fd4293858e19520eac48903a90a3e001828d886e0d6419a833114c20c5c1f283bf0f6200da143c18b0f1a00c20d8c1b105220a0c04340d7885a035c523428586f611da119c43109a10756119804183a601040ea427d87e60672108c2e70ed501061088041030907d60fa822b039d09e60078549027a04fc0da803084e7003c2b3427185960ad42ce426f876e0092132c01904ca030c134c0d105b5024e1dd809300fd099e16482cd122909661668258841b0b340b3812b041a113212cc1ed083909061a48675054d02f605e80ec81431abc1ce8235014203aa113c183030208b4113824083d30a2c14881e8849716ec53c8521055909261cf877a80e7000c03940e788420e6c07383348483066c018423f86ba0d6c4d2423986861aba073c4210736039c199407381ea01ca107c3150f3d081e015836a8403073c01c818281370924133809a83f30f94185406784ce019a002c2a3000a0d0405741dd8496076e1178030839b11fc14740b585a60c1c05a41cb802203f20e2c3c7063600da0e1c00302560a9c0eb87a4810b062c0428138837f11141cf823500f1024e18c809282ff00ac22f40d981ba093c1ad801906060c04197833d01b105de08180c082eb0b342d4417387de0d82087c271021d05662bb827d0462054c0ee8041830609bc020414787ca02d208bc43b022e0c5c1f28036824f00641604121886600642b8829906b6012416783e50242) (ReplayFast.packedGroup 6 0xd3451a8383021903be3c080ee82a7036c093819b0091053620b817f10f104761708a35049e1e4c186410d865617044ed83c6818f12ac15580c9045e043c1a6822303421d7c1f58013056215e40e481c703d6075c2c38087043e031c2cc810d02e60474205820e819306843af8181095603243c581f1046e00c408181b70e790326033843503421d7c0c084ab07d603242c38237036a0a040bd41318706284a08ac02b0b45001e2cf81f702b2054c0d18017039e10940034049822a10d402440ef876a03ba093c43903fe036c1e68017037104860378888822f09fc14581a50ebd01be014806e821f08f40df40c98a9a0c1406440f785a606f206ec445029a1242064c01102060ddc06440d986ba08c2037c08300de044a05fc4f706ea100c13b40bd82ca0f0205cc10301c902d60448184804f08d425b8565035e03dc28780268117022c056409d8a861984059408b852e029a031c43b06c9013619d80bc809307ec018403f8af2142a001c003002a0d6c024853d007e0c0c3d680b5057900fe1ad80490a7a000c00a829f009a01241ad853d035a00fc0018015036501261ad8003002a012418182950f5a0af421280b5066101260018015077a00fc024898700060054045803f138e0ee44a74049807e01244b2404d820604c2024c4a7000500fe001801501160a7c024806303aa0134012803f13ee25344a3894b04b224da01fc04d00060054045804900c60d6c243833103aa0cdc2f48389067e00fc05c82bd058a0c8403e8199054e16b44ec80ff029227040f6897e809b0a7c001801513ee018c1ad8487022e069c4b08003002a022c4b1804912ba0cc419b83ab1261003600685da80070abc04e848b009a0564001404d929202741ad83a909160484476895f137a058c0ac80bf123e285c016804c813b049c270810f1301000e27080d9084a03741c880030139049e2708003051e049c0fc8425070e03741c8809d86b602720fcc4e100060a3c06c8127938e0d6c0938425086610ec19889bd12be0cdc0f6852a813b0274198412786b60a7c16b8571061607e4132410f80d6000c1ad80d9084a0e1c06e83310722030c1be82fb065a0b7418d82bc81b3000c1ad82d7024e15c418080d90736043c196409d813a030a132c32f07e604c20e1c167059a070a129c39b0a4d018e189834300c504460ef811081e706440798536843b04f42e8813e839b078408c41b382561b820d3c35b0399058616b8264807b11ec01e4035805200d208fc21f023d036606c8298828f067c1b740b586f202d2042c28b010904ae1f181468117120c14640258246009201ec42d099d00ce21782c0804b102401780251379009e1938500804b0b3c01281b3090e0bd40958a7904a5009610e81b3007a00bc48f805b109a21240b082c905ea04ac2dd855d14f228842288795004e009414d82a5061e0f641b483b30066022c0d385ee840f061c0f141b3805e00f44d080491375020619b840e807b00f4040802f123e0fb401581b30446060c1338184836722ac10385910366163a103c1c703ae058416483ef05e9078e0ec82da807b0204017891f043a0bfc4d0838b087e00f444e40bd800211b2040c02f123e087400881d5017a25cc040898306760ada040c011017a25cc23e842b040e2614218810707da00ac44c824302c20b2417a85bb0aba14bc156802503c60be4040808900f901de0c482e700ed081e00880bd12e60d34095c2ed0b4102f614f843306b203f44c18899040e11544fe83f481431cb43288414807b10cc095803c80130a8c1ce8611014208d405e8008843b00bc10e891f059f12dc2b282678332061c2f74253869219d414d41a9943e15e40d4424988ca00c210ec02f0a460fb20ddc1eb03e607f4238818d006104ae0ec81610256160400c82d081d30a7c1ac4077843a14e2036c18905ce180a027c02d08e900f614f88a906b222b2017c06b005d00d604182cb02ca01ea017c035005e254201ac035009e01ac01a803d005e0cd448983df0f5a01b4490404f873e1244222804f037d00d6035802f007a00d40a08249124500d60df803d005e00d4035887f118a00a415080bb059e06ec492892707ba248201ac03d005e0754035890e805f00bc01a8491088a0e7c129804f846a12dc2b28077009e03a2129c14104931244175839f046a12dc02b83db034908f62488249009e159201ac357120a0d5c017833505421be448b402f837e0d5c48281bf006a0d5c017823d066a21f211ec3df0f5a2204036c2e506a900be19a803506ae0e6403684b90896094c48a82e307fe04b40b185e1047a15741338339004e00bc226406d86ae00d41cc836d006a02641c187ad002a0c0c0c483d102c604a42c08a0306560d2415e831b00d90f461ab892886db094c48a891b03da0db21ccc2a107be094c096891907ba0ee448d4035866a00d2129c1d5121900d612981bf06ae220c48b82a10732058409688cb05ea0d642ae8a791442231c3b982cd006a00921ccc2a1005204b40dd892906b224b2129c357073206fe1cf8235096e15940768253020a06fa1ccc1d512210d5e1cc835708350e661cc803d111a084601580010b6608421ccc41b07a200f41cc844b12810e6601e839908de1eb41ef82e508a622441fc841088a71eb417283df007a0b3c015888b0f360d021ccc8870732)) (q (ReplayFast.packedGroup 6 0x9e0138997004e01b40878980804f009c036803b004e23fa01dc10f11d9009e034802700da08e412989c8804f009c4e48053075e00a403188be804f014c034806d021e009c01d842b0aca061c03a4027821e009c01dc0290aca12dc0c3819b007626f44558243009100ee138859d02ce0b2c030826e804f043c1b589fd1442160423e82ab0aca08d40c384950252075c0af8075086a041c4dd80a1052200ec0134075810e26f2034c07900d201d4036800911e501e605580bb0052076403680751156097c0c98078815701a403a806d0012272a034c05300ea27144dd814100d101e619b80aa80eb01b4029817300f223ec03a856f11e901e60648079025a274a034c2c903b201a4102833b020215f40b385b30b5e0d2c2bc857513d607bc2e140c980c6011445d40c78592007203cc06d00af06fc24882eb088a0e7c121823500ae144c03c406f805221ea036c06d122201bc03688da80df01b40378980815f14ec099407b931604344ca406f883a014a036c01700a601b448f83af119200a43d9888280db01b4291806d0f6613b2036c06d015e23b2036c0af00a602ec03d82a3138a01b4037407b817627144dd83930b6616f414d83c7066e271c03d8126815f0ebc02940ab80160f54298872c80f709440a94063802e1eca029c05300c626ca029c06311fe018c02989c880df26f4166816701fa22ac02ec02900f5014e0318053033210ec00d805d05f201bc2d288be810700a40c4808680f7020c03d407d873e12441e780ea80c7018c03e80ab12ea01ac4b940ab92e624d446b810f121a00b4055851b12ee0b340b3807b0a72020c44b800b03860dca055c02d080e25ea03ec0631302236c087807c814b0e4c2b7407d85e6014c13a843b0036017417c80530336067c0cc807d04860e14018407d80de226a03bc029005a21f2031c06300ee233449d82a100d6043c49e8903002e03f444383930b6615bc4a1851b127e0b341c04077919e252400d843b0006043c179805300ba0dcc13a819905f2002c0a6812100360dcc005843b00ba0be4029819900de00042b780a5111d01b621a82b880cf00b405d406380ce01b403b807d00c60a7c00d80fd11560bcc029810f04ea029445d407d853e006c07e88a710e60bcc029810f04ea21fc016807d014a22d203bc07713420a84087812d02a221bc43e88a50726146c2d985e11142059c1f44077913e002c00b8373133901b6033807700da0bcc029810f04ea02ac05780a511f502be03188f4815710ec00d805d05f2014c0cc806e814b146c029819b033e10ec00d805d070a058401883510452143c177807880db0294474806311de03a403688ea814b014c0cc806f05f2110c299407d803610ec1b3407780ee10d4052802900f901de03b88df11ba04b4472851b014b2384036c2cd02ce01b203bc02900ee02ec01489af0a3601f6089854b0a5226aa03bc029002e0d9c08989a30a9611f42948469020e01da033c06700060a8c03581511139019e001806b11ba01160c482e70e25004e0338013008a000c05589810956068411182070301004e00989c5008b019c03580da802702bc06480a500ce000c1518013134205b40d081810ebe16c40c3804500fa0be413889bc815f03240528067000602ae0bd893a814b0ad4033c4a700cd021e4ef859c80cf068406f8a31015e16c405280c70302061c3af816d0026011439e807d024a0be405581a10302061c255822303c626ec4e781a1015e019c2128181030e12ac11783eb07e205b400982fd029e13e41c6826102aa021c0ab81eb09e60712055c98904e225d2052c0df034202bc0c081870ebe0fac0b680130b62011403e82f9014a045405589a4822b02944d081a10ebe02bc0c085b1008a004c03e82f9030e05ec138834d015e16c406f81a1096e247c00981810ebe011403e82f9015e05b40e58115116d02961f580a51362004c0d080df03021d7c05785b1008a01f417c818707d605b4055c17b04e22752052c0130342037c0c0875f015e16c4022807d05fa05b439e812500ce109409880a5029e0e3413089ab01be068425b8a31070625040578181030e1d7c0e580d1032e0f140f480ab066e0ca439585be814b04c400981a101be06043af80af0b62011403e82fd0e7a0494255822f00ce10941f583f102da053c1c684f904c225044d58155010e055c0e281d7014a12b4272820c82ab07c42788587043212ba098c0130342037c0c0875f015e16c4022807d05fa0be439e812500ce1094098814f85c213fc26084ba82570d3426240df8122032606f80c8818f031c49e40df802602bc07e8154815f109c0334005815e0efc002402387ca008a048c1a103ee024425f814f04320d82064c1a100260614033875f0191005600a8303013204ac06f417b82f625220aac10302a905ee063806b12ad05ce155815880e301c4028415582aa1cf40b1c319041105661cd819d0e52093c186840104fa1b7a06dc01309560684033875f070e032621a823705020a0c0bd820a818f252406381d512ad031e063895512ae00bc0878933120a0fac467802d002e036c1e681ff0182057c065806585920192063c9510192043c48280c7119e04361c98256818f24e44a88461018e24ca064c10d05f224e44a8846112660d34155801701920dcc46785a30052002c446410d92a2) (ReplayFast.packedGroup 6 0x1540c887a9090e000c23881ed047e2694192802080ab007c0028009002e10b4001899f113a247c17383f8802f2604002801f0546003c00b84a103da01544f088ec80ab107c217842d0f5201540c88181033200240834055890e2704192835d004303640668216802f0014004891f090e0a8c007802100d2005c4f08870802f121c0048017123d008600f80050012247c21682111151007e002800300aa25cc02a80050006007c01088dd000a0024058800300ee267c44e81130a960d1a02ac981000a00240588487123e007c010805510e201a44754055800a002448f84870093005c4de401f800a002448f80b10546003c06f8799009e012447881ed003d01264e381ed013a22aa010c2a3016d00162d38021000a262a010c5a7004100ee000856f13250086157800f00aa0b0c02a800500420f9c216842f11b6263c4888993005a0cec1f04021801e01540a080b100b6008400280550162016c4bc80eb11b600ec024405b801e01541b9805f031602c4150800500de1e640ee828701d606140cc805b08fa09cc0f385150a0e057c2278383028a12cc040858a80b7016c44b897b063a243202dc8db00f6244202ac005130101264c78993058e02ba020c165059a14ba00fc42d001e02cc510853903ae162c08c813f02be061c33b8063115d00161578004803b00643614005800a00744d44005803a00140078141003e134c13980411341007e0078141003e02c40c88423030215944f08199009212840f581ed00b6015406d89b480b7036c4d14049935a267c48a80a511c1007e007804313420b0c451801f11c5010e4d6899f11420cec16183d311c100860208272803b0084139815f09a600740214021803a003c0a080210162108c4f084a103d607b44dd805513a10086010801d02ca010e0078042808306c40bc8041023d010e4dd88b305860b9c1d182268043007400289cc803b0014010801c808308d403e403f8022028a010c14108fa00cc19b800f03ce01042c9818b04e6134c2178043007e003c02482f1004202d2024c9c111720f4c02d403f84c600fa021c14108fa09cc2c9818b030e10bc2a481e709a6003c05582f10086012405ac2c711da22ac4f082e7084e0b5408d4049858e0122021c8a905ce010c014802b11d6247c4f082350c4e18b405a81c103e618a2021c0430a7102ae16180eb007f047c0bc40398846278200ec005017a003c01c803f003a271c16180c7120100760078039007e008400e8191030206640868418803b0b1c00e80c71181008605081910aca060448f81990041028616380c902ca0fda01cc00f0072016c05584230141016e161846111f100e6091803901620644250856503da128c4eb80a5138100e602d810108c2275c01c88b8817b0014079800f028202f421189e101ee090c0c881bb0aca06040cc8055020e23bc06dc33b01fd01560c881810aca0a7400780db00a9041e48f8021805a008207bc00f01e602f421189e101ed02f6240800f028202c405e80b101ef03dc47680c711f503de01a88bb018e22aa05ec011017a04f410e80a3843e07cc05140f3801e03cc21189e101ee06442b282c9020e23dc20e8928820f26fc475891f005a02ba080c9bf115200e447540f7801e108c4f082c901d20f9c1d78311125103ce00780b105aa03cc16189e111520bc416482e70c6103ce16480e911ee0ebc01488b681d322a400e88ea814705dc08f405584760c8c07981a500aa0214051809706a60312063c33b058e0912055c9bf01d22702020c42f020100fe14980410b7a108401f4005885a1524058806f000a11f42c9827303ce062c0ee815f04f202d405589a10f1a061422085070332113c1598383028a0cdc2c58a030652237c1e9889e815701bc0028593031607740f3827302be03dc00780ab030a06640868144815711f421689c70cee162409a8107137500162168549016201bc06f80ab006208bc00280c7134206140cc80eb136207b445181490b16287c4d481098ade17ac22888ca818f01bc2168549015600c4002822f01be04240c28199018e07b40868148818f10b405888fd018e22f2086c24b0b150426037842d0a9202ac0188005001e10b44e389bb007e16f41e34005845e003c24087990a3e141c1e1850104aa0012083c1ed07620d3419b84a4820307b41d8834d007e0cdc2f984a481ef09cc0b781e700de10b423e8431042613bc1a2837b0062147c11984db062a03da075c39f09221114127830d07e6100436f40e986760ec206fc54900de02ac044824881b7120420083950a3a093205ec1e1017903264e08035115d03064bf8899006a236205ec0bd027606c40bc40bd83160a1c0ee83c281770d2406240ab831605bc34c4079821201e2050c9e111d5021e4be899b1322266405e898c80f30e5c11680ec80eb06140c5822d0061005600180148017002c1ea40278246009a009c013000d01be0b881cc80d31154034406d800e24cc030c957005e2522029c02914e101060f68447052616442e085b900c227c201cc33b07a5005e1c98068800f014c003801703ee167c03684250082074403781810072055a036c1f7002e05740ad80c10666167c036406f83ee005c0a3821b018101b60a3820080d316cc2de824080a7014c013817a80c70b9c0214061826a088c0954049803a22aa01dc02d00dd))) (q (q (ReplayFast.packedGroup 6 0x4e01589a1004e00944af82031392057c0b4816b00261ea4455805d059626f2015c02512be009c4e4829f0006129c00d843b137623b4078851511562714014804c804f001c4af8025939200140128948804700044994021803e05a40c887a0803f080c04780138452076a003c0130122001a00cc04705b10006000801907d6009a00cc95912be000400f843708de000c14f812300320f744b88057004204b446a804501522252010c8d112d2019c48440198002007c091897105e6043c21b846f00320d7c13d831704d2030a00fc97112be256c091810f12160ebc00b802b1125000600081230026257a008c3df06061eb404c87a3070612641d240018246004c000897100d6259a000c0110246004c000895b002f25c4150823d1216072c1d7802d11a5000600881230026048c4b881bf1216256c449802b0002095c4b740118246004c4ac80030246004c4b383d70246004c4498123002600441ef87ad05ca25ac0c483088023048c0098011002e10cc00f4017825a0a8409180130852005c00fc96b0106234a00bc42b12d90046091801312e2048c009842508420a84525812d12d900360158370800b004400281ab03be1634151800f012a003400b400580220a8c00789e1004607841448021085a00441518005001e0504019801f006a23ca019c02100460784144842d0022000c1518005001e050400f8033006b039c02f4033934e0b2407480351161008e0028997000a23fc0028021028210b400882a3003e008c019842f0842107c01b803900aa04dc0f2803f030500de2168421002200141d7891f138601a44584033805200b444240238042001400880e7139100860028997006e00cc010876f0045008600289c9016200840a0800f043a00cc0088549000a09740c5828700621e2c01d8063007100ee1ae849302961372010c021006f001447f4033800a00cc0084021800a00440108033006e00e60088003000a26e41e4891c806f02c40028063139100ce00181591391008615183b6803f06443d480fd003e060412d80710075005e112809f0b890046008800513a50046157800f0022077c00b800d801a064421083a6802f00440ef8095001e005c21081d3045608942e28215010a00c200bc011012a008c0fa4011801e008401c80b10022008c2a48021000a09740c580168047003c0f0811f0279005e0448031021601d2008c021001e00440c88051002e108c4f68180802f064400780f5011a15243b780d28023003c01080390042001400b8549001e00440818075006e05f43ba40178a92003c0108017000a0504150803703c201bc09e843d02be087c21480ad014e123419b83450796098451a838301c606140cc8076804300140a08023085a00840198191003e0972019c023085a10bc00b80050066269c47980c101420402019c021004610b42178017000a00cc03c803c8043008401dc19100b100860028021134e00840118017085a00144c388f3059213240644021804200ec01ec023085a10bc00b800512fa00140078043137201041a0403b804610b42178017000a00ce0438461048e0cec46089d7006a2402010c00503c2079401081991392075c00b8005007a26c41bf897880471524002800f0066008c006813d027e17140af80cb0076269c02780648077003c2e280d100a60f1401d834f13f500ee1e289fb067a15fc20283e50b35008e0118005002e079c01980b100c626c402d890d11ae00b401d405b83520d0408488be8067016c0118141001e04fc09e81b500a600cc140821f034a029c071818480b700144e4800500b501e60f2813704b900fe04d803f046d013e027891e80ef0514207858a80a728d4170824f05761004186403f84da0dd200bc00f002e014c01c800f001a04f42a4803f023e09e4044818504d6024a01fc549001e04f4006803f006d014e00b81e103ca022402981370301014e0f0801703ca022400280530162061411b826b00eb01fc0b183ba80a707840f280378112008603a8180802f05040108017083e1084217842d001e014c042803680bf033c2e24055801e021401b82810512033c11b87a90b89014e0f980cf015a0a14045403782f204e40c78287006207f41ba4017804200140a0800d002e272447f88bf006e00a402a4033801e04f40af800d000a09e411688ff117e06140cc81450bd6162a010c021004700144e4402183c2079c0eb80050046107c210842d026e060c0c08223033200cc0f581490b16162453c89e9038e00844c94033817e0afa011c00f06e607940f081e7000a02c402f818b00621e2c011807911ce00cc03b80430002044c2b7854b068e2292019c0050066014c45f40798162018e002803c80b707840f2800f06e6017c0c580310f1602c4082822d11fe22fc07680e500520e0c04b81430189008e0f081e5001e0dcc02f818b006204bc05882a103ce00141b18023007a239c03b8055800215bc4db403d91fe00de45f8029075d00ce082822d01da03941c1809701760caa011c4310f1601e4082822d01da03941c78097018a0d4c263803708ba0c7c22d401783ce09cc2c9842f001e11ec01e8016804305d4099401f801e0a2c14481e5032a112200bc21d0066088407040118ada004405c80f900460e82002c00500d6001408880050006005c4b98017003e10b4217841f000a) (ReplayFast.packedGroup 3 0x2c0018005001200bc4d9400b804e002401282f5000a00bc005892f144200b447f80151365002e0028009005e274c013802505ea004447f80290282002408b802505ea29e415080fd00e60b9402582a900a20cdc0c6800b0e5a075c10d85b7006206642e54011800a0024017802505ea280c4d983030f5a14fc00c8010805317ac45f402780120cd4012c00500c1002601380251392257c00488ed00270fc4255822f01a900260198013001226ea009c013005200ac4d0802512be0eb41a683cd138d00a601389c9005a00a448f83fb1155002601589a1004a257c01389c9090e002406b8049123d00ce01582c91341)) (q (ReplayFast.packedGroup 2 0xb7c51a838d05ed000e000800700120a844fb800100060014004801b07fa0472001c001000e004c002400180120a8400080b7000600140ea80228003000c004800503aa0004005895b003a01b2005c0030012001406e82c912160ba400b800c800b0024002800705421542002c9710007002401282f50496) (q (ReplayFast.packedGroup 1 0xe7c2228491079a03ba001c0030002001c01080048007000400380050012007c0b4828900d6000c206841301f6003c0f08273060d000e00280090006) (ReplayFast.packedGroup 0 0x1200140008007003e05a400184b7046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18047 : (runProg 6 (evenMask 217) (s18047,get4 s18047 0) p18047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h53 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u55 := (R u54 (R u53 (R u49 Z2682 49) 53) 54)
  have u61 := (R u54 (R u53 (R u49 Z2686 49) 53) 54)
  have u37 := (R u54 (R u53 (R u49 Z2687 49) 53) 54)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s18047 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z6338,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,Z1408,(R u112 Z2472 112),Z3866⟩,⟨⟨Z353,Z6940,Z353,Z353⟩,(R u96 Z1644 96),(R u113 Z2930 113),Z4911⟩,⟨⟨(R Z749 u11 11),Z7170,(R Z749 u11 11),(R Z749 u11 11)⟩,Z2014,(R Z3153 u117 117),Z5262⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R (R Z7708 u37 37) u55 55) u119 119),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2287 112),Z3495,Z5707⟩⟩,⟨⟨⟨(R u4 Z160 4),Z6428,(R u4 Z160 4),(R u4 Z160 4)⟩,(R u96 Z1457 96),(R u113 Z2508 113),Z4212⟩,⟨⟨(R u74 Z503 74),Z7003,(R u74 Z503 74),(R u74 Z503 74)⟩,(R u113 (R u65 Z1704 65) 113),Z2984,Z5063⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7468,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2074 112),Z3260,Z5309⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z7772 u37 37) u55 55) u119 119),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2342,Z3615,Z5813⟩⟩,⟨⟨⟨(R Z270 u2 2),Z6580,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u32 Z1531 32),Z2645,Z4752⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z7034,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,Z1815,Z3018,Z5127⟩,⟨⟨Z936,(R (R Z7535 u55 55) u119 119),Z936,Z936⟩,(R u74 Z2166 74),Z3321,Z5404⟩,⟨⟨Z1255,(R Z7806 u37 37),Z1255,Z1255⟩,(R u112 Z2376 112),Z3699,Z6058⟩⟩,⟨⟨⟨Z304,(R (R Z6696 u55 55) u119 119),Z304,Z304⟩,(R u32 Z1579 32),Z2680,Z4820⟩,⟨⟨Z634,Z7139,Z634,Z634⟩,(R (R Z1922 u69 69) u117 117),Z3050,Z5189⟩,⟨⟨(R u4 Z992 4),(R Z7609 u37 37),(R u4 Z992 4),(R u4 Z992 4)⟩,Z2236,Z3372,Z5597⟩,⟨(R u74 Z1347 74),(R u48 Z2411 48),Z3800,Z6142⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z6358,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u32 Z1426 32),(R u112 Z2476 112),Z3877⟩,⟨⟨(R u4 Z372 4),Z6952,(R u4 Z372 4),(R u4 Z372 4)⟩,(R u96 Z1648 96),(R u113 Z2937 113),Z4927⟩,⟨⟨Z766,Z7416,Z766,Z766⟩,(R Z2024 u119 119),Z3158,Z5266⟩,⟨⟨(R u54 Z1114 54),Z7712,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2327,Z3503,Z5744⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6442,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u85 Z1501 85),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4480⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R Z7010 u37 37),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z2990,Z5069⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7475 u55 55) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u48 (R u32 Z3274 32) 48),Z5353⟩,⟨⟨(R u32 Z1215 32),(R (R Z7778 u55 55) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2346,Z3620,Z5849⟩⟩,⟨⟨⟨Z288,(R Z6601 u37 37),Z288,Z288⟩,(R u96 Z1546 96),(R (R Z2650 u50 50) u51 51),Z4768⟩,⟨⟨(R u75 (R Z564 u73 73) 75),(R (R Z7078 u55 55) u119 119),(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,(R u34 (R u4 Z1822 4) 34),Z3031,Z5143⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7542 u37 37) u55 55) u119 119),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z2189,Z3326,Z5417⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R (R Z7814 u37 37) u55 55) u61 61) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2386 112),Z3708,Z6076⟩⟩,⟨⟨⟨Z314,(R Z6712 u61 61),Z314,Z314⟩,(R u96 Z1600 96),(R u54 (R u53 Z2743 53) 54),Z4849⟩,⟨⟨(R Z668 u69 69),(R Z7145 u37 37),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1954,Z3075,Z5225⟩,⟨⟨Z1017,Z7615,Z1017,Z1017⟩,(R u48 Z2255 48),Z3395,Z5668⟩,⟨Z1355,(R u112 Z2431 112),Z3847,Z6158⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z6388 u55 55) u119 119),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u96 Z1440 96),(R u112 Z2480 112),Z3881⟩,⟨⟨(R Z404 u68 68),Z6957,(R Z404 u68 68),(R Z404 u68 68)⟩,(R u96 Z1652 96),Z2958,Z5007⟩,⟨⟨Z777,(R (R Z7440 u55 55) u119 119),Z777,Z777⟩,(R u48 Z2048 48),(R Z3208 u118 118),Z5274⟩,⟨⟨(R u85 Z1127 85),(R Z7722 u61 61),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2332,Z3555,Z5758⟩⟩,⟨⟨⟨Z249,Z6498,Z249,Z249⟩,(R u85 Z1509 85),(R u113 Z2603 113),Z4556⟩,⟨⟨(R u75 Z543 75),(R (R Z7015 u37 37) u61 61),(R u75 Z543 75),(R u75 Z543 75)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2995,Z5077⟩,⟨⟨Z921,(R Z7493 u37 37),Z921,Z921⟩,(R Z2133 u73 73),(R u112 (R u96 Z3300 96) 112),Z5362⟩,⟨⟨(R u96 Z1232 96),(R (R Z7792 u55 55) u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2352 48),Z3639,Z5870⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z6628 u37 37) u61 61),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1558 96),Z2671,Z4778⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z7100,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,(R Z1865 u98 98),Z3042,Z5147⟩,⟨⟨Z972,(R (R Z7548 u55 55) u119 119),Z972,Z972⟩,(R u75 Z2224 75),Z3333,Z5505⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7828 u55 55) u119 119),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u112 Z2390 112),Z3760,Z6092⟩⟩,⟨⟨⟨Z332,(R Z6893 u37 37),Z332,Z332⟩,(R u96 Z1604 96),(R u54 Z2750 54),Z4861⟩,⟨⟨Z695,(R Z7150 u37 37),Z695,Z695⟩,(R (R Z1973 u98 98) u118 118),Z3094,Z5242⟩,⟨⟨Z1030,(R (R (R Z7629 u55 55) u61 61) u119 119),Z1030,Z1030⟩,(R u112 Z2269 112),Z3452,Z5690⟩,⟨(R u75 Z1394 75),(R u112 Z2435 112),Z3855,Z6294⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z6414,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u96 Z1450 96),(R u112 Z2484 112),Z4124⟩,⟨⟨(R u74 Z498 74),(R Z6984 u37 37),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1656 96),(R (R Z2967 u50 50) u57 57),Z5056⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7458,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2065 112),(R Z3234 u61 61),Z5303⟩,⟨⟨Z1148,(R Z7731 u61 61),Z1148,Z1148⟩,Z2338,Z3564,Z5776⟩⟩,⟨⟨⟨Z261,(R Z6530 u61 61),Z261,Z261⟩,(R u32 Z1520 32),(R u113 Z2616 113),Z4734⟩,⟨⟨(R u75 Z547 75),Z7025,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1801,Z2999,Z5097⟩,⟨⟨(R Z930 u81 81),(R (R Z7518 u55 55) u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u34 Z2138 34),Z3317,Z5376⟩,⟨⟨(R u96 Z1242 96),(R Z7796 u61 61),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2362 48),Z3647,Z6042⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z6660 u55 55) u119 119),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1574 32),Z2675,Z4794⟩,⟨⟨Z622,(R Z7120 u37 37),Z622,Z622⟩,(R Z1869 u68 68),Z3046,Z5183⟩,⟨⟨(R Z985 u81 81),(R (R Z7584 u55 55) u119 119),(R Z985 u81 81),(R Z985 u81 81)⟩,Z2229,Z3351,Z5547⟩,⟨Z1316,(R u48 Z2406 48),Z3764,Z6118⟩⟩,⟨⟨⟨(R Z347 u69 69),Z6932,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1608 96),(R Z2892 u118 118),Z4902⟩,⟨⟨(R u74 Z704 74),Z7161,(R u74 Z704 74),(R u74 Z704 74)⟩,Z1977,Z3141,Z5257⟩,⟨⟨(R Z1040 u68 68),(R (R Z7701 u55 55) u119 119),(R Z1040 u68 68),(R Z1040 u68 68)⟩,(R u112 Z2279 112),Z3462,Z5702⟩,⟨(R u75 Z1402 75),(R u48 Z2461 48),Z3860,(R Z6318 u37 37)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6342,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1419 32),(R u112 Z2473 112),Z3868⟩,⟨⟨(R u4 Z354 4),(R (R Z6942 u55 55) u119 119),(R u4 Z354 4),(R u4 Z354 4)⟩,(R u96 Z1645 96),(R u113 Z2933 113),Z4916⟩,⟨⟨(R u75 Z761 75),Z7402,(R u75 Z761 75),(R u75 Z761 75)⟩,Z2016,(R Z3155 u117 117),Z5263⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7709 u37 37),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2295,Z3496,Z5712⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z6434 u55 55) u119 119),(R u4 Z161 4),(R u4 Z161 4)⟩,Z1466,(R u113 Z2509 113),Z4216⟩,⟨⟨(R u74 Z504 74),(R (R Z7005 u55 55) u119 119),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u113 (R u65 Z1705 65) 113),Z2985,Z5066⟩,⟨⟨Z883,(R (R Z7470 u55 55) u119 119),Z883,Z883⟩,Z2083,(R Z3261 u119 119),Z5330⟩,⟨⟨(R u85 Z1188 85),(R Z7773 u37 37),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2343,Z3616,Z5816⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z6586 u55 55) u119 119),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1532 32),Z2646,Z4757⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z7068,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,Z1817,(R (R Z3023 u51 51) u57 57),Z5132⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7536,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u74 Z2172 74),Z3323,Z5405⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7807 u37 37) u61 61),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2377 112),Z3703,Z6066⟩⟩,⟨⟨⟨Z308,(R (R (R Z6698 u55 55) u61 61) u119 119),Z308,Z308⟩,(R u32 Z1580 32),(R u54 (R u53 Z2736 53) 54),Z4828⟩,⟨⟨Z654,(R (R Z7141 u55 55) u119 119),Z654,Z654⟩,(R (R Z1923 u69 69) u117 117),Z3051,Z5197⟩,⟨⟨Z993,(R Z7610 u37 37),Z993,Z993⟩,(R u48 Z2248 48),Z3375,Z5603⟩,⟨(R u74 Z1349 74),(R u112 Z2428 112),Z3823,Z6146⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6366,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u32 Z1430 32),(R u112 Z2477 112),Z3878⟩,⟨⟨Z377,Z6953,Z377,Z377⟩,(R u96 Z1649 96),(R u113 Z2939 113),Z4932⟩,⟨⟨(R u75 Z767 75),(R (R Z7419 u55 55) u119 119),(R u75 Z767 75),(R u75 Z767 75)⟩,(R Z2027 u119 119),(R u54 Z3175 54),Z5267⟩,⟨⟨(R u85 Z1122 85),(R (R Z7714 u55 55) u119 119),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2328,Z3505,Z5745⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6444,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u85 Z1503 85),(R u113 Z2550 113),Z4512⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z7012 u37 37) u55 55) u119 119),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1765,Z2992,Z5070⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7477,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u48 (R u32 Z3280 32) 48),Z5357⟩,⟨⟨(R u32 Z1218 32),(R (R Z7783 u55 55) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2347,Z3632,Z5857⟩⟩,⟨⟨⟨Z289,(R Z6602 u37 37),Z289,Z289⟩,(R u96 Z1547 96),(R (R Z2651 u50 50) u51 51),Z4773⟩,⟨⟨Z565,Z7079,Z565,Z565⟩,(R u4 Z1828 4),Z3032,Z5144⟩,⟨⟨Z967,(R Z7543 u37 37),Z967,Z967⟩,Z2191,Z3327,Z5453⟩,⟨⟨Z1281,(R (R Z7816 u37 37) u61 61),Z1281,Z1281⟩,(R u112 Z2387 112),Z3756,Z6078⟩⟩,⟨⟨⟨Z316,Z6887,Z316,Z316⟩,(R u96 Z1601 96),(R u54 (R u53 Z2744 53) 54),Z4854⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7146 u37 37),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1959,Z3077,Z5229⟩,⟨⟨Z1019,(R (R Z7619 u55 55) u119 119),Z1019,Z1019⟩,(R u48 Z2259 48),Z3433,Z5669⟩,⟨Z1360,(R u112 Z2432 112),Z3848,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z6398 u61 61),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1444 96),(R u112 Z2481 112),Z3882⟩,⟨⟨(R Z405 u68 68),(R (R Z6967 u55 55) u119 119),(R Z405 u68 68),(R Z405 u68 68)⟩,(R u96 Z1653 96),Z2959,Z5012⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7454,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2050 48),(R Z3210 u118 118),Z5286⟩,⟨⟨(R u85 Z1129 85),(R (R Z7727 u55 55) u119 119),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2333,Z3559,Z5764⟩⟩,⟨⟨⟨Z250,(R Z6502 u37 37),Z250,Z250⟩,(R u85 Z1510 85),(R u113 Z2604 113),Z4572⟩,⟨⟨(R u75 Z544 75),(R (R Z7018 u55 55) u119 119),(R u75 Z544 75),(R u75 Z544 75)⟩,Z1796,Z2996,Z5078⟩,⟨⟨Z922,(R (R Z7497 u55 55) u119 119),Z922,Z922⟩,(R Z2134 u73 73),(R u112 (R u96 Z3306 96) 112),Z5368⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7793 u55 55) u61 61) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2359 48),Z3641,Z5871⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z6640 u55 55) u119 119),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1560 96),Z2672,Z4779⟩,⟨⟨Z618,(R (R Z7103 u55 55) u119 119),Z618,Z618⟩,(R (R Z1866 u68 68) u98 98),Z3043,Z5148⟩,⟨⟨Z980,Z7555,Z980,Z980⟩,(R u75 Z2225 75),Z3335,Z5508⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7829 u55 55) u61 61) u119 119),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u48 Z2402 48),Z3761,Z6094⟩⟩,⟨⟨⟨Z333,Z6894,Z333,Z333⟩,(R u96 Z1605 96),(R u54 Z2754 54),Z4865⟩,⟨⟨(R Z697 u10 10),(R (R Z7151 u37 37) u61 61),(R Z697 u10 10),(R Z697 u10 10)⟩,(R Z1974 u118 118),Z3101,Z5247⟩,⟨⟨(R Z1036 u68 68),(R Z7697 u37 37),(R Z1036 u68 68),(R Z1036 u68 68)⟩,(R u112 Z2273 112),Z3454,Z5692⟩,⟨(R u75 Z1396 75),(R u112 Z2436 112),Z3857,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z6416,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1451 96),(R u112 Z2485 112),Z4148⟩,⟨⟨(R u74 Z499 74),(R (R Z6988 u55 55) u119 119),(R u74 Z499 74),(R u74 Z499 74)⟩,(R u96 Z1657 96),(R (R Z2970 u50 50) u57 57),Z5057⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7459,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2067 112),(R (R Z3235 u55 55) u61 61),Z5304⟩,⟨⟨(R u85 Z1175 85),(R Z7732 u61 61),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2339,Z3579,Z5785⟩⟩,⟨⟨⟨Z262,(R Z6532 u61 61),Z262,Z262⟩,(R u32 Z1521 32),(R u113 Z2617 113),Z4740⟩,⟨⟨(R u75 Z548 75),(R (R Z7031 u55 55) u119 119),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1810,Z3005,Z5104⟩,⟨⟨(R Z932 u81 81),(R Z7531 u37 37),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u34 Z2144 34),Z3318,Z5381⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7799 u37 37) u55 55) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2363 48),Z3649,Z6046⟩⟩,⟨⟨⟨Z300,(R Z6670 u61 61),Z300,Z300⟩,(R u32 Z1575 32),Z2676,Z4803⟩,⟨⟨Z626,(R (R Z7124 u55 55) u119 119),Z626,Z626⟩,(R (R Z1870 u68 68) u98 98),Z3047,Z5184⟩,⟨⟨(R Z986 u81 81),(R (R Z7601 u55 55) u119 119),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u75 Z2230 75),Z3352,Z5548⟩,⟨(R Z1333 u10 10),(R u48 Z2407 48),Z3793,Z6126⟩⟩,⟨⟨⟨(R Z348 u69 69),Z6935,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u32 Z1628 32),(R u113 Z2921 113),Z4904⟩,⟨⟨Z721,(R (R Z7167 u55 55) u119 119),Z721,Z721⟩,Z2004,Z3147,Z5258⟩,⟨⟨(R Z1041 u68 68),Z7702,(R Z1041 u68 68),(R Z1041 u68 68)⟩,(R u112 Z2280 112),Z3488,Z5704⟩,⟨(R u75 Z1403 75),(R u48 Z2466 48),Z3861,Z6322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6346 u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1420 32),(R u112 Z2474 112),Z3874⟩,⟨⟨(R u4 Z359 4),(R Z6945 u61 61),(R u4 Z359 4),(R u4 Z359 4)⟩,(R u96 Z1646 96),(R u113 Z2934 113),Z4921⟩,⟨⟨(R u75 Z762 75),(R (R Z7407 u55 55) u119 119),(R u75 Z762 75),(R u75 Z762 75)⟩,Z2018,(R Z3156 u117 117),Z5264⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7710 u37 37),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2308,Z3498,Z5733⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),(R (R Z6436 u55 55) u119 119),(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,(R u85 Z1497 85),(R u113 Z2512 113),Z4236⟩,⟨⟨(R u74 Z505 74),Z7006,(R u74 Z505 74),(R u74 Z505 74)⟩,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z2988,Z5067⟩,⟨⟨Z894,Z7471,Z894,Z894⟩,(R (R Z2105 u9 9) u33 33),(R Z3262 u119 119),Z5336⟩,⟨⟨(R Z1199 u119 119),(R Z7774 u37 37),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2344,Z3618,Z5832⟩⟩,⟨⟨⟨Z285,(R (R Z6588 u55 55) u119 119),Z285,Z285⟩,(R u32 Z1533 32),Z2647,Z4758⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z7075,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1818,(R (R Z3025 u51 51) u57 57),Z5137⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7537,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u74 Z2178 74),Z3324,Z5414⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7812 u37 37) u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2378 112),Z3704,(R Z6070 u37 37)⟩⟩,⟨⟨⟨Z309,(R (R (R Z6700 u55 55) u61 61) u119 119),Z309,Z309⟩,(R u32 Z1582 32),(R u54 (R u53 Z2737 53) 54),Z4839⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7142,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1924,Z3052,Z5198⟩,⟨⟨(R u4 Z999 4),(R (R Z7611 u37 37) u61 61),(R u4 Z999 4),(R u4 Z999 4)⟩,(R u48 Z2249 48),Z3384,Z5649⟩,⟨(R u74 Z1350 74),(R u112 Z2429 112),Z3829,(R (R Z6154 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6370 u37 37),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1431 32),(R u112 Z2478 112),Z3879⟩,⟨⟨Z382,(R (R Z6955 u55 55) u119 119),Z382,Z382⟩,(R u96 Z1650 96),Z2942,Z4947⟩,⟨⟨(R u75 Z768 75),Z7435,(R u75 Z768 75),(R u75 Z768 75)⟩,(R Z2028 u119 119),(R Z3181 u61 61),Z5269⟩,⟨⟨(R u85 Z1124 85),(R Z7717 u61 61),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2329,Z3506,Z5746⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z6446 u61 61),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u85 Z1506 85),(R u113 Z2552 113),Z4520⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z7013 u37 37),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2993,Z5071⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7483 u55 55) u119 119),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2110,(R u48 (R u32 Z3283 32) 48),Z5359⟩,⟨⟨(R u32 Z1221 32),Z7784,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2349 48),Z3633,Z5859⟩⟩,⟨⟨⟨Z292,(R Z6603 u37 37),Z292,Z292⟩,(R u96 Z1549 96),(R (R Z2652 u50 50) u51 51),Z4774⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z7086,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,(R u34 (R u4 Z1834 4) 34),Z3035,Z5145⟩,⟨⟨Z969,(R Z7544 u37 37),Z969,Z969⟩,Z2203,Z3328,Z5459⟩,⟨⟨Z1293,(R (R Z7819 u55 55) u119 119),Z1293,Z1293⟩,(R u112 Z2388 112),Z3758,(R (R Z6086 u55 55) u119 119)⟩⟩,⟨⟨⟨Z320,Z6888,Z320,Z320⟩,(R u96 Z1602 96),(R u54 Z2748 54),Z4859⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z7148 u37 37) u55 55) u119 119),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R (R Z1971 u98 98) u118 118),Z3078,Z5230⟩,⟨⟨Z1024,(R (R Z7627 u55 55) u119 119),Z1024,Z1024⟩,(R u48 Z2260 48),Z3434,Z5671⟩,⟨Z1375,(R u112 Z2433 112),Z3852,(R Z6166 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z6406,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1445 96),(R u112 Z2482 112),Z3885⟩,⟨⟨(R u74 Z496 74),Z6968,(R u74 Z496 74),(R u74 Z496 74)⟩,(R u96 Z1654 96),Z2962,Z5016⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7455,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2058 112),Z3211,Z5293⟩,⟨⟨Z1138,(R (R Z7728 u55 55) u119 119),Z1138,Z1138⟩,Z2335,Z3560,Z5765⟩⟩,⟨⟨⟨Z251,(R (R Z6518 u55 55) u119 119),Z251,Z251⟩,(R u85 Z1512 85),(R u113 Z2605 113),Z4720⟩,⟨⟨(R u75 Z545 75),Z7019,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1797,Z2997,Z5083⟩,⟨⟨Z923,Z7513,Z923,Z923⟩,(R Z2135 u73 73),(R u112 (R u96 Z3309 96) 112),Z5373⟩,⟨⟨(R u96 Z1238 96),Z7794,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2360 48),Z3642,Z5872⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6650 u61 61),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1561 96),Z2673,Z4780⟩,⟨⟨Z620,Z7104,Z620,Z620⟩,(R (R Z1867 u68 68) u98 98),Z3044,Z5152⟩,⟨⟨Z981,(R (R Z7562 u55 55) u119 119),Z981,Z981⟩,Z2226,Z3337,Z5537⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7838 u55 55) u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2404 48),Z3762,Z6110⟩⟩,⟨⟨⟨Z345,Z6895,Z345,Z345⟩,(R u96 Z1606 96),(R Z2865 u55 55),Z4877⟩,⟨⟨(R u74 Z702 74),(R (R Z7154 u55 55) u119 119),(R u74 Z702 74),(R u74 Z702 74)⟩,(R (R Z1975 u98 98) u118 118),Z3103,Z5248⟩,⟨⟨Z1037,Z7698,Z1037,Z1037⟩,(R u112 Z2274 112),Z3456,Z5694⟩,⟨(R u75 Z1398 75),(R u112 Z2437 112),Z3858,Z6306⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z6422,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u96 Z1452 96),(R u112 Z2487 112),Z4152⟩,⟨⟨(R u74 Z500 74),(R Z7001 u37 37),(R u74 Z500 74),(R u74 Z500 74)⟩,(R u96 Z1658 96),(R (R Z2971 u50 50) u57 57),Z5060⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7460 u61 61),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2071 112),Z3249,Z5305⟩,⟨⟨(R u85 Z1177 85),(R Z7769 u37 37),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2340,Z3613,Z5787⟩⟩,⟨⟨⟨Z263,Z6574,Z263,Z263⟩,(R u32 Z1522 32),(R Z2626 u119 119),Z4746⟩,⟨⟨(R u75 Z556 75),(R (R Z7032 u55 55) u119 119),(R u75 Z556 75),(R u75 Z556 75)⟩,Z1813,Z3006,Z5105⟩,⟨⟨(R Z933 u81 81),Z7532,(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z2159 u10 10),Z3319,Z5393⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7804 u37 37) u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2364 48),Z3651,Z6048⟩⟩,⟨⟨⟨Z302,(R (R Z6692 u55 55) u119 119),Z302,Z302⟩,(R u32 Z1576 32),Z2678,Z4804⟩,⟨⟨Z627,(R Z7137 u37 37),Z627,Z627⟩,Z1899,Z3048,Z5185⟩,⟨⟨(R Z988 u81 81),(R Z7606 u37 37),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u75 Z2231 75),Z3357,Z5560⟩,⟨(R u74 Z1336 74),(R u48 Z2408 48),Z3794,Z6134⟩⟩,⟨⟨⟨(R Z349 u69 69),Z6937,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1642 32),(R u113 Z2924 113),Z4905⟩,⟨⟨Z739,(R (R Z7168 u55 55) u119 119),Z739,Z739⟩,Z2007,Z3150,Z5259⟩,⟨⟨(R u85 Z1070 85),(R Z7704 u61 61),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2281 112),Z3489,Z5705⟩,⟨(R u75 Z1405 75),(R u48 Z2467 48),Z3863,(R (R Z6334 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z6348 u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1425 32),(R u112 Z2475 112),Z3875⟩,⟨⟨(R u4 Z360 4),Z6950,(R u4 Z360 4),(R u4 Z360 4)⟩,(R u96 Z1647 96),(R u113 Z2936 113),Z4926⟩,⟨⟨Z765,Z7409,Z765,Z765⟩,Z2021,(R Z3157 u117 117),Z5265⟩,⟨⟨Z1095,(R (R Z7711 u37 37) u61 61),Z1095,Z1095⟩,Z2326,Z3500,Z5743⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z6440,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,(R u85 Z1500 85),(R u113 Z2513 113),Z4436⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R Z7009 u37 37),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z2989,Z5068⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z7472,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3264,Z5337⟩,⟨⟨(R u32 Z1209 32),(R (R Z7775 u37 37) u61 61),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2345,Z3619,Z5834⟩⟩,⟨⟨⟨Z286,(R Z6600 u61 61),Z286,Z286⟩,(R u32 Z1535 32),Z2648,Z4763⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z7076,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,(R u34 Z1821 34),Z3028,Z5141⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7540 u37 37),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z2183 u98 98),Z3325,Z5416⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7813 u37 37) u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2385 112),Z3706,Z6074⟩⟩,⟨⟨⟨Z310,Z6704,Z310,Z310⟩,(R u96 Z1599 96),(R u54 (R u53 Z2742 53) 54),Z4848⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z7144 u61 61),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u54 (R u34 Z1943 34) 54),Z3054,Z5203⟩,⟨⟨(R u4 Z1005 4),(R (R Z7614 u55 55) u119 119),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u48 Z2254 48),Z3394,Z5658⟩,⟨(R u74 Z1353 74),(R u112 Z2430 112),Z3842,(R (R Z6156 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6374,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1432 32),(R u112 Z2479 112),Z3880⟩,⟨⟨Z403,Z6956,Z403,Z403⟩,(R u96 Z1651 96),Z2946,Z5001⟩,⟨⟨Z774,Z7437,Z774,Z774⟩,(R u48 Z2039 48),Z3191,Z5272⟩,⟨⟨(R u85 Z1126 85),(R (R Z7719 u55 55) u119 119),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2330,Z3553,Z5757⟩⟩,⟨⟨⟨Z247,(R Z6448 u61 61),Z247,Z247⟩,(R u85 Z1507 85),(R u113 Z2557 113),Z4536⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z7014 u37 37),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2994,Z5072⟩,⟨⟨Z920,(R (R (R Z7485 u55 55) u61 61) u119 119),Z920,Z920⟩,(R Z2131 u73 73),(R u48 (R u32 Z3284 32) 48),Z5360⟩,⟨⟨(R u96 Z1229 96),(R (R Z7791 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2351 48),Z3637,Z5860⟩⟩,⟨⟨⟨Z293,(R (R (R Z6616 u37 37) u55 55) u119 119),Z293,Z293⟩,(R u96 Z1556 96),Z2663,Z4776⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R (R Z7091 u55 55) u119 119),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,Z1852,Z3037,Z5146⟩,⟨⟨Z971,(R (R Z7545 u37 37) u61 61),Z971,Z971⟩,(R u75 Z2219 75),Z3331,Z5464⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7827 u55 55) u119 119),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2389 112),Z3759,(R (R Z6088 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z6892,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u96 Z1603 96),(R u54 Z2749 54),Z4860⟩,⟨⟨Z671,(R Z7149 u37 37),Z671,Z671⟩,(R Z1972 u98 98),Z3080,Z5236⟩,⟨⟨Z1028,(R (R Z7628 u55 55) u119 119),Z1028,Z1028⟩,(R u48 Z2261 48),Z3437,Z5679⟩,⟨(R Z1385 u11 11),(R u112 Z2434 112),Z3854,(R Z6168 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z6408,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u96 Z1446 96),(R u112 Z2483 112),Z3886⟩,⟨⟨(R u74 Z497 74),Z6983,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1655 96),Z2965,Z5053⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7457 u55 55) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2061 112),(R (R Z3233 u55 55) u61 61),Z5298⟩,⟨⟨(R Z1147 u118 118),(R (R (R Z7729 u55 55) u61 61) u119 119),(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2336,Z3561,Z5775⟩⟩,⟨⟨⟨Z256,(R (R Z6520 u55 55) u119 119),Z256,Z256⟩,Z1515,(R u113 Z2615 113),Z4733⟩,⟨⟨(R u75 Z546 75),(R (R Z7023 u55 55) u119 119),(R u75 Z546 75),(R u75 Z546 75)⟩,Z1799,Z2998,Z5092⟩,⟨⟨Z927,(R Z7514 u37 37),Z927,Z927⟩,Z2136,(R u112 (R u96 Z3310 96) 112),Z5374⟩,⟨⟨(R u96 Z1241 96),(R Z7795 u61 61),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2361 48),Z3644,Z6030⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6652 u61 61),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1573 32),Z2674,Z4789⟩,⟨⟨Z621,Z7119,Z621,Z621⟩,(R (R Z1868 u68 68) u98 98),Z3045,Z5173⟩,⟨⟨(R Z983 u81 81),(R (R (R Z7563 u55 55) u61 61) u119 119),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u75 Z2228 75),Z3339,Z5543⟩,⟨⟨Z1307,Z7840,Z1307,Z1307⟩,(R u48 Z2405 48),Z3763,Z6114⟩⟩,⟨⟨⟨Z346,(R (R Z6897 u55 55) u119 119),Z346,Z346⟩,(R u96 Z1607 96),(R (R Z2890 u118 118) u119 119),Z4900⟩,⟨⟨(R u74 Z703 74),(R (R Z7159 u55 55) u119 119),(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R Z1976 u98 98) u118 118),Z3104,Z5253⟩,⟨⟨(R Z1039 u68 68),Z7699,(R Z1039 u68 68),(R Z1039 u68 68)⟩,(R u112 Z2275 112),Z3460,Z5695⟩,⟨(R u75 Z1400 75),(R u48 Z2457 48),Z3859,Z6314⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z6424,(R u4 Z159 4),(R u4 Z159 4)⟩,(R u96 Z1456 96),(R u113 Z2506 113),Z4172⟩,⟨⟨(R u74 Z501 74),Z7002,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u113 (R u65 Z1701 65) 113),Z2978,Z5062⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7464 u37 37) u55 55) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2073 112),Z3250,Z5306⟩,⟨⟨(R u85 Z1185 85),(R Z7770 u37 37),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2341,Z3614,Z5788⟩⟩,⟨⟨⟨Z267,Z6578,Z267,Z267⟩,(R u32 Z1523 32),Z2628,Z4751⟩,⟨⟨(R u75 Z557 75),(R (R (R Z7033 u55 55) u61 61) u119 119),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1814,Z3009,Z5122⟩,⟨⟨(R Z934 u81 81),Z7533,(R Z934 u81 81),(R Z934 u81 81)⟩,Z2165,Z3320,Z5394⟩,⟨⟨Z1254,(R Z7805 u37 37),Z1254,Z1254⟩,(R u112 Z2375 112),Z3697,Z6050⟩⟩,⟨⟨⟨Z303,(R (R Z6694 u55 55) u119 119),Z303,Z303⟩,(R u32 Z1578 32),Z2679,Z4816⟩,⟨⟨Z628,Z7138,Z628,Z628⟩,(R (R Z1920 u69 69) u117 117),Z3049,Z5186⟩,⟨⟨Z989,(R (R (R Z7608 u37 37) u55 55) u119 119),Z989,Z989⟩,(R u75 Z2235 75),Z3359,Z5581⟩,⟨(R u74 Z1341 74),(R u48 Z2410 48),Z3799,(R Z6138 u37 37)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z6939,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1643 96),(R u113 Z2927 113),Z4910⟩,⟨⟨Z740,(R (R (R Z7169 u55 55) u61 61) u119 119),Z740,Z740⟩,Z2010,(R Z3152 u117 117),Z5261⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7706 u37 37),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u112 Z2286 112),Z3493,Z5706⟩,⟨(R u75 Z1406 75),(R u48 Z2471 48),Z3864,(R (R Z6336 u55 55) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18047 ok18047)
