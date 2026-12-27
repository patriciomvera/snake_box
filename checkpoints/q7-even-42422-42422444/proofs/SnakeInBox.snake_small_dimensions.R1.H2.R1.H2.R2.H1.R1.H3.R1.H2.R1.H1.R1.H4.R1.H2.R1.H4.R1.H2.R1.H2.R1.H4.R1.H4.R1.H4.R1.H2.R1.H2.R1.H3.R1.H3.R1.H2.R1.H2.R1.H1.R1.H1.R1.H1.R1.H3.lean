import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41870 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3342663) (lf 9076897052742051069988) (lf 1335435)) (node (lf 3288670225) (lf 1144014371850010678) (lf 3288670225) (lf 3288670225)) (node (lf 100948774286038799349235726) (lf 9298077843139431333934) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011597586640) (lf 17248993398) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 114908697059465) (lf 3277175) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 1135026963804553306) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 9372026955618059157562) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528440295481) (lf 8560027915313891016712) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613844549646) (lf 963859940656201752) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564861) (lf 8043492068447412797464) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 9372063014101892137072) (lf 14832853197) (lf 14832853197)) (node (lf 139104664527069) (lf 16375513100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128105521160359) (lf 1135014319756378152) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 7600959370658021179432) (lf 128107668906181) (lf 128107668906181)) (node (lf 1597603) (lf 1261697) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 9224480000436622770190) (lf 3473689) (lf 3473689)))) (node (node (node (lf 109962438246537) (lf 3391829) (lf 9076689888258703278118) (lf 109962438246537)) (node (lf 64325524299813) (lf 927851485340483656) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 9150666020136072118318) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 1157554859894734918) (lf 2007157) (lf 2007157))) (node (node (lf 14228553884) (lf 3539325) (lf 14228553884) (lf 14228553884)) (node (lf 4094074925) (lf 6641512492847125954576) (lf 4094074925) (lf 4094074925)) (node (lf 5973385241) (lf 9371927884122838220872) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 135249057988616) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319071) (lf 927831143905607708) (lf 1319071) (lf 1319071)) (node (lf 1614019) (lf 6862963500321660567580) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 1157532865501102088) (lf 8523604055) (lf 8523604055)) (node (lf 140204578693311) (lf 1108015258624950284) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 19998818348) (lf 1135001675037114412) (lf 19998818348) (lf 19998818348)) (node (lf 129206509478091) (lf 9372026945722454507560) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880488) (lf 11007172644) (lf 136355549880488) (lf 136355549880488)) (node (lf 3227941) (lf 1125991176643493926) (lf 3227941) (lf 3227941)))) (node (node (node (lf 43432789811215) (lf 3162467) (lf 127556905664586) (lf 43432789811215)) (node (lf 1396180759832100919) (lf 1080976071694614604) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027399313) (lf 9372026952319524274228) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 1157562559026380908) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1253513) (lf 819744752043212816) (lf 1253513) (lf 1253513)) (node (lf 9298010295745849426076) (lf 8043555114444149587984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869899) (lf 9298239989218691383372) (lf 6241869899) (lf 6241869899)) (node (lf 67627683373115) (lf 909805195020582924) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 98967590576290) (lf 810737553727979550) (lf 98967590576290) (lf 98967590576290)) (node (lf 1468220762757857351) (lf 9298239962830412316700) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 141298384551948) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 91268994875406) (lf 3187075) (lf 3187075))) (node (node (lf 103365905588388) (lf 981891932828155950) (lf 103365905588388) (lf 103365905588388)) (node (lf 59929625469003) (lf 7600977387255553949740) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 11141390374) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 1098989370088521802) (lf 3326251) (lf 3326251)))) (node (node (node (lf 783713206245908618) (lf 3244399) (lf 9002920942854914785348) (lf 783713206245908618)) (node (lf 3825639449) (lf 981901277938794580) (lf 3825639449) (lf 3825639449)) (node (lf 7852433477) (lf 9372062982216054931510) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386258998) (lf 6124958618387998687240) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 837756402579759242) (lf 878287699444989976) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819292335) (lf 9372080975723843518480) (lf 12819292335) (lf 12819292335)) (node (lf 1126021967399051418) (lf 9371909876321398472788) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 9372076526007534436538) (lf 909817289648668684) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 57727112241189) (lf 878297596123529256) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 747686058359308302) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 7453367389375915655182) (lf 3244301) (lf 3244301))) (node (node (lf 97318524477583) (lf 1080962877555081268) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 7822230230848925761582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523472943) (lf 17248583748) (lf 8523472943) (lf 8523472943)) (node (lf 3375425) (lf 134151425392676) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 22541666230281) (lf 3162443) (lf 127554489745446) (lf 22541666230281)) (node (lf 11879702697) (lf 918836589504331834) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 8855364992568851546158) (lf 122609439695047) (lf 122609439695047)) (node (lf 9445818463007429755056) (lf 891820487016497220) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 936836693155233928) (lf 3473785) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001528610971) (lf 1135039060579942512) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068487) (lf 8855355999663247949896) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950943288) (lf 7231871349203642138632) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014032031887) (lf 1134996726496591896) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105535) (lf 9371765728147973521432) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 141300800765985) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1098986069003108364) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128105521160357) (lf 819749701120606252) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769540) (lf 9371864816135868874792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 141300398768196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 909817295017689124) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624270987) (lf 3408215) (lf 111063828348996) (lf 13624270987)) (node (lf 11363716799950966136868) (lf 963880282359513160) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 9372062977818008420398) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1157552661139882058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905055) (lf 3441023) (lf 14429905055) (lf 14429905055)) (node (lf 8389107757) (lf 6420169578360718196752) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 9372062992111659581512) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 8560172030501967134728) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1351843) (lf 963859940924637212) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 7822203199355556839452) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 1044909888998539272) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099733975230) (lf 10335928334) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3288703013) (lf 819750800632234030) (lf 3288703013) (lf 3288703013)) (node (lf 129206375243915) (lf 8855220876281263800364) (lf 129206375243915) (lf 129206375243915)) (node (lf 16846266603) (lf 882795695575695396) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 15570518120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1216014783430656015) (lf 3309923) (lf 137452510462026) (lf 1216014783430656015)) (node (lf 16577405111) (lf 1144026468625399884) (lf 16577405111) (lf 16577405111)) (node (lf 712789) (lf 9371846809433940754486) (lf 712789) (lf 712789)) (node (lf 1135041812513849524) (lf 639585914816921608) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14564139161) (lf 927831143100301328) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 9371729694952907980816) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 9372081008709192351820) (lf 67626341195851) (lf 67626341195851)) (node (lf 140204713140459) (lf 1107963581577674764) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 161631296618535) (lf 900809546275553310) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393167559) (lf 9297915704756752678942) (lf 118211393167559) (lf 118211393167559)) (node (lf 778273) (lf 107762944606220) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 8560036925811680657422) (lf 3350935) (lf 3350935))) (node (node (lf 129754989961380) (lf 1135002774548742190) (lf 129754989961380) (lf 129754989961380)) (node (lf 51132458639373) (lf 9298086849239174463532) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 1157533967026012198) (lf 139104396091597) (lf 139104396091597)) (node (lf 3391797) (lf 1126034057596977268) (lf 3391797) (lf 3391797)))) (node (node (node (lf 927837191354310794) (lf 3375473) (lf 8560199086184591867974) (lf 927837191354310794)) (node (lf 8120639513) (lf 1135023665269669972) (lf 8120639513) (lf 8120639513)) (node (lf 16443449557) (lf 9371846811632964010042) (lf 16443449557) (lf 16443449557)) (node (lf 135805995245751) (lf 7453124191697502322696) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 981886983952621706) (lf 774708756306296856) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 17114325167) (lf 6862891440528599253016) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 1125990074983677964) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 26940786647049) (lf 900812295390167080) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485861384) (lf 7822203205952626606120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1777873) (lf 1157532865903755278) (lf 1777873) (lf 1777873)) (node (lf 3211535) (lf 7453376396575170412558) (lf 3211535) (lf 3211535))) (node (node (lf 96768768655502) (lf 900819991971561526) (lf 96768768655502) (lf 96768768655502)) (node (lf 1062970472097464516) (lf 7896026214343152943150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 201219084238894) (lf 17248600134) (lf 201219084238894) (lf 201219084238894)) (node (lf 3506497) (lf 7453367401470543560740) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1188989886728896521) (lf 3293515) (lf 137450094542886) (lf 1188989886728896521)) (node (lf 11879686289) (lf 981886984287633466) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 9150539919346505515054) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958579) (lf 1157554859760517188) (lf 958579) (lf 958579))) (node (node (lf 12147990681) (lf 3219847) (lf 12147990681) (lf 12147990681)) (node (lf 1126004373065261210) (lf 1144050655733727352) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1108007568621101254) (lf 8855365006862502707272) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 136905775554793) (lf 8707610875103090622472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966579343) (lf 774708756574732316) (lf 14966579343) (lf 14966579343)) (node (lf 2105533) (lf 8855419023669752184856) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 141303753916449) (lf 16980353181) (lf 16980353181)) (node (lf 69827243728959) (lf 1062958370958917644) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 6789194545579406164104) (lf 918828892922937388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 9298086847040151207976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098088) (lf 141302814687336) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359007) (lf 1107975678622351396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 135253084520516) (lf 42333143965709)) (node (lf 12685058213) (lf 1117002669690388552) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 7896107282434980642868) (lf 14027448525) (lf 14027448525)) (node (lf 13724936103172250681396) (lf 1126010965704917025) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14362787992) (lf 878285499884830736) (lf 14362787992) (lf 14362787992)) (node (lf 12685107357) (lf 6641539514444890226704) (lf 12685107357) (lf 12685107357)) (node (lf 14564368585) (lf 9298113888429124780108) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979483) (lf 8707773004689676255240) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 160531650773029) (lf 1080953531236483100) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 9297996768450533867548) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070879) (lf 1157560353292206088) (lf 14967070879) (lf 14967070879)) (node (lf 1056895) (lf 1107970180258906126) (lf 1056895) (lf 1056895))) (node (node (lf 7315234853) (lf 918829992434565166) (lf 7315234853) (lf 7315234853)) (node (lf 8634058123378647646346) (lf 7822230229749414133804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 1157536165915082788) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 16778477690) (lf 3424553) (lf 3424553)))) (node (node (node (lf 113809185431691) (lf 3228009) (lf 137454523727976) (lf 113809185431691)) (node (lf 16577388711) (lf 981897979403911246) (lf 16577388711) (lf 16577388711)) (node (lf 7718264919) (lf 9150512902146787754038) (lf 7718264919) (lf 7718264919)) (node (lf 66528440377431) (lf 9126903816) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 120407194837147) (lf 963877532305375248) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341879) (lf 7527172381168909221904) (lf 8523341879) (lf 8523341879)) (node (lf 121510733373595) (lf 9371909873022863589454) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 1261580) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 819750800968704162) (lf 963859941058854942) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 117661570228418) (lf 9298077834343338311710) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 141300800765964) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 108861181181966) (lf 3514795) (lf 3514795))) (node (node (lf 401455) (lf 837768497676632116) (lf 401455) (lf 401455)) (node (lf 100344827939109294114897932) (lf 8855419034664868462636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416012) (lf 1157552658723962918) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3506487) (lf 7305658340891777351716) (lf 3506487) (lf 3506487)))) (node (node (node (lf 44531361898509) (lf 3482023) (lf 9224434995226674561094) (lf 44531361898509)) (node (lf 16711622839) (lf 1080981571400237142) (lf 16711622839) (lf 16711622839)) (node (lf 16443416773) (lf 8043708259921224646714) (lf 16443416773) (lf 16443416773)) (node (lf 1117028513516011702) (lf 9224011622776840503304) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12684861595) (lf 810737553325326360) (lf 12684861595) (lf 12684861595)) (node (lf 516153) (lf 7895909108658213191704) (lf 516153) (lf 516153)) (node (lf 6241869853) (lf 9372081014206750490710) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792889672658288700) (lf 1044926379994693644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678582280) (lf 927848736896958504) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 110514274869385) (lf 9297942731852075089960) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 1157536164438687758) (lf 1712289) (lf 1712289)) (node (lf 3408145) (lf 9224263827654508593166) (lf 3408145) (lf 3408145))) (node (node (lf 1450033) (lf 927848737836482614) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 9297996778346138517550) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 17248632906) (lf 7584161873) (lf 7584161873)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 110512261177481) (lf 3490125) (lf 9002893904764476096550) (lf 110512261177481)) (node (lf 16174686353) (lf 1135009371618508858) (lf 16174686353) (lf 16174686353)) (node (lf 999912930287337614) (lf 9298122879135705120814) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 909835981346619425) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080873624) (lf 3416479) (lf 12080873624) (lf 12080873624)) (node (lf 4094124085) (lf 5756068777307456864272) (lf 4094124085) (lf 4094124085)) (node (lf 8120901719) (lf 9371900862525073948744) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456441) (lf 111059801817096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270367) (lf 819744752848519196) (lf 270367) (lf 270367)) (node (lf 1450145) (lf 6346391615862070296604) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 738665108095639560) (lf 6376087631) (lf 6376087631)) (node (lf 8523800639) (lf 1062960569982205964) (lf 8523800639) (lf 8523800639))) (node (node (lf 8560118009301034123400) (lf 963877534184423468) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 181424653697099) (lf 8855419032465845207080) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905372803241) (lf 141303754211446) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490079) (lf 891803996019802150) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1207006484530069517) (lf 3473761) (lf 129755660517446) (lf 1207006484530069517)) (node (lf 1098981675520925860) (lf 927853684363739212) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 9371873829932193398836) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 1157560359734657128) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1261056276323049480) (lf 774708755769425936) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 16980091061) (lf 9297870661063897497616) (lf 16980091061) (lf 16980091061)) (node (lf 14564270233) (lf 9150566957436944203852) (lf 14564270233) (lf 14564270233)) (node (lf 68727731871803) (lf 738668406630367244) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 1144021518205829148) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561655931074) (lf 9298086840443081441308) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114587343) (lf 90162369667084) (lf 17114587343) (lf 17114587343)) (node (lf 2105599) (lf 7453223274187839537166) (lf 2105599) (lf 2105599))) (node (node (lf 59926403915789) (lf 954870335063883822) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 9371783753541599313964) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639378441600868428) (lf 1157559255659610148) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162411) (lf 1062957274534608964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 96217938911371) (lf 3244397) (lf 135256305746036) (lf 96217938911371)) (node (lf 3825655849) (lf 1135020366734786638) (lf 3825655849) (lf 3825655849)) (node (lf 1522279352254513236) (lf 8855401025763917086774) (lf 1522279352254513236) (lf 1522279352254513236)) (node (lf 69826975031351) (lf 1044909887320064008) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102815008776331) (lf 1134996725959720976) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 9371873810140984098832) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 9298239990318203011150) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372081034555501134010) (lf 129752707727372) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1384489) (lf 1134996726899245086) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 8855419026968287068190) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 141303753916428) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 134149948997646) (lf 3211529) (lf 3211529))) (node (node (lf 4228243471) (lf 927840490224205876) (lf 4228243471) (lf 4228243471)) (node (lf 130305886871749) (lf 9372026947921477763116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399170220) (lf 1107976776456257574) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3440955) (lf 108862657576996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 9003074085033454960744) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 1144031964036055126) (lf 12416524441) (lf 12416524441)) (node (lf 7986683991) (lf 8855419042361449857082) (lf 7986683991) (lf 7986683991)) (node (lf 66528440393833) (lf 90169080578056) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282853224602) (lf 900809545872900120) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 466993) (lf 6862900447727854010392) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9298276025712291807322) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245789) (lf 13288128524) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 92919941079177) (lf 1080956280485314600) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 8043618178033072422952) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925315) (lf 1157560353694859278) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 8707908115977032499214) (lf 3522833) (lf 3522833))) (node (node (lf 7583703087) (lf 1080963977066709046) (lf 7583703087) (lf 7583703087)) (node (lf 6375989323) (lf 9150485876150976970798) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 17248911468) (lf 132507057856721) (lf 132507057856721)) (node (lf 3162439) (lf 9002920925262728740900) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 1597579) (lf 3457353) (lf 107763280150566) (lf 1597579)) (node (lf 7583703081) (lf 1144021519950659638) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 9371864819434403758126) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586608) (lf 16778215457) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 114910844559503) (lf 3408249) (lf 114910844559503) (lf 114910844559503)) (node (lf 8254906427) (lf 1144034163059310682) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415303) (lf 9298276008120105762874) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 8707601867903835865096) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10671579279) (lf 981874339165716504) (lf 10671579279) (lf 10671579279)) (node (lf 1564857) (lf 8855148807692109463576) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 9372081028500401651824) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 16509747212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128104447402121) (lf 1144006675268616232) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 8043681228427855724584) (lf 119310502109321) (lf 119310502109321)) (node (lf 133056612024482) (lf 2105498) (lf 133056612024482) (lf 133056612024482)) (node (lf 3490073) (lf 747687708432056356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 109962438312073) (lf 3424597) (lf 8707908129171172032550) (lf 109962438312073)) (node (lf 1387141674337476644) (lf 927851487487967304) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 5436465169) (lf 9298239972726016966702) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867123) (lf 1157559257941311558) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282224793) (lf 3359103) (lf 12282224793) (lf 12282224793)) (node (lf 4094074909) (lf 6862873421732043227152) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 9298239987019668127816) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 137448081276936) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1319069) (lf 927848736091652124) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 9297933718055750565916) (lf 1630403) (lf 1630403)) (node (lf 6376054815) (lf 1157533965012746248) (lf 6376054815) (lf 6376054815)) (node (lf 140204310257855) (lf 1126029657402867724) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 19998916652) (lf 1135014320024813612) (lf 19998916652) (lf 19998916652)) (node (lf 113813212455051) (lf 9372062974519473537064) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033337000) (lf 11006910500) (lf 131957033337000) (lf 131957033337000)) (node (lf 3309861) (lf 13154598980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43433863553039) (lf 3195235) (lf 129755928952906) (lf 43433863553039)) (node (lf 11437512784544570728486) (lf 1117004868713644108) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948497) (lf 9372062981116543303732) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 1157560360539963508) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1515673) (lf 837759150552727568) (lf 1515673) (lf 1515673)) (node (lf 1564735) (lf 9371720687753653223440) (lf 1564735) (lf 1564735)) (node (lf 67626206978123) (lf 9372026965513663807564) (lf 67626206978123) (lf 67626206978123)) (node (lf 13946297033705831219258) (lf 1044913185854963724) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 1368103) (lf 819744752982736926) (lf 1368103) (lf 1368103)) (node (lf 179225630408775) (lf 9372026939125384740892) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 270348) (lf 778329) (lf 778329)) (node (lf 3219847) (lf 7231871352502177021966) (lf 3219847) (lf 3219847))) (node (node (lf 1062952877965025444) (lf 1080959579020197934) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132458688525) (lf 8043699245025388494892) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127639757) (lf 11141128230) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391789) (lf 1062977065743908968) (lf 3391789) (lf 3391789)))) (node (node (node (lf 927828394321764490) (lf 3285391) (lf 9224281871739832057924) (lf 927828394321764490)) (node (lf 8120639541) (lf 1080980469741125716) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230532) (lf 9372080996614564446262) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 140204444672215) (lf 78074452492296) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981871590655615114) (lf 734173610880778264) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819292319) (lf 5829873772398985314328) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 9371927890719907987540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1044925280483049484) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663433) (lf 810740302842593320) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 7822194198753371848744) (lf 57730333745161) (lf 57730333745161)) (node (lf 1810641) (lf 1157516373229092878) (lf 1810641) (lf 1810641)) (node (lf 3293453) (lf 8560172033800502018062) (lf 3293453) (lf 3293453))) (node (node (lf 105015105872015) (lf 1116991674574110772) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769924) (lf 9150395804158429397038) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 201219084517454) (lf 13288128545) (lf 201219084517454) (lf 201219084517454)) (node (lf 3408193) (lf 135250937036836) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 40133852274697) (lf 3195211) (lf 129753513033766) (lf 40133852274697)) (node (lf 11879702673) (lf 927843788759089210) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 9150512897748741242926) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 1157533969039278148) (lf 1990771) (lf 1990771))) (node (node (lf 936845490254913678) (lf 3506553) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 104466222637210) (lf 1144046257687216240) (lf 104466222637210) (lf 104466222637210)) (node (lf 14967038151) (lf 9150503904843137646664) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445950812216) (lf 7305658325498614562824) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 1144003925751349272) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548473) (lf 9371864807339775852568) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 141302814277665) (lf 14832803997) (lf 14832803997)) (node (lf 9445872510601273245884) (lf 1107993268392067084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447385737) (lf 837764099630121004) (lf 128104447385737) (lf 128104447385737)) (node (lf 7969930299079227113608) (lf 7822347321140702724136) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 108861986971718) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 1044925283839049764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 127556503011396) (lf 13624369291)) (node (lf 12416622757) (lf 981894680869027912) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 9372080992216517935150) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 1157554860163170378) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12215107736) (lf 3506559) (lf 12215107736) (lf 12215107736)) (node (lf 8389107741) (lf 7600761199080276983824) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 9372081006510169096264) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 8707745983091911983112) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368227) (lf 963877533110681628) (lf 1368227) (lf 1368227)) (node (lf 1459212463857270853) (lf 9297942725255005323292) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 1157552656710696968) (lf 14967070935) (lf 14967070935)) (node (lf 1153061709118423230) (lf 891797398144729102) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 7315267629) (lf 837765199141748782) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226456770) (lf 9297942734051098345516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 891802890870751265) (lf 15906726091) (lf 15906726091)) (node (lf 3227943) (lf 15838953580) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1216014783430770703) (lf 3342691) (lf 129757942218856) (lf 1216014783430770703)) (node (lf 12819292327) (lf 954876381639639118) (lf 12819292327) (lf 12819292327)) (node (lf 7718264917) (lf 9371864823832450269238) (lf 7718264917) (lf 7718264917)) (node (lf 1135043461982617780) (lf 84671522242568) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 12416393353) (lf 927848735286345744) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 9371756716550672252944) (lf 8523341883) (lf 8523341883)) (node (lf 8255135819) (lf 8855401038958056620110) (lf 8255135819) (lf 8255135819)) (node (lf 140204713140443) (lf 1125977980355592204) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631833489447) (lf 918823944785068062) (lf 161631833489447) (lf 161631833489447)) (node (lf 963883583378350274) (lf 7527046288075924013086) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 141300398063628) (lf 761945) (lf 761945)) (node (lf 3416479) (lf 8707610878401625505806) (lf 3416479) (lf 3416479))) (node (node (lf 1062952877965025444) (lf 1135014320159031342) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 9371873825534146887724) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 909818394999078950) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 1126035157108605046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187857) (lf 3408241) (lf 8707773038774536716358) (lf 1187857)) (node (lf 12416639157) (lf 1144030864524427348) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206597) (lf 8043699252721969889338) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310192311) (lf 8559928836122088685576) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 878296495538143256) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 7379400274593406222360) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 9150666042126304673878) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019293) (lf 11140382732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 31338833158153) (lf 900827139132686376) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614661) (lf 8043564134837543878696) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 891801246435426318) (lf 2105561) (lf 2105561)) (node (lf 3244303) (lf 8560181040999756775438) (lf 3244303) (lf 3244303))) (node (node (lf 104465417232526) (lf 900827140072210486) (lf 104465417232526) (lf 104465417232526)) (node (lf 1062970472298815684) (lf 9150404811357684154414) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1974385) (lf 13556596769) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1188989886728962057) (lf 3342667) (lf 7305793449980110340134) (lf 1188989886728962057)) (node (lf 16174686381) (lf 1080966176089964602) (lf 16174686381) (lf 16174686381)) (node (lf 936862535504150670) (lf 9298113871936450363438) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8255365235) (lf 1157559257807093828) (lf 8255365235) (lf 8255365235))) (node (node (lf 14295474329) (lf 3244411) (lf 14295474329) (lf 14295474329)) (node (lf 137451571470490) (lf 1144050657881211000) (lf 137451571470490) (lf 137451571470490)) (node (lf 1777753) (lf 9150512912042392404040) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 9076545756577952743432) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14966841503) (lf 783715955829489692) (lf 14966841503) (lf 14966841503)) (node (lf 1515697) (lf 9372026936926361485336) (lf 1515697) (lf 1515697)) (node (lf 9298154428528259072156) (lf 88519812939784) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833439) (lf 1107994367903711244) (lf 8523833439) (lf 8523833439))) (node (node (lf 8560118009301034123428) (lf 927836092177694764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560262142083443753096) (lf 9371873823335123632168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551554600) (lf 141303619993716) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408159) (lf 1125990077131866148) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3375457) (lf 137452107808836) (lf 42334217707533)) (node (lf 134702859460773) (lf 1135017068199903304) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448521) (lf 9371846808334429126708) (lf 14027448521) (lf 14027448521)) (node (lf 13724918087124272185396) (lf 1157562556744679498) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14362787998) (lf 734172510832263184) (lf 14362787998) (lf 14362787998)) (node (lf 16980091067) (lf 6862900443329807499280) (lf 16980091067) (lf 16980091067)) (node (lf 16711885013) (lf 9371900864724097204300) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979451) (lf 8707908112678497615880) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 160532187643941) (lf 1116982328255512604) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 7822338307344378200092) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967038159) (lf 1157562552315494408) (lf 14967038159) (lf 14967038159)) (node (lf 1056893) (lf 6125057700878335901710) (lf 1056893) (lf 1056893))) (node (node (lf 7315365933) (lf 927837191689322542) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478159274122) (lf 9150395803058917769260) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930605) (lf 1044925280483049505) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457321) (lf 891820488694218820) (lf 3457321) (lf 3457321)))) (node (node (node (lf 96217938927759) (lf 3309929) (lf 134156257230956) (lf 96217938927759)) (node (lf 1107989974287311014) (lf 1080977171206242382) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 745559) (lf 9298086854736732602422) (lf 745559) (lf 745559)) (node (lf 69827109511255) (lf 882780298318807048) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102814874558603) (lf 981874338628845584) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228243487) (lf 9371846788543219826704) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 9298140911126400680014) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578660539) (lf 107762474844172) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 95668787273890) (lf 981874339568369694) (lf 95668787273890) (lf 95668787273890)) (node (lf 1646665) (lf 9371873817837565493278) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 141302814277644) (lf 729121) (lf 729121)) (node (lf 3547567) (lf 111060204470286) (lf 3547567) (lf 3547567))) (node (node (lf 4228243495) (lf 900818892459933748) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 9298140892434703007788) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135039063399415980) (lf 1157554857747251238) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3522871) (lf 8560036937906308562980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 26939175854089) (lf 3506545) (lf 8707908148962381332554) (lf 26939175854089)) (node (lf 12416622761) (lf 1117010366271782998) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 8855364999165921312826) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1144050661371592886) (lf 747682209665957896) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14832345243) (lf 819744752580083736) (lf 14832345243) (lf 14832345243)) (node (lf 516145) (lf 8043483061248158040088) (lf 516145) (lf 516145)) (node (lf 6241820749) (lf 9150666044325327929434) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672121417788) (lf 1062940778772611084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678565896) (lf 954855490918711336) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035271) (lf 9371729708147047514152) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445732885817342951584) (lf 1157552657113350158) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440913) (lf 8560199055398266290190) (lf 3440913) (lf 3440913))) (node (node (lf 3288719405) (lf 954863187500105782) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 9371783754641110941742) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584161841) (lf 15570575464) (lf 7584161841) (lf 7584161841)) (node (lf 3227973) (lf 8707755005684329529380) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 110512261243017) (lf 3359055) (lf 9076680881059448520742) (lf 110512261243017)) (node (lf 8855234388183685070992) (lf 1144016570873266234) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 909835987185123398) (lf 16846332147) (lf 16846332147))) (node (node (lf 14228357272) (lf 3441021) (lf 14228357272) (lf 14228357272)) (node (lf 4094124077) (lf 5829855753602429288464) (lf 4094124077) (lf 4094124077)) (node (lf 5973401625) (lf 9371909869724328706120) (lf 5973401625) (lf 5973401625)) (node (lf 136905775325369) (lf 127552476479496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270365) (lf 837759151358033948) (lf 270365) (lf 270365)) (node (lf 2105521) (lf 7600770212876601507868) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 747672307484598280) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634616894) (lf 1062977062656868364) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8560118009301034107016) (lf 981879287706239020) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181425459003467) (lf 9150566937645734903848) (lf 181425459003467) (lf 181425459003467)) (node (lf 132506789159081) (lf 141304022646906) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522847) (lf 909818394529316902) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1207006484530167821) (lf 3490145) (lf 134153707094086) (lf 1207006484530167821)) (node (lf 1499191) (lf 954875282128011340) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 9371900851529957670964) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 1157562558757945448) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056277933719577) (lf 783715955024183312) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12684992669) (lf 6420241635954756255760) (lf 12684992669) (lf 12684992669)) (node (lf 16711884953) (lf 9298140910026889052236) (lf 16711884953) (lf 16711884953)) (node (lf 69827243696219) (lf 747675606019325964) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 810742502202319010) (lf 756694358199435294) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 116561924366530) (lf 9298113862040845713436) (lf 116561924366530) (lf 116561924366530)) (node (lf 14966972575) (lf 90170758299660) (lf 14966972575) (lf 14966972575)) (node (lf 2105597) (lf 8560027918612425900046) (lf 2105597) (lf 2105597))) (node (node (lf 90673421238059478307602444) (lf 963865988708352046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 7527172396562072010796) (lf 51132458688581) (lf 51132458688581)) (node (lf 1639378441600868396) (lf 1157560355171254308) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3195179) (lf 1107993270808395844) (lf 3195179) (lf 3195179)))) (node (node (node (lf 113810124955787) (lf 3309933) (lf 137455329034356) (lf 113810124955787)) (node (lf 3825655833) (lf 1135020368882270286) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 9371909859828724056118) (lf 1744981) (lf 1744981)) (node (lf 13798732086666477846614) (lf 1062924286097981448) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 120407194820747) (lf 1135014318145765392) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819325103) (lf 9371900831738748370960) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 9372026966613175435342) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034555501002938) (lf 11006148620) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 26940786663461) (lf 1144003926154002462) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 9298239963929923944478) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 141304022384652) (lf 1827025) (lf 1827025)) (node (lf 3293449) (lf 135249460641806) (lf 3293449) (lf 3293449))) (node (node (lf 516143) (lf 954862087988478004) (lf 516143) (lf 516143)) (node (lf 130306960629963) (lf 9298276000423524368428) (lf 130306960629963) (lf 130306960629963)) (node (lf 8523751503) (lf 1157560355305472038) (lf 8523751503) (lf 8523751503)) (node (lf 3473723) (lf 111061680865316) (lf 3473723) (lf 3473723)))) (node (node (node (lf 82209907429036952849072136) (lf 3162487) (lf 9224435013918372233320) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 1080983768276009050) (lf 16711622825) (lf 16711622825)) (node (lf 6376054855) (lf 9150566947541339553850) (lf 6376054855) (lf 6376054855)) (node (lf 66528440393817) (lf 7231862342004387381256) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1302559) (lf 918823944382414872) (lf 1302559) (lf 1302559)) (node (lf 466977) (lf 7379409281792660979736) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 9372063002007264231514) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245757) (lf 13556596748) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402149) (lf 1080971124227833896) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 9297996775047603634216) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925283) (lf 141298385502246) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 9076842997451894620174) (lf 3375385) (lf 3375385))) (node (node (lf 3288703017) (lf 1080971125167358006) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534031) (lf 9371846805035894243374) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057856689) (lf 16375881844) (lf 132507057856689) (lf 132507057856689)) (node (lf 3211591) (lf 8707908128071660404772) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 13020446858) (lf 3490121) (lf 108862791794726) (lf 13020446858)) (node (lf 7583703057) (lf 900822190994817082) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 7896134300734210031662) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011597390000) (lf 17249026170) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 114910844559497) (lf 3424633) (lf 114910844559497) (lf 114910844559497)) (node (lf 1414197357364871227) (lf 1117024659922944112) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564384967) (lf 9372062984415078187066) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077753) (lf 9076536749378697986056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12819095707) (lf 1080953530968047640) (lf 12819095707) (lf 12819095707)) (node (lf 1564849) (lf 9297870665461944008728) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 9372081032898448162936) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 16778215436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318121808009) (lf 783720904101576748) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595131529) (lf 9298059825442386935848) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 107762474844193) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 11007115300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900812294652559497) (lf 3490133) (lf 9076843010646034153510) (lf 900812294652559497)) (node (lf 11363716799950966136868) (lf 954873083104755784) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 9372026949020989390894) (lf 5436448841) (lf 5436448841)) (node (lf 64329148440629) (lf 1157560357452955718) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429708441) (lf 3383707) (lf 14429708441) (lf 14429708441)) (node (lf 8389107765) (lf 7379382255796850196496) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 9372026963314640552008) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 7305793433487435923464) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319065) (lf 954852741669879836) (lf 1319065) (lf 1319065)) (node (lf 1663171) (lf 9371720694350722990108) (lf 1663171) (lf 1663171)) (node (lf 8523604047) (lf 1157536164036034568) (lf 8523604047) (lf 8523604047)) (node (lf 1153061709118619870) (lf 738675010813853710) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 19998916654) (lf 1144008874291871788) (lf 19998916654) (lf 19998916654)) (node (lf 129207314784459) (lf 9372080988917983051816) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355079848104) (lf 17248321572) (lf 136355079848104) (lf 136355079848104)) (node (lf 3326245) (lf 13288816710) (lf 3326245) (lf 3326245)))) (node (node (node (lf 43433863667727) (lf 3228003) (lf 134153975529546) (lf 43433863667727)) (node (lf 12416639143) (lf 1135019267223158860) (lf 12416639143) (lf 12416639143)) (node (lf 8855378520966094717072) (lf 9372080995515052818484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 1157562559563251828) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1777817) (lf 900809545336029200) (lf 1777817) (lf 1777817)) (node (lf 4228341815) (lf 7600842263873569800208) (lf 4228341815) (lf 4228341815)) (node (lf 6376087627) (lf 9298276018015710412876) (lf 6376087627) (lf 6376087627)) (node (lf 13946306040905085960250) (lf 1062927584632881164) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 30239724216359) (lf 837759151492251678) (lf 30239724216359) (lf 30239724216359)) (node (lf 179226167279687) (lf 9372062967922403770396) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 1318924) (lf 778321) (lf 778321)) (node (lf 3252619) (lf 7305658328797149446158) (lf 3252619) (lf 3252619))) (node (node (lf 129754184655012) (lf 1080971124630487086) (lf 129754184655012) (lf 129754184655012)) (node (lf 59928551710733) (lf 9371864818334892130348) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 17248337958) (lf 139104127639725) (lf 139104127639725)) (node (lf 3506477) (lf 1108015261040951404) (lf 3506477) (lf 3506477)))) (node (node (node (lf 927837190414786698) (lf 3309935) (lf 9076843027138708570180) (lf 927837190414786698)) (node (lf 3825541145) (lf 1080980471888609364) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 8043681238323460374586) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672183) (lf 7231763262812585050120) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952629915) (lf 878288798956634136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325175) (lf 6346382606463792283672) (lf 17114325175) (lf 17114325175)) (node (lf 1126020867820175514) (lf 9372026969911710318676) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732084845) (lf 1062939679260966924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174537) (lf 819747502097350696) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135164195684672269221896) (lf 7379481348182792060968) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105565) (lf 10805690382) (lf 2105565) (lf 2105565)) (node (lf 3326221) (lf 8707745986390446866446) (lf 3326221) (lf 3326221))) (node (node (lf 855780697969049742) (lf 1135006073083625524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1062963875027697860) (lf 9297969756748374245422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 201219084517422) (lf 13288874054) (lf 201219084517422) (lf 201219084517422)) (node (lf 3440961) (lf 137449960325156) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 40134926016521) (lf 3244363) (lf 134151559610406) (lf 40134926016521)) (node (lf 16174686383) (lf 954865386523361338) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 9298086850338686091310) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986913395) (lf 1157536168062566468) (lf 7986913395) (lf 7986913395))) (node (node (lf 7674638256168252850312) (lf 3539321) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 1144046259834699888) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577716439) (lf 9298077857433082495048) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445145505848) (lf 7453232278088559411208) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122608365592731) (lf 734173611149213724) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548465) (lf 9371873814539030609944) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 141303082745889) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 909835981346619404) (lf 2089087) (lf 2089087))) (node (node (lf 128104984289417) (lf 900814494413422636) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560226109437932765320) (lf 8855364989270316662824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 141300532985926) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 1062939682348564516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 111061010333835) (lf 3359067) (lf 129755526299716) (lf 111061010333835)) (node (lf 134702591025317) (lf 1080973872671359048) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 9371765743541136310324) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 1157559258209747018) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14362591384) (lf 3539327) (lf 14362591384) (lf 14362591384)) (node (lf 12685107381) (lf 9371648630159615164432) (lf 12685107381) (lf 12685107381)) (node (lf 16711885015) (lf 8855365009061525962828) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 8560181037701221892104) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 981874339434151964) (lf 1351717) (lf 1351717)) (node (lf 178125984563269) (lf 9371729701549977747484) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070927) (lf 1157554855733985288) (lf 14967070927) (lf 14967070927)) (node (lf 1153061708849987774) (lf 909811796654243854) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4094009381) (lf 900815593925050414) (lf 4094009381) (lf 4094009381)) (node (lf 8043708269824413548682) (lf 9371729710346070769708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 891802894830452772) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 16375824500) (lf 3309863) (lf 3309863)))) (node (node (node (lf 87420906365067) (lf 3178857) (lf 134155988795496) (lf 87420906365067)) (node (lf 135802505322663) (lf 954876383787122766) (lf 135802505322663) (lf 135802505322663)) (node (lf 745557) (lf 7822347328837284118582) (lf 745557) (lf 745557)) (node (lf 2023543) (lf 738665108095467528) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769739) (lf 954852740864573456) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309039) (lf 9371765723749927010320) (lf 4228309039) (lf 4228309039)) (node (lf 12765696389844770185290) (lf 9150548944137946316878) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140204713140411) (lf 90170288537612) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 161631833538599) (lf 927831144039825438) (lf 161631833538599) (lf 161631833538599)) (node (lf 113263121064130) (lf 7600833264370896437278) (lf 113263121064130) (lf 113263121064130)) (node (lf 761889) (lf 108862456250380) (lf 761889) (lf 761889)) (node (lf 3449251) (lf 9076545759876487626766) (lf 3449251) (lf 3449251))) (node (node (lf 1433647) (lf 1144009973803499566) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 9150539918246993887276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 1157536166049300518) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359031) (lf 91270471270436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9346855575561) (lf 3441009) (lf 8707908146763358076998) (lf 9346855575561)) (node (lf 12416639145) (lf 981902377450422358) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 9298077849736501100602) (lf 14832804037) (lf 14832804037)) (node (lf 1144050661371822294) (lf 8707502788712033533960) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1279072875734892573) (lf 783715955561054232) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 9371806279240076607646) (lf 7526974227183351070744) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 9372026971011221946454) (lf 6241869901) (lf 6241869901)) (node (lf 68727732019261) (lf 882796790993436684) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112224777) (lf 918826693899681832) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 8855220874082240544808) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 1157533965415399438) (lf 1777825) (lf 1777825)) (node (lf 3293455) (lf 8707754993589701623822) (lf 3293455) (lf 3293455))) (node (node (lf 855780697969049742) (lf 918834390481076278) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 7600896323561772761134) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 13557309514) (lf 7584194665) (lf 7584194665)) (node (lf 3547567) (lf 8707745998485074772004) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 92919001391241) (lf 3391821) (lf 8560172046994641551398) (lf 92919001391241)) (node (lf 11879653521) (lf 1080971125435793466) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378728590) (lf 9371900848231422787630) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 974963) (lf 1157560357318737988) (lf 974963) (lf 974963))) (node (node (lf 14295670937) (lf 3375485) (lf 14295670937) (lf 14295670937)) (node (lf 137451705688218) (lf 1144052854756982908) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973401685) (lf 9298086864632337252424) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 107761266884616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191210140627843104910) (lf 878297595318222876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 9372062965723380514840) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 141296371073032) (lf 1826911) (lf 1826911)) (node (lf 8523833407) (lf 1126008766681628684) (lf 8523833407) (lf 8523833407))) (node (node (lf 8560081976655523119240) (lf 954857689941966892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 135250265948193) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440927) (lf 11141333030) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 111063962566726) (lf 42334217805837)) (node (lf 16443220149) (lf 1135017070347386952) (lf 16443220149) (lf 16443220149)) (node (lf 16174948559) (lf 9371864822732938641460) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028083) (lf 1157554862176436328) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1253401) (lf 734173610343907344) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 7822131135164449013776) (lf 12685058221) (lf 12685058221)) (node (lf 14564368537) (lf 9298122895628379537484) (lf 14564368537) (lf 14564368537)) (node (lf 68727732068443) (lf 9076842994153359736840) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 160532187676709) (lf 1134996726765027356) (lf 160532187676709) (lf 160532187676709)) (node (lf 954875284611965122) (lf 9298077833243826683932) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587351) (lf 88520215609356) (lf 17114587351) (lf 17114587351)) (node (lf 1056889) (lf 90169483231246) (lf 1056889) (lf 1056889))) (node (node (lf 7315234829) (lf 927848737299611694) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 9297969755648862617644) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1157552658589745188) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506473) (lf 909834887203733572) (lf 3506473) (lf 3506473)))) (node (node (node (lf 113810124972175) (lf 3342697) (lf 135255768875116) (lf 113810124972175)) (node (lf 1515577) (lf 1080977173353726030) (lf 1515577) (lf 1515577)) (node (lf 942167) (lf 9371873831031705026614) (lf 942167) (lf 942167)) (node (lf 69827109511223) (lf 891787497707765768) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407060603019) (lf 1080953530431176720) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341871) (lf 9371864802941729341456) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 9371927887421373104206) (lf 138003676356811) (lf 138003676356811)) (node (lf 138004481663163) (lf 108861986488332) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 100066833784994) (lf 1080953531370700830) (lf 100066833784994) (lf 100066833784994)) (node (lf 44535120453701) (lf 9371900839435329765406) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 141303082745868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3383707) (lf 127552879132686) (lf 3383707) (lf 3383707))) (node (node (lf 3154436111) (lf 900827139937992756) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323595) (lf 9371927868729675431980) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 1157559255793827878) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3359035) (lf 9076545771971115532324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 44531361898505) (lf 3539313) (lf 9076861044835752968266) (lf 44531361898505)) (node (lf 12416622745) (lf 1135024764781297750) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 9298086856935755857978) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 10335879176) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 121508719730843) (lf 837759151089598488) (lf 121508719730843) (lf 121508719730843)) (node (lf 499769) (lf 6346391613663047041048) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 9298239996915272777818) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792886373586534460) (lf 1107976775717404684) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318121824421) (lf 963862690173468712) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614601) (lf 9297978760649094119464) (lf 114912455614601) (lf 114912455614601)) (node (lf 2900082) (lf 1157554856136638478) (lf 2900082) (lf 2900082)) (node (lf 3457297) (lf 8707773007988211138574) (lf 3457297) (lf 3457297))) (node (node (lf 3288719401) (lf 963870386754863158) (lf 3288719401) (lf 3288719401)) (node (lf 5302214727) (lf 7600959373956556062766) (lf 5302214727) (lf 5302214727)) (node (lf 62129722695729) (lf 17248878696) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293509) (lf 9076689887159191650340) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 92369178460297) (lf 3277139) (lf 7453376409769309945894) (lf 92369178460297)) (node (lf 1482805) (lf 918844286085726280) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 9298140893534214635566) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 1157536168196784198) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313417880) (lf 3473789) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124061) (lf 6346364587667236257808) (lf 4094124061) (lf 4094124061)) (node (lf 5973385289) (lf 8855419050058031251528) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 129751499767816) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270361) (lf 900809546141335580) (lf 270361) (lf 270361)) (node (lf 2105505) (lf 9371657643955939688476) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157516372826439688) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889951) (lf 1108013059601661964) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3959808045) (lf 1080958479508570156) (lf 3959808045) (lf 3959808045)) (node (lf 181425459019851) (lf 9298140890235679752232) (lf 181425459019851) (lf 181425459019851)) (node (lf 136904835670185) (lf 747687700647411745) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178789) (lf 1044926383350677542) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171471) (lf 3514795) (lf 135253218738246) (lf 1171471)) (node (lf 65424767508519) (lf 963882481382768716) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 8855419039062914973748) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1157559260491448428) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028833030774792) (lf 878297594512916496) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091053) (lf 7527046280379342618640) (lf 16980091053) (lf 16980091053)) (node (lf 9150562459341049888920) (lf 9371927886321861476428) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243696187) (lf 9529573388) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 94569275629730) (lf 774708756708950046) (lf 94569275629730) (lf 94569275629730)) (node (lf 1630279) (lf 9371900838335818137628) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 141298250317836) (lf 17114587295) (lf 17114587295)) (node (lf 2105593) (lf 8707601871202370748430) (lf 2105593) (lf 2105593))) (node (node (lf 130304007577765) (lf 963877534318641198) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 8855337969871575646252) (lf 59928551710789) (lf 59928551710789)) (node (lf 1639371844329504812) (lf 1125990077601628196) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3244331) (lf 1126007669317910596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 113811198697611) (lf 3342701) (lf 137455463252086) (lf 113811198697611)) (node (lf 8120639543) (lf 1144027565989544014) (lf 8120639543) (lf 8120639543)) (node (lf 5973385285) (lf 9371927874227233570870) (lf 5973385285) (lf 5973385285)) (node (lf 13798732086666477846582) (lf 693632417067548680) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 120409073901723) (lf 1144003925214478352) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9372026932528314974224) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051466) (lf 9372062995410194464846) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9372081034554964132026) (lf 882795691481792524) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 31338833174565) (lf 774711505823563816) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 9372026940224896368670) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105567) (lf 141297580097550) (lf 2105567) (lf 2105567)) (node (lf 3326217) (lf 137448483930126) (lf 3326217) (lf 3326217))) (node (node (lf 385039) (lf 963869287243235380) (lf 385039) (lf 385039)) (node (lf 130306155323589) (lf 9372080991117006307372) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751471) (lf 1157562554328760358) (lf 8523751471) (lf 8523751471)) (node (lf 3506491) (lf 127554355527716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 1080983770423492698) (lf 16711622809) (lf 16711622809)) (node (lf 7986733143) (lf 9150666026733141884986) (lf 7986733143) (lf 7986733143)) (node (lf 66528440393785) (lf 7305649318299359805448) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1288081172622204942) (lf 927831143637172248) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 401441) (lf 7526983234382605828120) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 9372081016405773746266) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180253) (lf 15570108428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 97318121824393) (lf 1116985077504344104) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9371783751342576058408) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 1261601) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 9224416950041839468558) (lf 3408153) (lf 3408153))) (node (node (lf 3288702993) (lf 1116992774085738550) (lf 3288702993) (lf 3288702993)) (node (lf 5302214671) (lf 8043699246124900122670) (lf 5302214671) (lf 5302214671)) (node (lf 132507057660081) (lf 17248977012) (lf 132507057660081) (lf 132507057660081)) (node (lf 3227975) (lf 9076843009546522525732) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1122313) (lf 3539273) (lf 111061815083046) (lf 1122313)) (node (lf 11879702701) (lf 900827140340645946) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 8043708253324154880046) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011328954544) (lf 891820483057057825) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 792721505079378056) (lf 3449251) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 138001394393243) (lf 1135039058432458864) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577667287) (lf 9372080998813587701818) (lf 16577667287) (lf 16577667287)) (node (lf 66528305946681) (lf 91268592222216) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14966579355) (lf 1116982327987077144) (lf 14966579355) (lf 14966579355)) (node (lf 1564833) (lf 7600842268271616311320) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 141300398063649) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 1062957271447273484) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104984289445) (lf 810742501865848876) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 9371846801737359360040) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642313) (lf 107762475343940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 891802896508174372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403045515) (lf 3359063) (lf 108864805060676) (lf 10403045515)) (node (lf 1387172460931514421) (lf 954873085252239432) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 7583965261) (lf 9298276001523035996206) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 1157562556476244038) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429905049) (lf 3408255) (lf 14429905049) (lf 14429905049)) (node (lf 4094009373) (lf 5829873768000938803216) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 9298276015816687157320) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 7453367386077380771848) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319057) (lf 954870333855924252) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 7600842270470639566876) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 1044909887320236040) (lf 6375989279) (lf 6375989279)) (node (lf 1153061709118619838) (lf 747682210068611086) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1417261) (lf 810743601377476654) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 7600842279266732589100) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621220008) (lf 882795691481792545) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162407) (lf 13557252170) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1215997190170869775) (lf 3260771) (lf 135253487173706) (lf 1215997190170869775)) (node (lf 135802102669479) (lf 1144026466477916236) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107619413) (lf 9297996782744185028662) (lf 6107619413) (lf 6107619413)) (node (lf 1117027414004367540) (lf 1157562559697469558) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14563877001) (lf 918823943845543952) (lf 14563877001) (lf 14563877001)) (node (lf 4228341807) (lf 8855220860888101011472) (lf 4228341807) (lf 4228341807)) (node (lf 8255168603) (lf 9372062994310682837068) (lf 8255168603) (lf 8255168603)) (node (lf 140204713140467) (lf 1098956382188716044) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1324087980348211239) (lf 878304192522305566) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167328839) (lf 9372080982320913285148) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056863) (lf 1056780) (lf 1056863) (lf 1056863)) (node (lf 3318163) (lf 7453232281387094294542) (lf 3318163) (lf 3318163))) (node (node (lf 129754989985965) (lf 1116988376039227438) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535388872717) (lf 8855364991469339918380) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1157532867514368038) (lf 130307900154029) (lf 130307900154029)) (node (lf 3375413) (lf 1126029659550466156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 927837191354318991) (lf 3342703) (lf 9076861041537218084932) (lf 927837191354318991)) (node (lf 8120639529) (lf 1117009266760155220) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 9298059835337991585850) (lf 14564368581) (lf 14564368581)) (node (lf 136905775308983) (lf 7305550239107557474312) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983818403978) (lf 756694357796782104) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819226783) (lf 6420169582758764707864) (lf 12819226783) (lf 12819226783)) (node (lf 1126021967331803290) (lf 9372062998708729348180) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084829) (lf 1107975676205760524) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241161) (lf 837761900606865448) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 7600842277067709333544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810593) (lf 9530515470) (lf 1810593) (lf 1810593)) (node (lf 3162383) (lf 9076680867865308987406) (lf 3162383) (lf 3162383))) (node (node (lf 104465417232550) (lf 1144013272338382900) (lf 104465417232550) (lf 104465417232550)) (node (lf 1062970472298815690) (lf 7822239238048180518958) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 201218144714798) (lf 13288611910) (lf 201218144714798) (lf 201218144714798)) (node (lf 3473729) (lf 7305793448880598712356) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 40134926082057) (lf 3260747) (lf 135251071254566) (lf 40134926082057)) (node (lf 11879686313) (lf 963872585778118714) (lf 11879686313) (lf 11879686313)) (node (lf 999913480378728646) (lf 9371873826633658515502) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8255348851) (lf 1157552660737228868) (lf 8255348851) (lf 8255348851))) (node (node (lf 936845490254913672) (lf 3187075) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1126004373065261210) (lf 1135043456478969976) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650887) (lf 9371864833728054919240) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955257345633878072) (lf 8560036922513145774088) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12819095695) (lf 756694358065217564) (lf 12819095695) (lf 12819095695)) (node (lf 1548449) (lf 9371900836136794882072) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 141303619682337) (lf 14832738461) (lf 14832738461)) (node (lf 8523833463) (lf 1044943972181000204) (lf 8523833463) (lf 8523833463))) (node (node (lf 128105521160329) (lf 900827139401121836) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262138234951729288) (lf 9150512894450206359592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621361844068098120) (lf 141300801421386) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522845) (lf 1098968479367594020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3391835) (lf 134153572876356) (lf 24740957921293)) (node (lf 16443187381) (lf 1080973874818842696) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 7600959377255090946100) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681428) (lf 1157560357721391178) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 117659959279768) (lf 734170311808974864) (lf 117659959279768) (lf 117659959279768)) (node (lf 12685107373) (lf 6346391609265000529936) (lf 12685107373) (lf 12685107373)) (node (lf 14564384921) (lf 9298086866831360507980) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979507) (lf 8560199052099731406856) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 29140078370853) (lf 981891931620196380) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521434181) (lf 9371765730346996776988) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587355) (lf 1157559253780561928) (lf 17114587355) (lf 17114587355)) (node (lf 2105473) (lf 1044919785475604494) (lf 2105473) (lf 2105473))) (node (node (lf 3020201997) (lf 900827139535339566) (lf 3020201997) (lf 3020201997)) (node (lf 8634004080183119200394) (lf 6862999537914772619308) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 1157533966891794468) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 16510042230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 96216999387275) (lf 3211625) (lf 135255500439656) (lf 96216999387275)) (node (lf 16577454263) (lf 963883580894396494) (lf 16577454263) (lf 16577454263)) (node (lf 942165) (lf 7896134305132256542774) (lf 942165) (lf 942165)) (node (lf 69827109511283) (lf 747672307484426248) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 102815008792731) (lf 963859940119330832) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309023) (lf 9297996761853464100880) (lf 4228309023) (lf 4228309023)) (node (lf 138003542139083) (lf 9298122896727891165262) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229403) (lf 91269800181772) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 100617059377319) (lf 954852741804097566) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661167575234) (lf 9297996769550045495326) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 141300532297740) (lf 729169) (lf 729169)) (node (lf 3482023) (lf 107761669537806) (lf 3482023) (lf 3482023))) (node (node (lf 3288719375) (lf 819754099167117364) (lf 3288719375) (lf 3288719375)) (node (lf 100344827939109294114947084) (lf 9298113870836938735660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1044926379994693665) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424567) (lf 7231871364596804927524) (lf 3424567) (lf 3424567)))) (node (node (node (lf 26939175854093) (lf 3457393) (lf 9076843028238220197958) (lf 26939175854093)) (node (lf 12416639129) (lf 1080981569252753494) (lf 12416639129) (lf 12416639129)) (node (lf 16443482325) (lf 9371864826031473524794) (lf 16443482325) (lf 16443482325)) (node (lf 1144050661371822262) (lf 9076437670186895654920) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10478164998020239958028) (lf 878297595049787416) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 7600761203478323494936) (lf 516157) (lf 516157)) (node (lf 8389369947) (lf 9372062999808240975958) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672658419804) (lf 891803990382395404) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57728185999369) (lf 927833893154439208) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 9150368779262130241576) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105553) (lf 909815644944941070) (lf 2105553) (lf 2105553)) (node (lf 3375377) (lf 9076689875064563744782) (lf 3375377) (lf 3375377))) (node (node (lf 104465350049934) (lf 927841589735833654) (lf 104465350049934) (lf 104465350049934)) (node (lf 44535523139655) (lf 8043618181331607306286) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 13557047370) (lf 7584194641) (lf 7584194641)) (node (lf 3178821) (lf 9076680879959936892964) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 110511187435657) (lf 3457357) (lf 8707745999584586399782) (lf 110511187435657)) (node (lf 16174686377) (lf 1116994973108994106) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378695822) (lf 9150548926545760272430) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1007731) (lf 1157562556342026308) (lf 1007731) (lf 1007731))) (node (node (lf 14295670941) (lf 3391869) (lf 14295670941) (lf 14295670941)) (node (lf 1548349) (lf 1144052856904466556) (lf 1548349) (lf 1548349)) (node (lf 5973401673) (lf 9371873840927309676616) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456473) (lf 108860778528776) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1318945) (lf 810737553593761820) (lf 1318945) (lf 1318945)) (node (lf 2105529) (lf 9372080980121890029592) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 141297580048392) (lf 6376087639) (lf 6376087639)) (node (lf 8523800671) (lf 1044946171204288524) (lf 8523800671) (lf 8523800671))) (node (node (lf 8560118005452542083208) (lf 963864889196724268) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 50033081294923) (lf 9371909852132142661672) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 135250266038390) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473695) (lf 882796796765044774) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1206988891270283277) (lf 3440993) (lf 127556637229126) (lf 1206988891270283277)) (node (lf 16443154597) (lf 1144024267454660680) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 8855364995867386429492) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 1157559260223012968) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261038684137005064) (lf 756694357259911184) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685058205) (lf 8043492064049366286352) (lf 12685058205) (lf 12685058205)) (node (lf 16711885001) (lf 8855419052257054507084) (lf 16711885001) (lf 16711885001)) (node (lf 68727732068411) (lf 9224416946743304585224) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1315079681447624741) (lf 1144003926019784732) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 112163609419970) (lf 9371864809538799108124) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967038111) (lf 141296773742604) (lf 14967038111) (lf 14967038111)) (node (lf 1056881) (lf 7305649321597894688782) (lf 1056881) (lf 1056881))) (node (node (lf 33538124849165) (lf 954858789453594670) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921925) (lf 9371765739143089799212) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1157554857613033508) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522857) (lf 1044942876025094212) (lf 3522857) (lf 3522857)))) (node (node (node (lf 113811198713999) (lf 3178861) (lf 137454792163436) (lf 113811198713999)) (node (lf 3825655861) (lf 1117005968225271886) (lf 3825655861) (lf 3825655861)) (node (lf 942171) (lf 9371900852629469298742) (lf 942171) (lf 942171)) (node (lf 66528440148023) (lf 909801896485683208) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073885339) (lf 1116982327450206224) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 7896134284241535614992) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 9150666037728258162766) (lf 122610245001371) (lf 122610245001371)) (node (lf 9372081034555501134042) (lf 127553684439052) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 100067236438178) (lf 1116982328389730334) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933166964805) (lf 9371909846634584522782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 141303619682316) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 129751902421006) (lf 3178761) (lf 3178761))) (node (node (lf 385063) (lf 918833290969448500) (lf 385063) (lf 385063)) (node (lf 121509793849541) (lf 9150666019036560490540) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413930401964) (lf 1107976775717404705) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391803) (lf 107763145932836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 82208726765350394861289480) (lf 3178869) (lf 9224434997425697816650) (lf 82208726765350394861289480)) (node (lf 16711622837) (lf 1135024766928781398) (lf 16711622837) (lf 16711622837)) (node (lf 5973401671) (lf 9371873833230728282170) (lf 5973401671) (lf 5973401671)) (node (lf 2039929) (lf 1062934183582466056) (lf 2039929) (lf 2039929))) (node (node (lf 14832607389) (lf 878304192119652376) (lf 14832607389) (lf 14832607389)) (node (lf 499745) (lf 6420178589958019465240) (lf 499745) (lf 499745)) (node (lf 6241820701) (lf 9372026973210245202010) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245805) (lf 13153894412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101716168335525) (lf 981877088682983464) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 9371765736944066543656) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990891) (lf 1157559254183215118) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 9076707889463073259534) (lf 3490065) (lf 3490065))) (node (node (lf 3288719377) (lf 981884785264377910) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 8855337970971087274030) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279994892218925104) (lf 15839010924) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342661) (lf 8707773020082839044132) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 109961364504713) (lf 3293523) (lf 8560181054193896308774) (lf 109961364504713)) (node (lf 64325255864357) (lf 918844288233209928) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 9371927869829187059758) (lf 5436465225) (lf 5436465225)) (node (lf 137455464251635) (lf 1157552660871446598) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 14228553880) (lf 3506557) (lf 14228553880) (lf 14228553880)) (node (lf 8389107771) (lf 6420151563962208682000) (lf 8389107771) (lf 8389107771)) (node (lf 8120901717) (lf 9298140907827865796680) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238713) (lf 134149546344456) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270353) (lf 918823944650850332) (lf 270353) (lf 270353)) (node (lf 9445588753034933305504) (lf 9371702679952213475356) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 10805641224) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889919) (lf 1099008059235991564) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 163831125229612) (lf 1116987276527599660) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410416455883) (lf 9371927866530652176424) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880520) (lf 11006148641) (lf 136355549880520) (lf 136355549880520)) (node (lf 3195173) (lf 1107976778133979174) (lf 3195173) (lf 3195173)))) (node (node (node (lf 25840603766799) (lf 3539297) (lf 137452242026566) (lf 25840603766799)) (node (lf 65425170161703) (lf 981896879892283468) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948553) (lf 9371927873127721943092) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 1157560360003092588) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028833030774792) (lf 810737552788455440) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091037) (lf 7600833256674315042832) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 9150666036628746534988) (lf 1794139) (lf 1794139)) (node (lf 69827243499579) (lf 891790796242665484) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 98967322140834) (lf 783715955963707422) (lf 98967322140834) (lf 98967322140834)) (node (lf 47834058006599) (lf 8855419025868775440412) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 91270269943820) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2105585) (lf 9002749776382260445198) (lf 2105585) (lf 2105585))) (node (node (lf 130304812884133) (lf 981880387217866798) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 9298059827641410191404) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399271468) (lf 1157562554194542628) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3309867) (lf 1062958374046236742) (lf 3309867) (lf 3309867)))) (node (node (node (lf 113811198828687) (lf 3211631) (lf 8560181070686570725444) (lf 113811198828687)) (node (lf 3825639465) (lf 963886879429279828) (lf 3825639465) (lf 3825639465)) (node (lf 6241820741) (lf 9372026953419035902006) (lf 6241820741) (lf 6241820741)) (node (lf 13798705064518622036022) (lf 6051171642093026263048) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 120409073868939) (lf 734172511369134104) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 9372062961325334003728) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 9372081009808703979598) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 9298289549712696230074) (lf 891802890870751244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 22542605918217) (lf 783718705078321192) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 9372062969021915398174) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826977) (lf 738668412871671822) (lf 1826977) (lf 1826977)) (node (lf 3178765) (lf 7305793436785970806798) (lf 3178765) (lf 3178765))) (node (node (lf 3154436111) (lf 981883685752750132) (lf 3154436111) (lf 3154436111)) (node (lf 130306960629957) (lf 7379508373079091216430) (lf 130306960629957) (lf 130306960629957)) (node (lf 7583948847) (lf 13154656324) (lf 7583948847) (lf 7583948847)) (node (lf 3350935) (lf 129753378816036) (lf 3350935) (lf 3350935)))) (node (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 9150418326558640242840) (lf 1117012565295038554) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 7986667591) (lf 9298239979323086733370) (lf 7986667591) (lf 7986667591)) (node (lf 66528440295513) (lf 7453223270889304653832) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1288081174635479071) (lf 954852741401444376) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 96718788214909369626001440) (lf 7600770210677578252312) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 9298276037806919712880) (lf 14832853205) (lf 14832853205)) (node (lf 139105067180221) (lf 15838576652) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104984289447) (lf 1134999476013858856) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 7527172394363048755240) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 1319066) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 9224434964440348983310) (lf 3424537) (lf 3424537))) (node (node (lf 7583703085) (lf 1135007172595253302) (lf 7583703085) (lf 7583703085)) (node (lf 5302181903) (lf 8855355985369596788782) (lf 5302181903) (lf 5302181903)) (node (lf 132506789224625) (lf 16510099574) (lf 132506789224625) (lf 132506789224625)) (node (lf 3293511) (lf 9224434976534976888868) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c58480911859468e15584fd0d1e1bd48d0c883233f226444b519da11e068a8cdc095161146662b7831d0636023a8cbc3310fee1e9409a51938f4e052a8c4c7a30feb20c43fa4c5d8e721cf4630873f18be161c624858916ee006c897809e8c7318e439c873f18be1cf46308587189216245bb8db90b5e1cec631872f062e174c2e89127185a18a41528c5d064e0ccc62b849f09ea1bd444d874d1046118a62ec7390e7a318439f8c5f0b0e31242c48b770b0a15bc2b5856508e60e4c62dc01b013d18e639c873f1b722804501873b0ba20ed462d86390b0521ee09c81928c731ce439e8c610e7e317c2c38c490b122ddc2b785850ad60e4c00d8b09094e09a400c8acd023e001c310873b18c6182c43d8639185a0a9405f877d0e961f24113487b8e721cf463084a704d21cfc62f842f023e18842c3873b18c61cbc62b84f5017e1df43bf87830e961d343a88821106e222c23185550d160cb423e86610fde223c43d4c5b8e7e1cec6dc85d10ba61ce462f873d18c2161c624858916ee16142b585650aba0c6c18b83d90666190c3258c570c32186c09c84dd033631741b88491088e316a8b2c4cb1c5136e62d787390e7a318439d8c6314021cbc6dc812d22ca30b40a08629054a098c2e3822918961f2c27c874d11361bd28b2cdb9231216ac39c873d18c21cfc62f873b18c615bc6fe862718ae464c8b285d902722ddc2d091958b1237d28c9c7390e7a318439f8c5f1892167c2c38df4a31315dc8c04db98b5615dc39f873d0e7615bc2b2831b062207042ec83e31b7211c43214db9a31236e28c8c6b91b35462639c873d18c21cec6318317062246228c7c32d231b15d43f7888f108146263148239185936de6aa81af1b6d36e66ab873906360c448c48db8a31707ac0ab5189838206bc5db518787ea389a65cc73f0e7a32e42d88cf2a30b009c07450f1877e06bc0368abc8eaf223c3ab47af8f5e43c41a25183804e00128c0c73d0e7608dc322517f8e7214e42b9517d8a0a035407c517b85ba036408a515b8b321aaa598c4f10a2e4512591d15522b52c86590829f05362c8a590cb2105522cc28bcc7350932145c2aa517789321cd412e82cd0cae0bfc34691470fc945d61918350a2d310e48b45145a28a03ba8b9c3090aba0452069c0d3000945062aa914108c545c62aa871b227a20ca8b3c1230a0a459a8b7c7c90451228e45188a5112945b609182b105b20c7a83fc313060641fa8b5c61b0b0545a6199838aa2cf14b42b95151864210cc296916322a215cc1cf84b1067535266a48d4b063d4596199850707c5182639f8608a2c713fc280833aa2c30e7c208515f8fc60bfa846c575211a06828aec5ed0bcd454621991510ae5456e0ab8190a2b30c8419c51578272066a8aac129025606428a9c6190cdd45461b68410a29f0c8c002514d8c3a19b28a5c7310e6a2c528a4c753107d2e8e39887351745451e3a68884a28b15543c3889910691f0e44c87c2a2730b1489c51438246143c07c5141906a44fe44c882090771d4441d85548f8b0aa43e248198ab210423e2c4f90b6e06ec1e887c5107a206289ec8a5114544e614c825705fe44e4111513b85fe44e63e488990fc544de25b86a8a26b16a42eb51338b3a1aaa898c5a90ba934ee10782b5027234f469d831ea25f083c15a8139038136f66de8dbf063d44b607782290f1244ae44387caa25318742c151278272449615a8238a2470ad4107831ea24310e41998392a23f16a42c1511d8f1a0bfc3a887e8a2370b641455119825208ac0bb813e8ed31da4448880aa1af15d486b8148a22f012c3d5876b90fe1daa3eac8a50fa9445644c8786a2270bfc43788710fcd444643f8892904f2294413481b914a206a887c7b910af223c42b50bda17a0e6a886c2370281442e39f873b0e72337c2ee8cd8a2131cec5d58c00a20f15bc18e831b0115441687483428fff20c43ff510388ea02ca3dec8450e8b1d143de5101839a069287fc1d5034943f60a481330f4f43343d347c18182026a3a4c7490f8143ee3e0832d0e921fda87cc39d217a069287bd0b5068543d63a487aea1e71ebc1a390f18e922002877c8910ed143b61fb90c0a1d71cfc39e859f0b420d4c0ac8343029243a63ff88310f59439e1a98359066e3852872c61b0c8543068608574901b21fc40647a58e921e9286ac73f0e764352871c13521c343343dc481f9062207a86fc575108e2076431881ca1bb0dbc2cf50db83ae068286cc57521af1ea44488842a1ab0f642e850d382c204ca868c1df0299433e1fa8e24a19b223c3ce50cb911e1d7a864c7470735431e845880ca18b196461450c38cae3372860c8492153429c1ce4bab8e7e1cec8548baaa147211485150bfa15e0cb285ec7bf214f20c44084747902215d43a38848a107075c8539082a1770fd485cc39d216f0d1c85ad09d101542ce1de90b187360cc4857c809215b223c3f750ab82b20522854c73f0e7616d42db8c2297572eac2d88ba8a14f1eec3a187a9029142961de8330a14718342ba50a18aea0d1c84fc843213b22443fd47bd8f7a068a84dc575211a069284cc87f0f79425e3a29095908a15d2849c5b50b6e33d2848d083211f15d4846c7bd211721fc42250898f76421e44887a8a10b18446fe508383ae0692840c3f5073941fe09581e4a0fb0c6c18b814f0325) (ReplayFast.packedGroup 6 0x2c24523831b0622071c09e47fb8e721d0c11b8c348fdf1ce43a18c3518062c2439d8cc90e7e330c2b7831d063604e40c58bc5011e280c56a47a98e7e1cf40bd85a08e871cf439d821d18061cfc3a186450c16167c2ba8353043a1cec39e864b08b621043a087ef065611c46f047438e8642142ba474390861d0c3fd87a910821d043f7873d0e72331c39d8cc90c52343c1528c030e7e330c2b7831d063616842cf8159031605ec1a9808f1baa2b540a4814b040a0cb48bb8e13068a0dbc7114c0386222c2418d87390e7e330c39d8cc91c6a16cc0e38bc496ef15d4863839896131cf439c8cc70e7e330c39d85d9161244bc2d0919517112c2639d873f0e722924523873d198e33242b7831d063630d461686291aae2c242e8813f0b5216ac7228b77180605e40478d2f15aa312e03691831aed300e39c831b0612079c6ea81d718052c2639d873f16121762624c32d231204c2616c73f0e7a1cec32285770ba12ede3a7886e96ef1ab439c873b199215942ae831106120a442718c6f0d7232f2584c31b06220702566c31b0622071a501c5b3005e3552444cd231a420d6469546399112169e438880285f31ce439f8c5f0c723124215873d18c2161c39d8c6305f22edc2d9872f03fe17dc436874d0efe280c5848269023a128c05d42f98e721cfc62f873d18c218e4624858705f21cec631831b062231743148c2d159a312c2d88e3503861cfc39e81390b4d2b3656687390e7a318439d8c6318ba18a46168a03161209a439f8c5f0c7231242c384a308560be42b7856506360c441f581cb064e04b409c836916ee201c10181730f6f1d4c3db4c5d8e721cf46308a03161209a462e873f18be18e46248587094610ac17c873b18c61cbc2b785651c7a1a3c2d8888918961d3c4018acd1a5a0da2566c73914062c2431c8c49000e002c8cc8acc9407280c39c873f18be1cf463086391892161c25182f90e76318c397831b062246946dc8095185a0a94131868f1106072c3a5812d22dd36e650187390e7a318439d8db918c5469662e8a030e721cfc62f873d18c20be439d8c63176e16cc71e8db98c5202546164c5d8e7e1cf431c859f0e721cfc62f873d18c218e4624858705f21cec631856f0aca38d42d88c4b07d611c4501c7390c72280c19c873918ae15942b782f90e721cec631873f18be18e462491a50b620ca4708463985f21ce439f8c5f0e76318c31c8c4b0b6237e231cc2f90ade159462e87390e7e317c39e8c610c722ddc2c4826705f21cec631872f0ade159462b8627093e13d434788830e9620842318d2d864e0faa31cc63905f237e262ec33307d518e617c856f0aca0fac39c873b18c646a439e8c610e5e0c9c1998c570c4e127c27a86390b0a1a3c441874b1042118a31cc73b0e72318c1998c570e7a3184313873f18be18e400385b3176e0c6c18b819b0272192c2f68e368c730be439c873d18c21cfc62f873b18c615bc2b5831b062e18e42c2858916ee31746968393033616cc2d88bb7189604e41998c2d0c9618a46974c5d8e721cfc62f873d18c218e42c48b7700322b3462e8c4b0e721cfc62f873b18c616c417c831b0622355401981c7176d317639c873f18be1cf463086390b122ddc00c8acd05f22804501856f0aca0c7418883eb07ce0ccc6dc8c5d176e00bc59791b581f246ce01580049b731cec39c8c630e7a318462b862705f21cfc62f831b062235546ab85b30c96466c5db4d0d80fa1dcc3a6877f017918e617c87390e7e317c39d8c630ade159468685b1189646a46dc863907d546a639c873f18be1cec63185b3176e0be439e8c6106360c44133826316ee30b48cdc139039536e639c873d18c2315c39d8c630c4e1cfc62f8d0d0b662edc17c831b062236e46958d2f0c96072c09c85a09b731ce439e8c6118ae127c39d8c630c4e1cbc34788890e9e1ecc39f8c5f1a1a16c462585b3176e0be42b7856506360c446dc83eb03960e140968e3702e6192c09c8b769a1b0be439c873d18c21cfc62f873b18c61cbc6968e35070a36e48d4886d0e9a22148cd8d0d18ae189c24f868e9a1b1ce439e8c6105f234b48cd8e3506f60e147088e2106a6116c686849923630d148d7c32f235b42b43fc519b84ce09a45bb801b1611343617c8d2d1c6a0e1439c873f18be36e48d4886d0e9a22143bf8d0d0e7a318439d8c630e5e1a3c3148c2d017a466a8d4c2f90e721cfc62f872f0ade15942fb8427234b0fac6254db9840608145bb8019159918e617c87390e7e317c39d8c630666312c2d88d2d070a38d217cc6391b7216bc39c873d18c21cfc62f873b18c61cbc2b585650ba20be42a5854f093e128c2538c5718922c2419984730c42024c59782ab0dea225c060874b233221ac56691a3840a17da17cc73b0e721cf46308c6305f2189c3148c57185a025404b8b09165e047427e82ab23461d2c3c380eca3471ce439e8c6104d204743be80ba85f318e42d787390e7a318439f8c5f0e76318c397856f063a0c6c8d28b2f09fa0aac8d186f505f2099c134889716ee2c243a5886b0bee10ac2178c49159a006c04751a58e7e18e42d787390e7a318462f872f234a1a3c441888511161d2c3a68751112e21b43c191a91612047405f800723322b348d5c205085e17da8d4c73b0e72318c39780930122315c61684f5234f0a9437a51a584d2)) (q (ReplayFast.packedGroup 6 0x1a242c283270e7e1cf439d856f0ad615942ae831d063622248b481cb0bb2174427c85a90b56103c2d084dd18ba0f343a5883510d6023c24c873f0e721cbc40a851f0aaa047c17e85f715b9205666a8ad9023e20821e6cc5d09f21ce43978815112e2b4c61f83cd072e44bc61c4c5d8e7e1ce4213841d19b530fe39c912f187d2226190873f0e761ce4397856f0aca157418e831b19ca0cec1ec808f15b6047c21782050bee21ac437874b0e9e1e1c41c882119c6137426f85a90db2035c59e84fd055603b2344c5850e7e1cf439d87390e5e15ac2bb85a10ba2174c8b4919919ca2b6c21782050bee21b43a688850d12222467046898e721cbc2b5855d062e12443268669224e0be461d825d0c521a22569c629234d222639c872f062e12648938c3b0c52098c347482189de45e22a7c05b0e7e1cf439d87390e5e15bc2b585650aba0c7418d8cc70a9e0c8423883d9067233946738643011e0e4430c861b15b6161424884dd023e10bc10285f719c2338c43784ef0e9e20e48bc454f8e7a1ce42b7856b0716300c3e4854f19511f2662e88891c160d7c707454f980615ac2b7838b0c421cfc39c872f06360c5c1888309194a153c0cd8199025a08dc8c08c330c36466413182a504520a3456987c918d2047c102874b22721f8c17c82ff029e0b1c5fd454f8ad615bc1c58c0316be37d202dc73d0e761ce42b7856b0aba116c02d854f0c4e20841c58dfd0c96190c6018cef0c3221a42488b5f1c3e383c6958e3906b611fc64d48218a9e189c02d8e1308b637f439e873b0ade15948b786430afe03044104cef8e7e1cf439d8643170f15dc2e94b5f8e7e1ce45af85871a1d2d7e39f8739170e3292434c31b062e455a2a7c05b0a9e21a2549c4c7106521a670987390e7a2a4c548845b0ade1594410c3e30f23159418e8311236a026a3bac77f110e20da2a7c73d0e722a4c548805b1c2615bc2b280050182153a3a0c74f0ee9153e1f1873d0e7215ac2b7838b195200ac6c48d8d06b6345a02dc45b0e7a1ce42b7831d06360c8419c874100b6047408f8b1515be005c047405b8e721d0439e805b092a33bc2508b150a9e150c190845b06721ce439e873f1a021cbc2b7856b063a0c6c06080a7014a023c1c882f916be2b7c2c282cf040a17dc07f875590d2131e452879080b71cf439c874115221cfc6808e1307b20c9c19084f50e5e15bc2ae91b9098e016c3aa855480b7384c19083d90e82159418e831100b603e4410405b8e7a1ce4548856f0aba016c67d91bb16be149c8dec40f19b946ee06d800480b71cf439c8a910ade157428c851d19ba2d7c208805b0009208639e87390aca157441084df19f5208622d873d0e72111c28e8cef16be029404d4755884210bc66e8adf0822014400244c789ea1cf439c872f0aca15744198835106e1d543a5874d0f221e1c41088970efe118c379862d0d5a310c26e8cfb0d72132c2638c8501da363c5a280cf01222d7c58a80ff05e202ea8dcc73d0e722a4418882ab053e2d1464280d3228546de2aa88330eaa1e4407f474188b6384c1ec8327076a13d439f873d0e761cbc18d83110c4e127c231882110461d2c3a6883511361bd417b82ab05521d043258643046e15dc3afc1c10ba51d063978e231c5a355c8db839910121d043af803aa36f0fbc1f985549c27116c70991a986420cea8d2c79d0e82210642085749c27331c39d873f0bb2072c39e87390ade15742e885ab081e384c313862d19ba310c8d491a51c160fd470651a98e7e1cf489785a09c2715bc2ae840f0e7215ac7118e131c5a0ca41fa8c9707120e2c3a18dd503ae43aa8d2c73d0e7215bc2b5832706520e24654487d912221f28bbc31d02ae02ac02c9176a32b08ec3305189863a45d4056805b22ef03348b9516f8e7a1cec2be8642a18f1cf439c90c6a25b1cf439c83170612094c30c90c7891e19b2696c0c10161331e0e58cc71a5936e62cf81929a5b2b345ee8df8978b0c845e24c5d91120d8462e4c358e7e1cf42cf4bdd8e7e1cec39c8c3517ba340a687c58d174104fe094813e998f1cfc39d831b062217646168cc3846e070265ece15077a38ba5c3c589170d32ce39e873b012602443254c8f8e761ce439e8d050e7e340c2b7856b072632ac2c3800b1a5531be39e873b0e72341432b8cf098c3025c3214bdd8b6a2f7261ac73f0e7230d262ec35b1c3d30d62d885b717b1300e39f873d0ade15ac1c5859e978b11c419d4b898f0602ea59bc629054a089c34787c91132220a585c2510ce52b561c283369493462409947438e7e1cf40c185a083970c6c3a1873916121cec664873f19860c440e58bc50b6636da501d09f0ae91ef62ba82810f791fee08d912c8e8704b439e8739198e1cfc66187430b0e16246478b890fde2b543fd811f140604e461a873d0e72331c131873b19920a9439f8cc30b122e242c38c8f1612292411487c90e961df459b800700362c2c25380be966f16142b7856b07260cec23885ed1c79280e3fd87390e7e330c5848a470e7633245e285b3221a38f23fdc7390e7a331c39f8cc30e86161c647858917121fbc56a8b090e7633243148627186a32cc09c8bc51406025c59b47ef8ade0c7418d8019011d1d0e584873d0e72331c39d8cc90e7e330c3a18c350ff6300c09c87ef178a2cdc2d98e3d012e189c6594c038e72) (q (ReplayFast.packedGroup 6 0x1ce418d83111aaa071c3a68aad006a2b0a3a6c03100662c92037c73d0e7615bc2b2831b0622331c1f383e308e2192c6618cee80b71cfc39c856f0aca0c7418d8311151a2a2c0378b4301f21d343c88cb3198e016c00280271596022c3f1c371003d016e1888565063a1ce439f806f16861e4466380f915161cec6818a8d0ade00143a5802b15960f9c238805b19c91e461888565063a1ce439f806f16861fec07c8a8b0e76340c546800501a61d2c8be8c811c7a33dc35c8e450b521b723a6c7fb0e9a2b6c6ab474d8fc61ce439f8a8b0e762a3439e87910c9611c43a647918e721cfc0378b430622159465987e315162a342b7831b012e08dc3c883e7038233ba56dc7390e7e15bc18d831d011e2b743fd8d2f00da35dc39c873f063a1594188806f168603e40138a8b151a00123f1c7390e7e15bc18d831d011e2b743fd8565062201bc5a180f915162a3466387e28ff71ce439f806f16861cec681873d1a02189c3148ade8fc734bc6258d568f9717645ee8d5485eb16bc17a4787855613f437891a10d151d3656580048e9716bc2b7856506360c4401581c707ce2f740e5406f80de1d2c3c387390e7e1cec68182ab09fa0bce08d80ec80eb0aac27e8071823603ba037c7390e7e046c39e8d010efa01bc58984a704d202ea037c7390e7e15bc18e831b00de2b74060808e80df1ce439e873f1a0201bc6768499106a1e4c39d8d0309fa046c39782f305e2097417c80a301822d742918555020201d40388d1485e7220c39c873f0e7a34040378ced093220d43c9873b1a0613f408d872f15b60304345865705f2028c5ae85230aaa1f2c07e80751a2901be39c873f00de310444187e30e76340c155811b0e7a3404397856f063a0c6c05280a716ba0be412e82cf05fe2b6c0608095011e339456e849f040207f43478ba117b21614434406f8fc61e4c3be873b0e721cfc68182ab02361cf4680872f0ade0c7418d826318662c4c3a68543093233b405280a716ba0be416782ff020200f40458add0ff61cfc39c82f300de04040528b5c8ff71ce439f873d1a021d342518ca5093233b42a1877d18662c4c13187e30f261cec68182ab02361cbc05280a716ba0be416782ff020208040398ba1003634523e5c8350f261cec39c873f1a0613f408d873d1a021cbc2b7831d0636195c17c80a316ba148c2aa80fd007a01c40458adc8e9b1ce439e873f1a02098c39d8d030c521cbc441868f0efa30cc58987fb0b0a1ce439e873f1a02098c39d8d030c52087415584fd023603ac2b7831d06360c5c060808f15ba00c40e58c3916be066c09682290f961d343c480ec987315bc2b58393066602823fdc5850e721cf439f8d0104c61cec6818629055613f418d83170ff603040968d15033605b45d04c3384c6046c25380ba9713364433c8d988f671e0443887b2970f1cf439c915296ab0bfc05e87e5168b221c3bf4b158fca0bfa587c11d1a192c263bf88870ee51d4608e888b0ea22e2256fcce5012e3102412c75110492b6e39d87390e7e340c39e8d010c4e18a4672809518811f4e3a987d28f9b22943e64acb8e7e1ce42b78565063a0c6c1f1802900560e8c045917319b62b745ae80411ab9225e134868b017e22264458885907a1e0a437c1f90bed1d3e2a783cd06b21a260eb8dd0879b075c6e442f58e7e1cf42b7856b05ea0e2c2cf83cc8a9f075c6e343cd8aca0bd42a7856b0e72016c2b7838b0f9211cc64c42f58e7a1ce42b7856b063a0c6c19082f507220cdc19c83d9011e0f346548adf0e9e21bc691873d0e7215bc2ae8689237921be39e873915220d7c6a7806d1ada0014436c0271b191d3e18d873d0e721cfc680856f0ad60e44654831d011e2b7c102811f08561cbc69585f7001621ac58a874b012a024c3c38c43168a0a9427e80ec879b0c842b7856b05ea0e4419b83d90aba103c1e6454b825200121e6c54f05ea15bc2b5839106420ce418d831d066e023c2a583d90e7e1cf439d8739062e0f340cd81990d0e1d3c65285df17f6053c43783f51c4618a433c8c3310da3892437c73f0e7a1cec39c8e2d0c5219e46198e2f10db04e45c3866e8e9f1cfc39c858715ba1a2439f87391c46348c314800b18820254589468986be0fd469246879c3e0fd4714454b8e7e1ce464b8cdb15b2161c6958e37001618a4586809518710f362b7856b07221ce45af8e1f1a5638a41fa8c971726003456c42f58e7e1cf42cf832100b61cfc39e873b0e7215bc2b585650aba0bd45488ce722d2072c2e885a90b56103c26e8cdd19f60e5c70e83ff1b1e460c6b842f58b0a016c39f87390e5e15bc2b5831d06361a241e68b0922d2023c6728ce115b6047c21782050bee21ac436886f0e961d343a788970efe22143f3888918760bd4343854b04d2097458780a705f1152e39c872f0176152a343c7390e5e129c343854b961e024405280a7167a2d5417c82ab059e0bfa17ac7390e5e222461d854b0dea0bd4155868f167a129c565454b8e721cbc2a584fd0d1e2cf41348acb81222c3a444c62904c62b4c2a5868e879b1614193854f0e7e1cf439d856f0aca157418e831b06220ed42ec85d10b5216ac20785a109ba31741e6874b10d6023c0e0912f0f5222243148e231c5a37540eb83f521d5222639f87390e5e2b2c8d18c40904309443374815855603ba344c05b0a9e) (ReplayFast.packedGroup 6 0x10941e8478382321074022877f8aaa2a4c08040ed82360a74076433b8b9e0cea3bac49b017503be08f803109f603ba3aec11b054e00bc077474b8e6613d431686f4874f09a425385550eea02ea1a8c61d0db105ce3d7814a817f02fc39d8739152a2a5c00280271b0502fe39d87390e7a341402d831b062e2d7c0b980bf06a22d0c6b985870b1232ac5d2837103350d4605f8d69074e2c946bb431d83820f8c2ec40bf96be1cec39c873d063a15bc18d80bf06a20dec0468ae10e961d7405280a318c619cc6378d3100da35623aecb5f017e0d441bd831d0e721cec2b7831b011a2b841848b61007e30ac0f6873b0e722d8405f8b5f0ade0c6c18e835106f60234570804119be0d24059803f1856053c3c8474b82e60c5c5af80bf06a20dbc1d383110aca15ac2398239013d0d4605f873b0e721cf4682805b1bea16245d2817306360c5c0cd8b5f0e721cec00d8193074e2a5454b8311061200148c5907d162608e41a49189013102fe5af833d0e761ce439e8d0500b632ac215858709460d441b3880310e21e0461a8d0b0e962c5c13480be8e971ce439d805b0e7a3414655858706a230d40608d2a86a31cec39c8cab02e61cf439f831d0ade0c6c18b8007011a2b840068ba50b3e066a0b9c73b0e721cf4682805b063a15bc18d8173011a2b843d98351195630d42c3877e86a31d2c05a87b316be0e9c39e873f06a60d441b785a102b21e0c6bb8d6900261d743ef87f70f97118419747838e7e0d4439e8b5f0b420dbc1a9874b016a1cec39c87b30ade0c6c18e8173011a2b84096806d02b20e9c39d87390e7a341418b83091a96355c009875d0fbe1fdc196832f076a18ac3e58d3b18890d461a8873b0e721ecc2b7831b063a05cc0468ae10e7a341402d831703322e942c4877f9ae601b46a943518e961cec39c8a97152a00143d9805b0ade0c6c18e8173011a2b84217811f16be0e9c39e8d050e5e157418487a906a20d2467884990f06045406680d90146036c5a38c870ce633f414e877f00da2cc23c1c7a90e761ce43d9856f06360c740b9808d15c20e9c39e8d0500b62d8405982510efe01b401f8c2b029e2e942c48d5286a31ea45af874b0e721cec2b7831b063a05cc0468ae1074e1cf46828a9719be0d44052848f16c201043bfcd771ae619e46bc474b8e761ce454b8a95000a1ecc2b7831b063a05cc0468ae116be2c5c005800919562e943a5817b191e1e0c1a48b13029e45dc3bf47838ade0c6c18e808d23121dfe04d8099066621a43a6474b8e721cec2b7831b063a05cc0468ae1023e1cf468284a704d202ec3bf88870ee61e0c41e88730f6600245d2800b1956016c217820516be1cbc18b8309033216141b785f70e962b6c0f68c2b03be35023d9c17316be1ecc5968b4386de30d2596cd21074e34bc592c73b0e7215ac2b2847308c233a23d9c3a71a5e1cec39c873d1a0a016c18d83171a56162433c8ba51a6206642478b0a82e704b439d87390e7a341402d800717b22cb45928019002e2e9458b858904ce05cc08e84a70f6602fa592c3a70e761ce439e8d0500b60c6c1848b7d0b122e940bc8b431baa2c946bb4b438e721cec5ec873d1a0a016c5be8589174a006c58b817915c2047c5a18b2d000e0c6c18486850d0602fc3bf88870ee601ec0f681dd18551d2e39d8739152a2a5c2b785650b5e1d2c1f58b47006233220b9c26702e52df65af8bd906f62df40bc80c100392df66b9873b0e720c6c1848b7c97b31cec39c873d1a0a016c18d83091956161c61a8d73220e00840bc8b7d9ba22c960ef8b2496bf0c6c184856f0aba105c0f58b12900f0fd46b647798ef21fb4403474b863a159418880f90e9600125a1c73b0e72016c18e856f063610bc0458ae0965b016c39d8739040608145d2801915c12c960f68c2a96271cec39c8cdf00b6177c615477790e620f43bb4adb840a10bc03c40bd823a02f2565c73d0e7219b21d3cacb198e2b6c0378cc70e761ce454a8a970e7a15ac2b2855d08e233a4321861b0c32124467883a7088e33f21d3c4dd074e0012565ccc70e761ce454a8a970ade1594565847107c62b7e002802b1b052b2e39e873b06360c44661864a902b13f440a87fb0de901be191873d0e7601bc5658cc715b611c4321857f00091f2e39f873b0f96072a56ec32306e20cda56dc56f0aca0f8c1f585ab07512b2e037832306360c44564c54b0381222608e8269094e02ec444868e958713f415586f501da1fee44f878d907a1e323cdc6190b051e4639f873d0b410e8e1b8802280df0e8c014806e8ea71d4c3cd43a98e7e1cec2e943a38aca0c4418e879101f21cfc39d856f06360c2404587fb005a1d341d183a903d62b242e98ac295931594188831d01f2016c39d873915922d1c2d98b2495930c742b7831b0116016c39d8739159216cc5708c2b19be00bc0218d369593016c39c8bcb0bbe2eb2561c31b061207ac2b7831d01161ce46aa8d7503ba2b24596802f17591d3639f873b039617645ee874c955b444c2fb4a8d80b61cf439c8c850b122df23fdc79100020c8c39f873b0ade15ac18d8311061200b40e381c10b5643542e883a303d61fec3d4834d02a605e41c947fb86220c6c3c8830905161ce40e3802d0b561cfc39d85d1074e1b740f587fb03ae35ea3fdc73b0e7230ac60f919117e51e46015806e8e9b)))) (q (q (ReplayFast.packedGroup 6 0x13cc3c848638e662a4a42cc73515a520f639b886e85eb0bd405f48318e7a456a402c27322451fb639e91328d1f1cd4347468d8e6a1a3238dc7310e3501de08f80768d171cd4345407d823e01f203cc11f00f117de39b85f68173047405c40bb823a02ea05bc11d016d1bc639986f08deb1ccc37a46ef8e661bba379c7330de51e3e3f6878e8fbf20f44024799907a1e623b2c7df0ec91d8e41887628eb720c43ad481790e2205a415c8871055208e44388228f9f221c3e7482f913220ba3ebc8990fad20b6452882c909f218c43c484d90fe21623b0c87f0ec12126448884e8eb322443ac483f911e21da41cc88f109915d642485748aab20fc2aa48379072155241ac8370aa920ce41a85548fd320cc2aa42ff8fd20bfa3f3c7e705fd03f608c80fc81ff046407f407b823e01ea080c1190201345e2d68d16982f10ac60b4b258a5a2c925bec73916f92b8639d8ae0a1b31cf489b4b2d8e762cb25f5c12717d52c4e0938b128e970a943a54adb823e2b6a076c4f101d9435639b91aaa18b0c848b150c3896245a285cc12322f942d6090917aa13f09cc89350979886442a047c127011d02260938088810f049c043408d824e023219bc321066d022e093808a81f3048c07c43af864a0eba303c73f0c0d181639f86048c071cfc30146018e7e180219ac32106690d3e191834e86970c8c1a5434d86460d321d5c32507550ece19283b282a304ac0a841538256054a1d6c32507590ec619283b0a11716ac86a470b8e761c2a355c73d0d550556095815482af04ac0ab472d8e721cb2354c73d0d511a9e39e86a68d4b1cf435246a38e7a1a8a09ec129027904ee094813a828304a40a0411582420452395c7390e551ca639c87288e4f1ce439347258e721c92384c73b0e111c1e39d87068e0b1cec382438f824e0e3a56ac32115a91f9615d91428f6305c417f87e5110e1ec23f5c2ff0aaa45243f5505d82c206c46bd47e185fe0a143ea87e09c7b1f8417f4e1385fe1fb43f54dd58206018a6cccd2b1f0d336e0138cda9b23185430b905c90c311fc26590b8883315d484588608827075c7a441ef8832156c20941e983d20c140f74d8d877a0cb2601c45b065d1d0e3a18c0297f32fe46218b309b1311fc7174d7ba34a04c2585c73d0e722c2a5fcc2f90e7a1ce45fc4d798e7a1ce402d8cdd0b0e325a67eccfd07ea35c26bad0b5073935a68d783429abb46b41964ca5815619a405643518e761ce41a84c7198e232ac6524c7380b61cfc39d8c72994b1cec39c8ca498e731cc3598cd8991b32ac6464d4b9c4a387c7138c931a771c3c02d4d2b82064612690c06d0091345e39d873909b6187436b4d0f86b21f2a628d11702991db6418876c85f31cf439c8c5121860be2628c6530cb23142649c5ed1c41324633c865e97031cfc5c08c930b1a16246484c938e7e1cf466b858b19252206431888096cf1cfc39e8b67181616246044c4f80b633742c48b9297f3313c6684b658e7a2d925c0c73f0e7a2e025cdc28b09b61b5a5ccc15921ad2e0e713847f1c8d2dbe6878dda96db1cf45c14b6596da2fe45b7858716c92e0e5cc8b9b0b0e2e0a68ac73f0e7630242d98c0c9a1f11fc6e44d0d868e341684e87ba9a0306c40d14cfd87fa0ffc70e4cf7877a4322679c4cb1b1d2e7e39e873900b633ec2c48b9e98f31cfc39d805b19ea1acc63c4ceb868e179c64e87fc908b183c37285750d8644444224c3b8e7e1ce461d4ccd803e1f2264ec87f10c11e76447879d02611b16309870f0d89224e8c683308d8b1b1484b889297331cfc39e8c9d19e616345cc4b6d8e7e1cf45b6413782c204da602ccdd1816177466b4be98e7e1ce45f48c04989f313c32a8ccc98b31cfc39e8ceb0caa3162676c7ff068d2fe62c4858b17f12dae39d873916e62dc43588b6a96db30845b6858d17ed339e08180b298ef310c39f873918e6177463b4847908e15d2671d0d902952e3e39d8739181e30345c6c6b30d6243e25c0cb8d171e161c5c04ce18e1e17a2598c73d0e722cc25fac73f0e7a302c604858717e92fa666885dd19952cc65988ce10caa194c5f44ce18e721cf459882f90cae306a66dc10300d1217e448885e99ab0fb41ce4cd383ae376a664d0f30299331e86c814c9097212c2ba4843908615d2659c6131c0132ae35f86b9017d32a635e86b7017d32966388cd50d66334a64dc3b5219132661fa8e20991f0ed41cd4c8d98861ce488586b319a931c639d873918e231dc3588c7498d71cec0e58c6d0d6231aa60fc3bd1b112fce39c80bf183e1ae45f94ba98aca157426e4ba79752176c5d34c878e72321c5e5481190220e62644c19d0d663032643c73f178e17745d34811902220c43df8c8183ba0682637c1dd0349318e1ac832c98bb17746564c4ba17a0692622d0bd0345310e2f085df00b5310665d8cb70b662f0a61fc575213e0d0a5e0c1cb0e7e1cec65685db178216cc6574c3b97ea325c2ee8c90987332345dd85b3191130ce31b8582982f1cdc101858b0bed2fae108808a97bb179c1cc8bd9a14e21925bec52f0e592d7e29a849096632fac8628c168197032c04f438f88860864046438d871a15a41c74b2d857e1c22592c43122c12c5e21c85010ae52c4e220808a95c319042848706952f08440e34a9385561bca401c4ab0a6610cc2b947b38b2e166401047918652) (q (ReplayFast.packedGroup 6 0x6d48894d9988fa3f9c23c8e7308fe3b7c0da90951b322034426889088fb36b423c83c51fce39cc23e4dad878a3f9c23c8e7308fe3b7a69cc59f18b310d430244799fce0c9c69c847918b2058c8899095108606d4406887d1dc60e648ee85e1039a45a43304c59878a3f9c1938d3908f211f62ba87ff23ce3b7a23cc47f08f211f47f88dab1b5a209484a8d99213220340ee839907363cdc1f684bf18b23e1a69ccf83036a34e40b18fe7212a20341cc83ed069a0d4c7718843109217b48ee91170b253e0e8c48d392226058a69cd18902c60cf41938fe7078a4254421870d101a212443e91e91dc645dc39a867f1a722092386d09510864264406884d10fa06840d181cd0502055c11d86610e1a17842ee8f830739462623a917507da42544069188a2e71ffc1a25113908615d484a887d214e4264426839b0342068c2df84bf039a0a04371815722e6169a7f3c16303622104866813102b206c484a9099222606827c1c4bf0b4e1b8c2dd4da98bda164a6d3c17f02a518c615f86de82cb1db43df416382c63e0c8fa86ad03ae05944218575212a217c43e90a7213221341cd83990342069425f81ab036a06cc14086310e6e176c330823f047a0a143ea8d391c79059623a857523fa429c8b0839882c73e0c356816523ea0ef411183bd1b4e36a40eb847508fe11e423e8fe7104a3fac1a7837b02c639ea195c353065547d60d891f31f0705948fa8fcf077a15d484a90a721323e0a8fac1650362475e2ba9095214e426442681a1074622421e0c47f23ad0e8e1de900282cb1ab41d191f5078205948fd91fca3ff082c0f351fd83ae15d4853839907ea36628fdc327044505961e081d708fe05946ccc575212a429c84c8399073606941fe84bf0502366479b51dd8bda210c2ba909510be429c84c884d0bca0e6c0d285b90e1a12fc14086e30b4d059623f8dad1b5611f423c81d7064e0ed44128ff115aa39f40b1c843212a435c843909902c606840d98164904b210c84a884910be426442683648fbb1d240d047d986e2456236ec36b06990f068ee81d7064e1ab44218575212a217c8539099109a0694140822307320e6c1f683fd097e18c42f683c10db70dbc1a646318b721794371870d0b4f1b742bb86da87833e2c6958f3a8447075c84a9099034206cc0d581a50aea207c420883f1086217c84383c10b6a16dc2f385a70bca0e5c398845921ae053414282590caa1f743ec87d5104a44ac71e82230aa618c423151f98cb217928eec47503ae210c2ba9095210e217c8539099034206ac0d991db08fa11e48fc87370bda17bc2da8db323ba0e6a8fcc5e50cb205328fbc02719b634ac08184d900c210dc20751f5836247ce84a909921b547c60af8130a3df280c8f351ed83ba42321d1c3a31f9947a626283f907390d962f683650b4e06ac0d9816e9f070e641cd83ed07fa12fc7c18f3282df0f040b745a783b61c642f243658bda068c0d085bb0b7a0b1c0e884f9053e05be1dc87eb106e1a042d3858f0b2205bc1b251d3834211fc77783c5112139ce1b7834d07da474a1d1d1e903620e8c2ba9095214e426442681a111220ed473991eb88b646a28f3c3f5068d39ce2ba881f1086427422c8397068e4012452c3f506810e8e2ba83a306de0d341f688a491230e642ef85bc874706c484a9099034207740e681a3050215d442090cd214e0c9c4488007026205641d148919ce622448f351e988fe401423a81b123b645d41a783ed06e215d484a8841214e4264866839d0346068425f828103ba479c6958e739f3a45e473951e79e9245e473051dd898247740a651e58f320bfa8f1d1d507da336a8f0d0890341477e14280ff0f321f720b2c3c1077247740a6814b03a605943f551dd847e08f43f54f5f9f663d7c448cd2b1122336a8edc36f069d3e0e62c8f82a3b3280c1a251d7a3aa0d1c80951d5877a2dda8e9c8a50ae947462d1859f04f6473e25686a6914b429c4528398a39b467c43551cb8642160a8e4c0c10045471e8578398a38b094c8e1c26f015947060b390d6a37f0d4c22d9158a37b42540ea9099034146ee0af90d6a3730cc4226839aa36b07540d051af86be0d128d6c15902792b4e1da91a9066e116c1a98ad2a35719e431950b787ee42dc1cc51a7820601828d1c287234508b61168177027d468e144831ea33312ec04f5195846205028c8c883233e1bc28c5c17502a54626229839ca2fb0f148bdc06d007145e60d8916ea2ef197c11d815502b216542c883530b6a2b0e561834ca2e71c348ca516f82da04c28b4c23b02ad458e0ac8130a2c30fb48ba4b1583f22c528adc7630f7d454e0ab8155039a05648a4c1a121c204c28a1c61b0df21b7a893c7a30f7e449a85fd0bf073144de3f9884d0b7d44ce3a491278262448e0d0911782b2444e0e68152a2170c840025107864245aa879c679108621f432f45f58bea06ac2de478385a61e0a66ac83b1155316666d8d2b039a0a040d24b37836a0f142df4ad38cf218bc2d8858e95870fb41cc4a9387320d4c452c3b5066d2266094916a912f0f141cc4891897e33521d1d00307463a1a447c3f7068d22265db8836874703041d14887823645123c3c7330f0d0e9e08e83a6902b046c40a487f8e662cda43cc735112d21de08d8ac290e3316402d486f8e6a222219dc32106751dd608e87748f23) (ReplayFast.packedGroup 6 0x38323e4c73f0e7647a41da921507ea1f247078ac91c7616a42e847c98ad615bc1c4855d1002103c5fb87c916ca47e45fa52158ad615bc1c4855d1002103c5fb8e0b077e422a8f4c56b0ade0e242ae8801081e2fdc8f492030b52485290dc73b0e721efc84c90a7212a0e6c30584bf0dad48562b788010e7e1cec2b283e30ba1480e7138e1706b238ea8f4c56f0aba2004207873f0aca47a45649203171e0f8c0e585db17fd480e2b5856f07121574400840f1c3e2d945fb87c923f347e43a74ac98ad615bc1c4855d1002103c5fb87c907ea0d645c78689159247e60bc831ca3d315ac2b783891c16383c1fa8bf51af20e6484b91e3901a1abc84a46b58d6a1aec05f431d8e7e1cec2b7856506360c4418e4bad98762e9e5d38baca1170c6c18b83110612354c6a783591a9130ee621873f0e722f1c2ee8bca9593054c3a74801a3c62b242b5856f21160e242d583250e7e1cec18d83110ba617440d383b5038204a42c1860b10022fdc0a9874f0c1642325b2cb6518862e02400c311063607040d3856b0ade0e2440087c917ef1cfc39c8c3b18862fdc2ed8bfa900305e40ac88011ba21a248eb480182f205644008c432119478e84585ab0e7e1cf439d856f0ad60c6c188859f0ba616841c5818b038135ee0d78d7a9b8f00a41928004959315742b78417005216ac192873f0e760c6c1888ac90ba5200640083cd21192006400874f06b2371c8ebd1e1029120061a187f9100242b487a91d7065a153a8ebc149065a371a6aec3591aba0d0a8eac5ab075d474e13886a8a0bf022c04482150045404e07c82b7013d3ede2858fb3856203e27cbc2bb038d3d7e10686049daf07a476ac1eb04120552752c2e7022938261b691589c0f17b488985bc95a70ff40ee8d8486cb19e42c8416f82c605bc56983649b0f0d4c2d14d85a12a42644068c9d24792b4e0bd8ec7039a4892448c2e1104b09bc129471780d2018c386c20b011d178e0eb922a86cb486c1b28ad3212a42640d081b51ded0d9684a923f101a2b4c0e681d71e86474c1f68f9686c711fc1a3422382f2054a0b7cad3044605bc84a880d0e1a06d41b2836307320fd476a43638aea1ffc2f183bd06c5178e1e0921486cb1c340da9095193a20342f1882507da45d423a836523ba3b5a1b2c3bd1f6e36146c383648bc7210c43e9095101a07340a9815702b208ec90183990b6a0ef484a8c9d0bc61cc47db8d850e2d1c3684a880d109a42640d08891077a3e8a1b1c3f51f6505be5698223212a327440683630e1a05bc41283f523aa0ef4813416f86c61c340d981ab108621242ba87ff212a20340b181cd03b605bc1cc83f5204e425491f91e31ea105be8f4815302b205e40b783c188fe479a1b1c3c1036a0c8c84a923f02c604a4921416f877a16d4704905f1c0e3a946d4836302dd1c3684a923f109a203484c81a103461c340e68891050211fc1de8f5e87830c8c4218849212a48fc426880d2132058c09481a10e1a0734448847502a60ef41a7815906a636a48c18f628447210c8438163025a1ab41e08f9503ae053411191dd1f51088e84a909903ae068464e83bd0b6a47e411143c195a6404c1e051d5a3ba40da809c1d72456058a1e0d1d707820fd480243c18aea1ffc8ea83c12025475e84a923f02c604a419191d7036a490e9218004a3a70e8c1cc4f9987ea0e62767c539081d2b4e5698163064204a400292451f32069c0da813d02b205ec9238ece9f3304a41908005248a42542ba87ff109a203484c81a1039a075c4488ec7076a0cdc1a9836f23a622947cc5245a12a48fc426880d2132009c92281a7036a04f40ac817b1d76491e0eb90d6a48b06840e681d711223b1c1e28eba95a7425491f8163064204a40028ad3036a3b44921c0271d792b4e84a884d101a42640d08891078a2b4c7685241a33e457a569d095109a203484c81a1112248fc420883f108621240b183c515a548fe64e880d21320ff40ee923d904a068291dc1d5245548e6021807aa46f1674323523585ba0a2a8d6c1a7235948ce10781c6a4630ab4145522f856a081c18f522d8c821b7a886c129221942ae0d081a7215604f2915cb99244948a621d8608a44f0dc40cc5225827a488e0d3908ca4430f141de8ef6a43f084c302521da12a15d440687ff22d1486e1de8f82a43302ac2578490a42f3d3c1ad8e62a42b47547d952138182027a908c1a70345483e1fb8398a41b030400f520b88fe0d12569c32115a5482621a834c9d8f05ec0a94d8d86c23632569c3b5235211c42a580271d8e2b4c7614f9799b63e5a903c1b5007148160c5837b0b451f763ee8812904b0e642da85e68e2f0ef44218849212a327419e85ed1b5216441a984a3069a20941f687170bc5480e1f685e1240345d423a8660a3fb0684433c74910cd47ee1c29158a3eb1b7c36c82e516f946e60a79152a3130ae4385517784e21a9a624c35302b231228b4c3f715272a4c1a1511788ea0d12561c3531585444e42b88409fcf058472c447d86de0cda0b1c16308fa3e0e84a8575101a1fd48dc4e73889a0cc26d6c22f0c8d36661a9834c88f306d476d416382c611e233fc181048a055223ec163077a11e67f38fd686cb0cf41de870d212a210c84c880d109a3274424887d23d245dc33f836482c711f40b183f516ed058e23e8d9902c63f9c23c8e731dbe))) (q (ReplayFast.packedGroup 6 0x15942ae8311213e1fbc1a6834f082a029c8c180f901311fbe39d873f0aee174456583d91c5a355c06f8b6502a6055c2e981a7076a0dc43f78d2f03421efc3b190a700720e6403683ed1aee019e03391748cd32b2c06f8b6502a6055c39f873b0aee174c2e8873d0c422f84334909f069e0ccc5b98c2717ca18ac6094b7396e62eb46084be18c421cec39f85770ba22b2c06f8b6502ae08ec0a985d30c16427c7008b430e7a1cec5f08be3184d2f865a18be117c719e46fa4be18e7a2dcc6088333108e0d3c44084750cbd2dce313862d17c52dae5a1873d0e7230a402d831b062e2dca5b2c73d0e722dac614805b16ca037c18d83171bc22d0c6fa8b738b12161c5b9922717f52dae5b28b6b1bc21cec39f85770ba20f641da85d3034e48546f84b6b96ca182c06f8b6b225a2f848ba834f186e378439d873f0aee17442bf80df064615bc2b2855d06220c241ec841509ba460c1478cf317de1acc60e4c379c2e37745a183711c7647046994b6b986e037c5b2873b0e7e15dc2e8857f06461cf439c856f0aca157418d831722ea2cc4339834f1c2a391c6ed837107b22d0c6988199082a38e40b3918309c62daa61bc0df091e302e702870f1c012fde1cf84dc97eb123c8ba4be9891e0d3a5f0c6690c3d2eb63148be0974f17442b7856507c52d961938acb8e7e1cec2bb85d10ade15941f1857f1596037a56fce3b0e1e38e2565c32315bd20068c981308f93210c424859480cf02a403340df81be1cfc39e859f06a620042b7855d081e1cec18d83110f922b2c3d481c10bb221b41da8b65171f0fd45864b659b5e06bc6a74b0da1ee0e62565c0df0e7e1cf42cf8801161a0e143e485a102b20d4c2b7855d081e2e3c5b28acb03ae1cfc39d8d411a3a0d0c3fc87fd0eae4264406801107320e741da8033097e17440d185a9191a3772565cb6501be1cfc39e859f06a616840ac87c910022c341c28b8f0ade157420790eb15952d9606f873f0e7a167c1a985a102b21f244008b0d070a2e3c2b7855d081e0f3490d8b64971f1cfc39d8c4307ea37246918d4f02921eb43d5875b214e426400881a1034a069c01985d3073616a46559186900f0ff44034b6783ba075c6b14b65879a2e3c7134b0d8e7a1cfc2d0859f0ade15ac1c5818b06392b2e5c7921b1bb91f2606f880106360c443e481c11002037c3e48db10ade1574207886d035e3542436c73f0e722eb23e4ce1d0e7a1cfc2d081590b3e0d4c39d87a91b9a075c0a487ad0f561ffc84c834508ea0da42e98577159636221b4c1a70341037e400856f0aba103c39f873b06360c443e4832108560da406f85d30b06069c0e0860b10da088c8f98dcc90db3874714856f0ad634941c8835f17ed037e400856f0aba103c18883090b5221b42e380df187606741468c7681bf20041b485a91c6638a42b7855d081e1cfc39d80df17ee2fd48fc858700b6489461140df900215bc2ae840f0f920da46a8886d0b8e2c342d483210ad60e4400c80df00ca009c6c74b0d8e7e1ce40a9813d1b9a36c40eb81af174d21b640087c906d216a471985771c5238742b7855d081e1cfc39e873b0e7215ac2ec81a7066e0d4c1c8886d02a637340eb8b67034247e43dd909d210e0d140a684750cae19b4717486d86220c6c39f873b0bb207040ac912f02f230b46e68e2d03ae183c86b40df9c6638746b88cfd03ba037a3afc3b50bb10da63e4832106d20ff41fa8d6d10da0014215c73f0e760c6c18881290af61d7a1b4c56f0ad61574400840f06d22fdc1c887c906421cfc39d831b062210ac58685a90ba6070409485830c3a12445f481d704462dba586c42b03ae15bc2ae8801081e425c2b5836917ee0e4439e8739161a054c3448ddd2486313a586c1dd03a215bc2ae8801081e425c003801900362d94921873d0e72016c66e8ad9161a10bc603c07b04d2129c3b98bed968a02f25b2c1d7000e1ce418d83111c8637742ee81791ab607046df81af179510ae3e4856f0ad61574400840f06d22fdc1c8800706421cfc39e873b0e721cbc6078c09181a302c2158b670be6006400d8ac5160e047c13484a72436037c5b28bed053e0b2c5aa4b6593660c84188830905020a440d280d30f7e2c9c8538d5b00620e6206fc73b181a1ce460789b306220c2435986b117da301c14880df000910ae2b7855d1002103c2154369900215bc2ae840f06a648ac1fa836917ea10ae5c7921b1c750da691583f50f920c9c2b7855d1002103c84b8b650d12054c1b4805b186e48f21b4c5af0e7a1ce421585dd107a337443984a30fbe0da400382f4a47b38ec188830924792d962b7855d1002103c84b922b07ea0d4c3e48b6506be35e42ee8c371c86490e35786b12181390e39f831b062234cc0eb8ddd02f2356c0e08dbf035e2f1a665c3b516ed30de39e873f19ae294c190873b0ad615742d485d3220e160c30e912f092230dc66586290ca6390a915c3530f920c842b7855d1002103c39f873d1c3e48ac5fa8d79079a17740958cd7248616a488385831c46187433c8e24a4870c441848e27247b0a34639522b8e7e1cec62191f90b0e016c611921b1c4e489635786b32135486e39f873b0b5217442e983b5034e485690d81a0a3f3310c39f873d0e7230842ed8c288f9315bc2ae8801081e15ac1c48bf70f922b228f4c5a911312b267148e1d06b2) (q (ReplayFast.packedGroup 6 0xd462d4857705ea01bc1a980df039a1cf439c8db517c60d445c0431d83a215bc2ae840e85eb01bc1a98c3480df037c39f873b06360c44184806f05ea174c0e087a903cd0bd6037831d0e7e1cf42cf83850b4207445a180df0e720c6c18485770b52079c0a7866f16f238bc719870f05e92de639e87390aee1cfc03785a101be0c6c18481e7029e19bc5ce873d0e7215dc39f831d00de168406f831b16860c240f3814f0cde16a45bc8e451c8e461c6254b79863a01bc39f873d0b3e16845bc912f173d01be0378df48ebf1ff41a144e399c238e218ec0df0ade15ac2718b8d06462dec5c4875f07da45d41a68393000a037c18d830903d60744027831d02f2309c053801c8ebf1d7c0e8806f09c638a46338e368ebf074403784e31c521d7c3f98e0f0e7a1cec5d385771806190a633c6110fdd1d7e06f81cd0e7e1cec84c880d03421d7c1cc4c4b8c1a1fba5c6c06f09c62e340e88686971b01bc27181d11c52037c0e6873f0e762e34616c5d3185a17425c6c56b0ade138c1c4806f03a238a406f81cd0e761ce42ae85a9081e38ec64b8b8d19292e766598c1c970f18342ba44e383a20c743d48b8886a3053c337406f86220c24037828d03a22e746f8406f970e01bc0e880df0e7a1ce418d830906a2381427181e7029e19bc6f8860b1839138e1a881d10aca157426e84e2970f01bc06f873d0e720c6c18485770cde09440f343a983a2037c18d831106122e1c1d485a903ce053c1468ba918d10ea639e873b0c3219145c3858503a2037c0e6873f0aca15741d485d1076a319c63d84bf09ba0d441408c4b1be131ee39d86190e720c4418486d7051a31a62718e0498cf04e483e406f951a2e740374c6588c21972627c1610262308e3d381488fdf037c0e6873f0e76212c5bb87490fdd01be0378e470c2a15940e8855d09ba037c0e6831b061207ac4258749034a0a046958d9a973b037c0e6921a951b07446f8406f984601bc54682811966423c88080de951b32cc0e88b9d183a38bc33c870f151930b61da81a70fbb1f741cc4b9d99662e725cfc73d0e7630b4199864a973b074406f81cd109630743a48e2d06d22de639f873b0bb20ccc6774a8d83a21cf439c8c85195230746f8406f80de308a271cb79151901be2b5856f0b0a0e245c480df16f60c8c1c986ad03a215942ae831b06220c2400281eb004e016418e829109c603e40bc8b7900dd2e2660880de96f70c6c184812b03cd2a365468cab173d2de639f873d0e762de465586b118fe320c2c48b7a96f31cec63c8b890b122e743598b7897131cf439d8cf90d6631ea037c06f186e03945c48d92986f1cf439c8cfb19563212614c159184f0c6c184815503cd2e9e0e8873f0e762e9a0cfd08f033d308e35681d10aca1574188830909ba308c1468c2698471ab41888309051a32ac39d87391845309e39d873918ca32843598c9e984731a43588c66983b15d442590a70e92037c0e6873f0e7606840d281a71956323c2ec4c1186360c240f34c0586220c246024b9b97361b62602c3511a2e0a2a5fdc1a717e707348464bef86b230fa5f2c6790cb52f8e6dd8ce11b7d19a60d781a08857118444941d18b560c9406f831b06220c241d481c103d600a42a540df83a216ac33480df064610ac2c14be18c1a32425b9c1df02912dae308846108b12d964bc89830bba257a0edc9cd0bb6270a0e8c1d103b60c72342c1d70291076e0ed80df064619a409486849597426440681a510ff310c1ce48698252160a3f7c75f03411dde0d385d88ebf069c3af46e984c621fa373d19f106519f686a877715b519768c6832e83b7076c33e44c9a1521efa0edc31103a20c5c38786e91bfa076c11c80bf0d5a0c44184828d0e7a15bc2b585650aba11cc26e8b73188631c420a8d2b1b05076e32681d101be0c5c18481db04a61ea4356831106120a342b7856b0aca15740a9817907260d341a78415015213748c28d8283b7037c19186690252160c356831106120a3438786130aca15740ab84dd09922fca0e8c67d0dce197411d81d103b51ba603780de83b71c3c06f81db00de38b232ec1570cfa1b9c309865d01be0c8c334842b0b061c3c5b584c99886075c26446e781be0c8c334842b0d0b160c2d48e0483a319f432681d08cfb380433490c701bd197606f8b431be913262d48ddd099237322f9d1f90e7e1cf439c8c0483b71c3c30980df0992211c1f688812401074606f83230cd210ac2c185a9168607442f98e2f03b638ca2f9c0df064619a421585830b521cfc39d85f31c8e183433c884b108e21048fc8749110220e45bb865d076a17640d381a10bba163c1a983368be71cfc39d860f03b6344442587490992310c8fc83f9034a1a1434182830be61acc33dc5db184517ce397805b017e17cc2f886e70dd21faa264c575214e212c3a4873f0e762ddc1ce83b5195648442ec41db8c1e19e4387865d1102211a0e8c72f1a1638a471c8e3b0c261c3c423805b017e220437386e90cba198433e867b08ea45843099095193a15d48538b77073a338421384c903b607443f546698cd21cec39f85770ba22b2c1ec8c43076a182c5bb8df08cd319a439d873f0aee174456580df16862d940a985d30e7a1fbc5d68371066621a43254bad88e245623f7c73b0e7e15dc2e88acb01be0f645b2815302ae174c2bf83230ade) (ReplayFast.packedGroup 6 0x2e0a17ac56f0aba0bd4305840f212a42642c881a085eb1cf439d86430b0a15bc2b582f508e20e222c8c06f06360c440e38c3a85eb0a4439f873d0e760bd4653859119450bd639e82910bea16442d882f5191517d6037873f06360c440e38bbc8b230a4439e873b0c8a01bc18d83110b1216445df919b1709164639e873b0c8a01bc18d83110b620bd45dd919b16fd0bd639e873b0c8601bc2b7856508e20f82148c29105ea15bc2ae840f00de16142b2859107ce17d22c8c59107ea37a22c8c06f0e7e1cf466b85ed1bf10a461488e0506a60bd432d864f0b22182c32f90c71c0116462f684e3212a210c4068c9d109245742c881cd02b2054c0eb83990d030f146a0464f86a60bd432d865f0c9e38ba32fc6150bda138c84a8843193a212443e834f22ba164423a81cd02b2197c0a9814502de373232dc06f1bf1193e30e90c68c5f01bc18d831706220c2472081b11b790d7642f85e685eb0d741a9834d0ade157420a835d06460bd425f85850b0e163437682910e761ce470285a706220c248c1828a8a3736dc0d881b51a790ea6155803122890d762c285870e7a1ce41ae851b0c3a19bc1d4806f0ade159412883e706360c240f3835300de1cfc19b874f159a2eac5ff451b852238121aec29106a616141ae92031c8e456433c84711c890d761ae857d0c3618bc33c8dfc86bb1cec17a84bf0e721b5c6f485790c5e0d742c3805b0c9e1a0439d82f5097e1ce42d3828109460d4c2c2884b108215d43a48857214e146c32d81a3066e06d484545f586a60cdc564451b80b6146c037872f076a3e647158d090b7217d42de871909de0aa43f5462f8ade1574207858700b60bd428d84a305221cfc39d872f1a2238bc71290cf06ba439c66c83b509de2f7441d82d511561c6a17ac58700b601bc2b7856505ea193c375862f1c4a0d6470a832107ce439a317c6eb0b0a0a441a9806f0ade15943179203107f0f9c19b462f85ea182c39c873d0cda19bc37585850b0e163437683530e7e0c6c18b908504a2029c317883f10fe25ec8c0819290ff0c6c18485830daa079c8fb806f0ade159418d83e701160d4c19b8ccc907f1614376873f0ade0c6c18b8a7d16da066400f9183011518be39d87390aca1574188862e8dd70bd42c3805b0c9e1bac70046ed8e7e0c6c18b81290256064c4bc46eb85ea182c863462f89be446c2d343a980de15bc2b28e2107ce196a17ac06f05ea38ac1a983a90aea429c271839c875301bc7108c9b0cb50bd62c3829106a60c6c18b831106120bd44238841103a215c2dc85bb076a0cdc37581b507520ef46a443a98b0a0d4c1da83370c5d0bd614883530b0a0bd41da85b7066e1bac37687111c1a211c40e83a88e23212c2ba8749214e21fc0d046ed959215d41de90a72102382a375ce33077a385a17ad0c9052238cc1a9806f0ade159437583e122b20bd422d873d0e7219e4717861d0cda11d486f84588dd70a4471983530b0a211c19b881d0c5f2b2470683a9869e11d439e873b08b22dac22d90e51c590a461a9806f0e7e15bc2b2855d0d5a0a4402d83a9107e1ac435786e50c5e1bac1f084dd196d1bae8ac8471219238b2317c83f0522016c35986ad0e7e1cf4375862f18f91bae1a98291076a20fc19b805b0dd61494376805b24863832376c3a9077a0f2c6a846eb87520d4c1da883f066e2a3456584a3084a1bac39788330e2244543764acb9a0e0ef46844a8d983e363a376c5650d5a15741a982910752016c41f86b10dd61bb426e83b50e7e2cfc19b807107960f147064711875220fc37584a30e5e10943f484c710760ed4372829100b61ac435683530e7e15942ae8a8d09ba31e419b80cf197a2d6438880fe951b222c35685650aba1934345826904c6137439f8b11012230f241fc3a90522016c356873f0e7a1cec39785650aba33fc25184dd19ea1ad4655851b19e6210463f88570b7216ec21284ed109e2d04067883f16b5213e08d82a7006a451241fc11905ae46da3f7c7530aa918be188830905190ea6148806f0e7e1cec71583a90c5e132c67a462f8d5a2ea21d4c06f1c560a4402d86af0d621acc56590948523185c14883530b0e0ea42f68575214e18ba32dc35300de0d6419b8e108c5f01bc2b7855d0c5e326420792431af118be35683110612138c921839d097e0a3461b45c78e1e196a271c3ed06990ea62c382910d5a1cf439d85650aba13742658cf886a320fc42042918b0e1ab4037873d0e7615bc2b2831106120a441f08351175233e4655828d19050d460378e2b0d5a16c40e586b1175232e2148c06f1c560d4c14886170b0e0d4c423884f22b2116c31782f588e238b2148c6e5175a38b2037c06f151907463078dfc81bf05840a4406f8522037c5bd806f0ade07442ae841500ba453a037cd9900dd0a4606f81cd05220bd490d8e2685eb0a4460e82f51c3e183c3098e2307523892148c3f505210c760bc813c8523037c0e6873f0e7630b45c480df06360c2418e81eb02560bd40378353039a0c442bc85a906a2069c2e381a1066e1efc90190a7073a12fc638918305210d462d4857717120c7417a806f01be073439f873d0e761ce42ec83b50fba0e64405881310be1d240d287ef035e0d4409e8179029e19bc5bc84e31c752de61a9835f1af234cc3878d308fdf0bd403783531aa6356c6bc86bd0fdd))))) (q (q (q (ReplayFast.packedGroup 6 0x17742ed8df50e7e1cf42cf83530b4205647028311047611d4376806f0e760c6c425857521ea1ffc0a383411b8a37a43d4814f0692070c644886c874b381437286ed03a20c9439f873b18f22a1c2ba8583103e0e945b5845923d63782195ce050e7a1ce4195866d1c021ce439e866d03a20c9418d831706120ee4387805b017e072c2d9874304a6079c5fc83a1073e2a0c2c1474383a20c94037873906360c440958583074a2f540e1872f8f5237d2195c73d0e761cbc6fe864308b63814195856b0aba38046f083b90e8637d2195ce050dda1cfc39e85750fea38041dc870f1bea21fc195859e8e872d0c248472f9bfa1cf439c866f06220c24146873b0c8619140548d8303a200ac04b80e08e23075c6e246ed8c2e3812343ca49065d188e2f68593235a16f22b2c17902a90bd620583b283a30bd40e88e0485eb196c17a8df100de0c6c18886ed0aca04a42bf81c3218e146c3a78991078a1a1a2b2c2f50646001431180270ac91a1e6f8865b02de35622b2c55d06121cec39c856506221a1a376c56f0aca01bc1f346c392fe25e42d9895c8d6b14a416b91708d5f14a416b87ea8cbf197c421462386360c4403781c70cb615bc2ae8309082a07ac3118d37036a2de2311c65b1be20ff431146878516137c2d34681808200fc3ee464f8af615fc36b80dd0db117be0388adb09871d043c541ed899643220e8c65b05ea07445a18df116fe193c2b7856500de0bd40e88b4307c21ab42ae81ed09ba1a020f6c64f0ade159403782f503a22d0c1f081cb0e2a1c4c39f873d0b3e37c439d872f06360c2426186b1198233142ee85ef0bb6300465781ed00be0d2401e8b51196a046408084990fdd1a060e5873f06360c2465b85dd03ce2ff20e5c87f0395193e0e887a90ade159403782f516860f84356855d06360c4434081c309ba1cfc39d864f17862f4c2d88bd08d03132c6f8464f834e1cfc39d909317010ee62f68d3a8523059c0a441d183a21ad46558291212a42640d181d100de15bc2b283e705ea2b741dc831b011e0c440e3851b028246a432780970e99193e188806f0ade15941f38cab0d5a0c24358828d00de1cfc39d8acf18fe00cc3768d5487730c4465584bf0d5a0c241468c6a8523074435a8df100de1cfc39d856f0aca0f845bf81cb0d622d6466041d18d5a15942ae84dd1be201bc39d856f0aca07441f082910736072c8f18cba852337c40378df90c2e1a0438882810c9d0746343806f06360c4432d81d1038e2e020e8c3b90d860a4419981d085230a446f882f50e760d3464f83ed0d5d07466f890c90e7a1cec0e846c387720a446f8873d0e761ce40e58ca1066643240e8c60b0c860742343c3b523d61a1a340c68121291a1e6f882f50c2e437c22c847522ea0fb48604681a22242640d185b70d850ee66f8806f1c6a0ee41e28d528773185c8b290c91be10bd617a83b91b06050c2b7855d06360c2420781e719b50bd61dc8df10ade157420882f50d02050c18d830903ca01bc39f873b16ce43ac6048c0d1c4216cc5c64681900e37c217ac3b902860c6c18481e50ade157420882f51be201bc71a86870d12345434043b98ade157420782f5077237443a1883f0f8a2cfa340c06f1c6a0c6c1848d7303d61a0259fc06f05ea38d46f8873f0ade15941f08e0f077a072c62e87dc8f8b20fc3a1806f05ea38d46f8873f0e760c6c18887c503862f245e385b118761f7241fc2f50d0d1f16037831b06221f140e3831c8f8b01bc2b7856b0aca0e4441f474380de0bd471a81b51aa51a060ee8b9c87730ee46f8806f1ba61a041dc8dc90e7a1cfc6f8859f06a62e3a1dcc311063601bc3d481c30e7e1cf42d08df10772326459f81b1237221b21dccdf10e7e1cf42cf83530f520c4418d806f03860ee471083430ffa426428d8b9e87731d0c19387a90e7a1cfc2d0815907721ff43d087c51b5e06c409847c58e7e1cf42cf862f86a60d0a1dcc311063601bc0e1873b0e7242644068399073a0f141dc84bf0f8a0a0465585a70c5e2e7e61d81a08f8b06940d181f3212e06c43e24b9d8e7e1cec6068b8d8fba16c46044acb80de2b2a5c4c1b122a52e160138dd49707123c1294b818e7e1cec62046af8d5e2dda5bfc31b062e0c441848b7f078a35241de8b7f80de38441df8d5496f711cc04f4b798ade157418d8309082a07ac4364b6da14e1e8a3bcc77906cd2d662ed8b7696830efc5bb4b3f9b620fd46d74b1199c2184c20c4b0d90722102566d1130b7d2b2e71f81b11b7519ee05f873f0e7619ec6064ac9909a16f2546c6e51bf921fe02d85b1017d1d3e30a8e008e3306940b2804a8ddb16d42d98c6c8dd70254056465f909236a2311c06f06360c440e38c8703ba34522fac3f7161916461da8b0c85eb0bd432d8df100de15bc2b2855d081e0f9c2c885f5078a353a2c8c31b062201bc0e383f517821cfc39e873b0bda0fd466b8cd90b6e188c84a8c9d0b2245722fac06f0e7e1cf439d8c93197e330465686e50c46310c8ee918685eb37c432d82f500de1cfc2b785650aba388c2fa840f0bda0fd41f38cac8beb15bc6f882f51c46196c39f873b0aba103c2f683f519b216dc2c891fd22b90bd60378df9052237c417a85f5036246046d2464f8b6a31e22fac3110612182c30c861b051a210c84e855d0b0a01bc2b7840f1a9617b41fa88a518e6) (q (ReplayFast.packedGroup 6 0x14041f34c29836a0f14622479f90921e7a613c4350c0d308e1b8834e9843116c0504c1f838a264260ec53d0e511d9e03680490ece00da608c3a1181714b41d84c09a12a32748ae4c0586de168a5c1c31502420c1c09280ab170602b2601c1270242018a600c1270242102c0314bff86a6007a5fec15f184647c23d3c7a702612fe6348864497e30aac3784be3858e0bfa5f0cb4501752f5e093812502b200240128d1297ab09bc0aa4b31886e2cc25e9c27304d605525cec3610cf20cbc5ce859497a313fc29584de97970dec1a641c9803a008c2208bea838b071418681c8979309ac09f4bc7804600742558441033d2f0e1918325086a103a584c0bd161201ea5e0c4ab09212efe01f8bbd85a604021ddc3b7077620d25ddc2690d152ee625884a9069d2eae2ab856308292ea60df81bd028d2e9e17285350cd61cb2570c2b915c12e7e19183d90b560cdc8d488690ba217541b6836b0a1218dc0df819f0e0e102436783aa973b1fd44294acf8052102c1d7433986460d2456783370a0e0ce25cdc86d2412181a5ccc34d22ea12ac1c94b8d841a19ec436834c97030cec3254b7f8496055a5bcc15505c209ac02d4b6f80921dac3af4b6787260d3a59fcb3f16b30ff41ff903496a30bac29e8114969f140c3844b43886e023a59fcf5107ea3d4a598c20b00ae022a58bc52f0da61ca2585c4b709660ce23d4c2e90f512b7e172872895b708343044acf852a14cc19c84a9033d1cfe295873e95970efc1964a8d877e29268e383308ecf432c3b3487f86c20cb2438c06d002121b621f8606908b05e4403483fa06e0d6c81548218a0e067a403c13d056a04fa402c48f0161200e0bd815487d310c420a43e587d2158c1f247efa4423bea3f6c66f0cea12b435547c58a721caa3abc7570ecd1ea629c872c8e9f09e4055474d8306054a3a1c66b16f91cfe25582f88e7b0ff41ce473b87c6175239cc50107c51cbe1288fe28e2b0f5c1b6819e8e27083c15781468e2305ec2d246ed824e04940bc801c8d1319ec21a8607081e07bc10c853b00c119ee21a820d0c0d196e2eb85d30be710ec30345bb887e18022dcc533033d15ce1de83988adf199c8bb456b895a1aa22aec27b0fd9153e162825722bd146e27e80350b6e106603887fb0de50f3613186290d150ee629a82e50cd61ca21d0c3d923a90d9615e85cf0e110cae10c808e863f12ac25c80b0863706d4903915b03410c5e25d86aa86230604123815480b7016c917430980b6468a17cc05b162d0a5602d88028527016c8a8425d80b6459a0e8c05b1009072e02d916c833f016c2b9414780b60c7a037c29306020a5202dc05b028e186c6fe865b00de1cfc39e831b0622067c0e1825d039619e42f6851b17ad072e0cf81d100b616b4602874f0cb62104866873f0e7a36946fa81b122c616820cfc1d100b616b460283170612067c12987a91bea380432d85ed033e08ec0e8805b0b5a30143a7884310fa2f8423f84750cf221242c78353069e37a20cfc65b03a2016c2d68c050e9e210c424873f0e7a067c0e5825d0cf217b41b28c29184109760e8805b0b5a301470041cb839a09740ab81ca84bb07340ab8679039a07445b3825d081617ca12ec65b03a2016c2d68c050ad6157424883cd08fe17b4438419f83a2016c2d68c050e9e210c84e873f0e7a1cbc0cf86890b3e0d4c0eb8c4304ba37245b7834084bb074402d85ad180a1d3c5b381cb188600a42ba881f1686102c2a783b305f212fc5b541cb83a2016c2d68c0519a5067e39781d100b616b4602874f0e7e1cf40cf8ddb1c722e642d0419f83a2016c2d68c050ad615746088b31092237d40e8805b0b5a30143a785750fea1cfc39e859f16860d4c3e58de0828f074402d85ad0e761ce41888309173502fe682834280b7051c05f805b1c0a0744037873906360c4412e865b039617b42d9819f06560ee40e18bcb073e0e821dccdf50f521c42195c06f028e02fc02d865b0b660c44184828d0e720c6c0e38bb884bb310c0cfc6ed212a426432d814700b602fc2d981a0828f01bc6fc814718161864702819f151a09720cfcc0b0dda1cfc39e85db0bda067c1958df50b3e15d41a983b8833f381437686b3033d0ee623a87ff0682123c6f4425d84ba07440a38d83005615dc3769095109a32742dc85e7076a0fb41d7425d84ba1bb42ee9095109a06742dd432b83a2051c6c1802b061215fc2b7855d06360ee40f3832b0832453c20b441983a20c948c143b99616302a12ece050e2a1c4c188830918160a3439f873b063631fc2ee85db17e231d40f381eb028600f402f8b4f04a21cec39e8c830c9a311c12e824302021e643e8419f8b6617740cf414780de051c6fc43a5883217a21d0c73919561acc5ea41479c0a0744192806f0e7e1cec18d83110612051c65583a10b0604a40e1828d1316284c2d98a18874338140a38cab0dda07441888309074a1ac402d81cb0b660e841468c77033d0e96702814719561bb40e8831b06120ee41d281e706560e8488481a7033d0e961dc8e05028e32ac39e8739074a208433d43a58e7e1cec1888309074919ee70280bf0e1e1bb42f68adf0f522b2c0cf43b99c0a02fc0a38cab0e7e1cec18883090bba0e961468c7e8657425c33d41479c0a0cac37280bf0e1e0c44184828d0e7a1ce44228e010cda19bc23a83a50bda) (ReplayFast.packedGroup 6 0x45b60c18154a0fb2f2c1bd907ca10b00a42059084a1cb04ac6e34bf98c322fe26c3d0e51b0d44d637b9134a2cf07340a851658dee174a6c3d09d210e0d0c6c381489c0316b47004dbb8b5a36ea8b0c4a90ce1456e126915183c6055a8a2c43b2259450e2d2912d842e1812847c5eb211d449e30c86910c85448e37b85d0a227444c2d485ab2091444e82b85ad2085444610a808ca21f14d439250938b56424a884c15916e5440622083929b0f05646c350f784da094a875c2eb0e59439e011801f042a064a872c5eb0bcd438e30d911ea1bf069c2ea50cf8dae1b7c16f828a9c5f1bdc7178c34a18f1bdc32448998b5a22620a5c159029542ae26f8c8aa13f05ec09e50978762322c1ed819e90f3129c43c5093880610240cf83db09a20ec2622c3bf035e3112847c3b50ba9335e4138480851f0c1c2b3830f051e335a7e5c6151f9542362058bf49a933524098508b83ae3872842c34d180245d26f0cde10cd936de10e8db6a0fb1a4464485a5042e3162826c45f08ba1faa796c8471102139a71dc6ed1c75334e30c8cd29e571d4c4564e478b5a44a2669c6910c8d3006600840b19a62b3a721c2371c864432722c3ed17e9390e09f81a702b2475a720c1d7215538fe348866c9c7721141118179063a055409f820705c22f4c0a34e3988162f2a5bccec702f604fc5bc813c9c6f10e45cc4e359eba183c7ac4e3397a6016a717c6d705be1cb2716c3fd073138ae13b856a9c53184c7d84e278c2a411a712c2e90f89388e39586748c731a3431c83669c43443c2de4e1f9c2a36d270ec1b10341385e0d891f09b7b06bc1df8e0b0f461efc6de479f8f3e36a270ac3bd1c1538462068407033d383e244840d22e938363d18e0b8fea429c561832c9c0b1fec4314e0189b60ec26fec617207d37e6564833082df18540b74df587fa2f723d3c16103ae1e9a6f8c379069d37a617081e49bc319c417287c49bbb120c1a74ddb89be1b826eac2710d5535d61fb8d75111d374e84c8cc48f6307d43d84dd182c231d2330c66102e1373e25580228f4f1e9c06f4dcd84a2454a6e4c2150fbd371600e8b13004536fe0d78dbda24631d243ac1710f6e21d26ddc4db076536de3718d4a9b6b06c48934db183ba0ffc6754daf8cee16526d2c6112099366e1ac8e809b273f740b38fcc99eb05b467a4d8f8c2a40c26c4c35b0685312600f8c49003935266a485bc9b07185c7ae4d798c223f826bbc6111eb12b2656487f29ae70d6c6b44d718416051a271c35309c535b61a98475069d358e0b0815f1cd5356e15a81c29ab308e46abc2b70135355613b86aa998346346604d0986b234225c4c2511711354e3ad87a29aa30ab411c4d4f84ea026a357c1190d5d352e09a85bf1a9321343d04d4196fa1b6269ec2e90cdd34ee16c81469a6f0dd400f4d3385b20b6c0ab4d318ac62eac5cc4d2f8182030c053815502ae08240cd45b9876630dc2dc474f848a1d3c0aa4d279e5a0fd47954d2587ea35a2691c3f51ee9347609281230131346e12881549a2f082c0464d1588620d32689c7f706611d1685287450fe53446174872a9a171c2c88d86d89a130d6c7354d07895e008a680c1d701bd33fe1ad832e86ef0ddc242834e99fb13fc28383b099f702d40094cf986f60d3a67ac1330c561652679c5750fea11241974cef86b2197266ec16106b21a1a66cc1b121c6340266bc4e11915334e39f83b2999b08340f246af8e621aba63cc11d18f1222639b888896ab04745aa4aad823e2ab263ec11f18f91ad608c86b4909f13ec4274cb7858a32da62ec41f18b9153e14c854e8e2b0dac38a45c78c26171a65dc60d23550e9e39a83a6902b0aac40a4879823a21e25e4c26d179130461ec8c10983f04a460f451b8552146a43bc73310ed32b631e8cba9887129c6564bf189fa2fc20cbc5ab188506560cb831303292eee2538bba998b06d40d0474385ca1d0a431c4fd10c520c613d8830988f12cc6234c01805230025e1c539178530761758c1c8abb12dc2ae431784fa0c5a585c321161515be256856e8657110c1954b1785be2c5a1b2c50d06c92cb62888b2c99830d8419747df886e022a3dac3230256160a330c7df0f69139e309866089cb139c2ab84e4997f09440ab4cbd8946161c3464cbb857209dc38385610d5532e62818706996f0a6412b87e6996b3dac1fa8f7299670824170814f03c932be297872a8dab1b541464cad84d21a32655c0bd08c644fc3be4b55894e09a45aa4ca9829e079a653c59b0c0d328e27e86f4955b08142178aac994313bc3774889885e222486a4c9f876a224a363c6c72395326e0e6909a9933219c2f44c9786320c1c0f54c958ff601c2330c70f0cc1324e261807c992313bc35c84cc991b062c09e4c8b8242048c0728d7e99131a442cf45e590be1792408c3fd1021321e17f8c858f1a0bca641d1910d1d31fe331872c98fb0994004820116a931ee71e87cd048131e612d91e5020131de280914298eb06bc0984b6798822d9a639c35923b131c66388d2702c2346a638c15f02da373a636c1dd0bcd31ae24f86270d1531a60688c678a0a03e262ec4970a3e1552625c0230119311e13b863f0d5511ae108808e88cb1194235819e98870f641d84c41869e10cc8ba4c3d857a081c0e04c3b8c3a16a43704c37876210c41d94c358b52186c37b86de985b))) (q (ReplayFast.packedGroup 6 0x71c627c5a910d1312618c830f03812fae1fa83fd1ad5132626481a0960b06442d14b0383aa313a57fc2391a392bf614590aa95f715b42af8121024a0c8c05580ad04a2124257cc3ff068d2bd6071828a827304e468e4af3864e15b40918567024a347404d823708e52bc6095914e95df20446b08aed83ae0fd43ee4aeb824e04946244ae9818a11a404d4ae788ce11b40cf4ae584f62b8e107819895732c2c2ae836f1aaa04fa55ac4b323312a8e54f815705ce051a0c2c18524ce009254fc1550412055a54dc5a923e92a6625780b291ef05ec09f48efa3520e22475c215011d23867a383f51e8922c62548509033d228e17180b08fbf0ae438347b784ae089a3bcc5210d661c6c45186f0822f128c006858d0ef201ea06dc325236503661cb84ed106620bc26640d38182034c08b811b023a046457180a915e20b8c46f811f1532238400280d915ca084404587df1626156c21e8aef06962bac08a8aed067e00ac06d8e19072e2bca06cc11d0236034c46f88e102322b8c08b8005023e2a643db844101160c341058ae7033a2ba406c911a8f6f047408d80d311be238408c8ae3022e001408f8a99004608546598ae7033a2ba485a855b0115045e08d811d01a6237c08f8a9902322b8c470804d0009034e06982e311620adc08b826b028e23ac03f88ef019a2acc10892650f6e047447248ef822a155c07c48eb8f6e034c15b811d023e4994171811704d6051c54f926111dd22c63db80d3023a047c47588f702562a6c1588aa3156a22c457a4ab595462a6c1588ab895472a6c158830d11d61edc06982e3023a047c55a8cb315452bde0668114956b1edc6e248f78f6e034c55a88f7156a23ac3db80d3023a047c1588ab9116222bc57ac8ef00b2001255cc8eb0f6e034c08e8053009a239255ac8eb0f6e034c171811d023e2a6c18682b11bd22a8e477808b0ab6045406688e49537034c54d88eb0f6e0b8c08e811724da3ef40a380cd01aa0bec1058a9f8412007254dc7b701a60c4c185826d1b8a23de0818fbc91cb035417dc2fb11ca0012477ca9f153a067455148eb8f6e034c1718117057649841898bc903811ede05180d282e305c43db888c91cb23a40ce88ec85f723ac0ce88ee81ab23d447b800481a7047408c80c1156a2f2408f8a9b01a62bd4108811705762acc57b88e511c60bec8c192530fbe2c0c2ef8afe81a7046408e80c111ca238c17d8ab901a62be406a926e9573069c55a8bc9023e046408e80c11536239447182fb022e04ec15b8ab315ee06740698af8956b0bec0788ab481ab03546594ab585f6030408c811d11ca238c06982fb0182046408e8ab5156e2bd408f8a9b11ca238c08b8af9033a2bdc559826d15722bec58980d581aa461255cc35300452ade15d81c0956b047c08c811d01822a6c108820b15ea2bdc0ce8af905f6046408e80c111ca238c0694ab385c235c2558c43d07c5251e10881c081ab035400242fb81820bec08c811d11ca238c00242fb928e047408b811f02320bec0608a9b00fe013c57b819d15f20ac469d926a8453226c895822885f7047408f811915622a6c55782bb05f52ac64a38029023a045c08c807f00a22ac415d87e5038242e407c8bc90a22072c0a382e50b4e2acc57f8afd16022c1457c86b91c612ace00a8091027d2ac608c811d01822bd24a3c0c117d515364a2894700090bee08f811918ce03e40488093156e14445588ab515720bec88d8ab285f718b42a682fb05ee1ae4378889b2256089a5f5c11d023e046454d926305762fac2b180f8a4c7047c08c811d15362bd49318af9033a2bdc1709273841607aa938c2b1051549be0ce8af69c630e5c718526d819e49ae7db809ea343468434752698e5619b2929c44324a5498615d8147041e49827cbc20f1f2d499e108813ca4cb033c931c2b122354986108801ca4bf0d641a18d69213a113c4214d3b84d634ea8c5c1e1231543f637b85a9186a1b6429784ff09bd388671081a0839303040e44fbd8132027c28580f89f6b057c87e4fa19f7a132c7da4f899f26132c7c44f9b9f42132c7cd524999fa492292ec4351ebd496e29683e899c3202c42f8ce08fb72edc3ed52558532495292cc4430c0d495e28880f88fa71f4c456525584be38f2929c21901154946170820d028d493e30d86490c8612dc13b86a8a49b17542e882bd249714243835249895216e2922c4ff095214ac0cf5243a25e168a91eca45183e48be2d98a40a45712b43499210a44f46643235225877e0e6a90dc43f0ba148562d2859f042e4552908c6a1097602c4056920385c6094a900c4690c8d47f661b917f076547e613582710c8947de037828d05ba038a68ac4ad0a6a198c0cf8d15092147ae29a86e0a3cb14cc20a51e384e609dc2d251dd93a6276419f89dca3b30ae411c4821a2b20cdc2548820a3af0dcc904859ea3ab038429880e6a38f270c4c285b3139147060958004a37314ec20b4cc783ae331a8d6c237027d46ae2058dba98f30b3c63c47838a4e1e0a849c02b2125222608f8888955b1cdc55646b58e621ad28d1c12b2251466e095879a9c8f0c947234c01805230025f2c60d17c920563998814982316ac6084e01805638026ddc02b1b75464e13a8238a31b135c1d9518782521e6a8c0c61b0b521ed28bbc2af051545c637b86d6a2d70c9409585ad22d5) (q (ReplayFast.packedGroup 6 0x15ec09483cb078a3fa48308cd90dca0a0436f90629a770004285850709fe14242bd8cfd0ac6155c2748ae71a7635360da812903623b6a69dc57b0bae34ec48f8eff1a8b04a40d78fed077e3fda69dc1290af6175c1538d3b1dfe00d451f81af1fee132c69fce0505e534ee52280351dfd34d60d78f8898d724d42db891e97770b749184379890a2ee40958129069e0de425c819512ba027c18f834f097223a425b899f04d20de48ba8bb9132a124c2b4812b025209ac05682e304a6193469a88b9001202f4442888b18d62eec4d0862123b134d602a80889a3f1614095812901a631c46ce81671a311a3613385890d192f8e0fc8be29a3b12cc04e4d15840a01ea670c7f70f4a1fcc84c8dbe994f45d4620852d033d3296060809905763ef264bc103015932360d781349917038c158828c989304e4712867298530ff4670839c8bcb17b42f28842980703040564bff88622f5e1be8336978f14cc19b843110412ea61bd8020973f185c7e54b83861609cc7de4b798a76015421b8115060a022a5b8c4cb21811c660ea871885f70bec06a886f142d0bee5a682fb033a21bc4cf4b4d91da21bc4e34b4b8b5a421250fca1d143e160a090c1211a292c960908e3295670484559482182422082573c12115cd22c609088b0960f04849284aff8242492257ec12123f916e609085b895e704849224aef824234ea551c12115452bae0908b7895a304848494acd82423842232c12108c92b060908ba8957b04845e3473f82421cfa19cc12106712aae0908b9e8e270484389471582421c5202dc12100b50c26090830885f3048417c429582420a52149c12105251ebe090917e83a304840e8419f8242067a0a3c121028d1c5e23090b08ddb0dac36ac3d3066d1ade1ec91a88c5f04f419b85cd0b4515c60de8217027915b664e909907fe077463681a10bd6437a2b3c02702161c5a2afc321233510462d491a286330f642d585d0862b132c1cd430f83d6055a183c1a722690a3e3df885b034616fc35b857482731874338412782be04ca092c45b1ad1048e3d7814c824335141478c8b061e0c1c092828b0242048c5eb41259aca04942b386d5062a04e41478c8b0502157c09385711b42347c0d7806d03462b043df876322f60e5c20a8aaa824b159c18c86d50272157c09381210ae2049405587e3015a00742088475196635946f2862f216d159e36a8dec8633159c2b886d507c60c5409c81271bda377c6d08d6521e20efc0d78aea862b1b5409c828f191615b4093812102460c3c2b88567060e2af418a86ed051637b468f8ddf1a8a038c01383e3077e359484f806d072637cc1b08ad0862b049c0928319003a062c18a4319851e04840918aef0252000c18c4abd82521b5409c8321027a2af40bd8c8d06331b541478c8b0abe049c187857106320c1c1458ded1b822e0c68f91831a8a10446f28d6503ca0fdc0ea806d15892af636a8139027a0c84094828f191604841878307024a02b4055847504760a341458ded1be6460c6598315197e37fc0b786151bee47a48798dfa862b0c5418c8dc11706066457e8de4955f2dc45c880451691203e0d88acc8dab0a3c645812102460c3c183828b17fe038a340cb0721fd0a3e6bf828f0daa377c1908ded027212fc09081251aaa2abc09491831a8a2bcc1cd880f103a1a0455e915908b611c46fd861108b211d40564abd82460494199809a8d0312fc1cd880b109204f4093833715fe37dc0da868115792bfe1a981590b5217542f5859b0b2637ca579c13d0ae20c641da83c5066e37dc2d48ca70ba92abe6bf828f1aaa1b546ef8ded0272368418a830f1a8a06bc55783b5078a37dc2d485d70dee2bfa557c4bf024e04841cd88091026432c3a48039034207345578681897e0e6c4098749034220248658127024204946b2917b0d02347c0218b4b0fc62c945a6428f89b60a3a36acd7f1a8a0c9c09385710ace04e46f683e3077e1b540138d6515e636840d790f115d72bac68f46d58ace15c419383e31bda04e46a284bf0242048c0708d5505021b4436a8c290bae37da5ffc30f060e00ac14546d5861e0c1c36a4beb87b20cda593c12b23952c661ff834295fb049c0908125015602b400e823b08ea062c5934abf894e2aee13487510d152abe0138060955316244374aa78b521e6a147c28f0242048c18783071aaa0a3401580e0851f157c147462f824e04843178abf154e00d4557804515752a9e093812102462aa40228aa6957f04840918033008200c458c462f955600c43174aab824e048c55f8035155528be51189af0bbe28ba0a4c61d189d04e609c8afd004e05225ebc02701c52bee0ee8b108293052457d854b189104e60a48c49192e04e40a941498292000c624831502420c3c18c8307024a02ac1298ca51a3a3552593c315024e0c64092815903322ffc0b94b1ba36a2c1e84490d095df038c645830f060e0a2a317c12102462c9c01f8b1a829331242af85711706103c6018319060e079c0d38d6b15de0c6418381e7024e048c5f581491ac234d40eb8b2700622b120a4c319060e079c0938123024a07740d08b27160e2b143dd8031213a421c69f8d4d029218bc5eb4d6b8abe15c42078e1b1b9635bc1ff81df136a152a577caef102235aa6aac55f061e159c183828d09ba322a57ec55f061e159c1838afc9a3b) (ReplayFast.packedGroup 6 0x43f74c83990a227a3f7c2ad23ed144e226899a89a3208c0998cd90746158c2bd91a90a26175c6418991134224443f78031117213442d8899d1bdb086430244d1a05a0efc82184d11f55379681683bf20851fbe66c81331906208c1d189910af6175c28991a91dfe3b4426887ee9b7f04a40d88d4d9dba0ef47704c838af6336409985d70252353477f81af1fbd31ae5048a470d6631ac0da8dfa98d704a477f81af1ffd208e2bf81330746336410e857b056e143c28280f310460a2c03782df0dad208e2bd85d70afe1b7c411898b1c0a353a411c57b0bae46a441189a11be631aa411c57b0bae00041d891a90252320c63588231a8a34d451f4c838af600041d88129133626547c48dbf0269133e0998cd9074613a42bf812b000215ec09484cf056e143c28280f3012208e42eb83b10606095413b827305161b7c6f289a1133623a44ca898b133e25747cd8f890d72128414f862702c2320a6f2c57b0afe1b7c00083b1235204ac0948ded18d637cc6f28823113635145a28a3b147e23ec4b68f9b1f1212840af80bc9be715ec00083b1025229145408d4503723e22635c57b00020ec477f8dfb18d629145408fa1077a3bea635c5b718d537b68d48a091c0a1e246a28f1e9bcb15ec00083b1053637fc4118d450de631ae35c8a3e904715ec00083b1025206e42db8f89147d133e094813319b20e8c2b1857f0af6026c13a8239061a0ab441186df0a02175c63589a114d2291426785b50c0a2a1a635ccd90af604a41d1809b04ea08e4156857f0266208c36f850118d60c342b18ded113e1e3403a8d7f1bca158c6ef88b89bdb15ec66c813302520e8c04d827504720ab42bf88230dbe14042eb86ad18d60c342b188631bda37cc4c84ded8ac616dc2d986051481208e635882302520e8c04d827504720c340998cd91bda43148d483df1502266c6fb88d3005e37fe77f8dff1bf537b6635882302520e8c04d827504720ab41868cd9000237b428080e7133629846fb88d3005e3c042308ed29bef158c6ef4ded9bda35346fb4e05943216dc5044dff8dca3c026fdc12903623ba26fbcded0af6336409985d702520e8c04d827504720c342b18991134237ce2d88605133937b62bd8cd90266175c63581290746026c13a8239061a158c6f68991132a3bfc01888b9011e005c4c68329205937b62bd8cd90266175c1d18c6b0252026c13a8239061a158c77f802f1bcb00d44638ddf8182023a6e5c10301c131ae41183a3026633642bd8911125a249428090c50bae247c6358d4f09a2372a267d0c5099e372e6a28f1f08c23c1a6a7c1290d0e3e32411c1290746026c13a8239055a04cc2b185610aae15fc000857b097e144c36f80e71046425c1ef8fa11a9e372c4924d4f8afe0e8c25f857b025209d411c82ad02661b7c2b185610002155c84b85af1a9e372e23085029b8311847d64d4f94d2283407686b91c09208e00081290746026c13a8239055a12fc073857b0afe04cc36f8cd9089a26545348a0d0d7204a47e381b11f251e2650c8a170c4e2832281cfc109963f22099c3a302520ae428881331a9e08e2099c5030af6000428683b10746144415c8cd9043a13a4310863d0e021be4117809b10461e2409980e305ba039a099d1a9025604a40378f891f363e8434381329b3b243c48c8145122504ce4c88911132a267c4c5832902651e2627483a319b20ae4281850d0a22188431e86f90e0208bc094809b104600042bd83b123520a340738f891f421e243438991065226523c4c3a30a0614348d486f909d2336415c85110c4218f4380822f0252026c411857b00020ec414680e71f4204ac7cd8f89043a1e2434389108f131a1c4ca899f131604ce24f80ed02661e22343c1af03623b62099d1471b3a1a1c0998dbfa19a112c4204d9d84ce05843474823933629fc5308a3f125a0a9c24f8035023601c43c4878b0f1a451c4118bb708c60ca45158dbf051a36745084dbf8e6a0b0c1828da112ee07ec13382fe9b43006c8aa4d9d825604a40a381f11b3a099c4bb82150036085c10488d3032a29ec4df84290b0a16d441e4d9d8e6a04ac17f868b058a193412989f69aff00bc01889909ae3272454385df14b135be2bd81291ade07126b5c5af0389336615a857b025244bc0e28947038216bc18281f10626081c10982390c421c042e8850f0a020f7c1ed8cd91ad621dc5404d6b856a44bc0948947038a16bc0e0830503e2081c109831304721884380857b0ba2143c28083df07b633641d1809b000221dc4bf8a69139235ac4ff81451ae2038c22380a514e935c6095857b051631dc7cd4d6b814e111c53a4cd98ac615842ab892d126a243c4598913126235542178ca1113a1d045db8c17107a177c48e858512420e4c20a8007007a01ea1d1c57b0252141c2848d3b074633646b581c49adf35a42e843a39ade04a42d781c5074535be09485090a0e15ec77f85d71ad7174415a8d69842607026b2c5191ac3107406c4d558d5a1ae4146891a9a77158c2ab8ae699b334ec28589110a0e264401888b9074613fc4cd857b0a12175c000812b19b20efc1cb901713262cc44c281d51eca01540718fb899b315ec0008cfd0a12141c2eb9043074734ec28489a109fe141c4c880010af633f410e85630aae11bc5738cd91df604ac1d183bd1e1218448f94cd98afe)))) (q (q (ReplayFast.packedGroup 6 0x175c26885138afe15ec1578e1b0dae0b7c28944d18266131421380ed00ee13fc4ef89e5055613a44e886b91a7d01de0768133098a279403b85610afe04ac2bd81290c9237fc4ed8bed041e070444183010616064c26885d113ae20c42cd89e313a6079c3138329134e075c80c44d1826614041ed84d097db04cc26289db0afe109c076864913ca01dc2b0857b0ba6261c41881af13c6189c40a48838252083c441491b8252220e15781c089a3277c2bf80010af61b7c0738dc11f41131626280ed0266158c2ab80010af613440508cfd0a0e2b9c38c44d1826615ec26885d08e333bfc0d78de5183d131621380ed00ee04ac09482170e32246c13c8da122aa064c51980150b0a166446c8a8f085a128c13188d9054613a409484c50d1e220c88a80ef0eba29144d088878b9a0712262c73511b20a8c27480010af618ac5348cfd0a0e13fc5228a8100623bec2628886923704cc04c471980ee085c099812b02521c642c2891a8e3301dc10b8133025604a438c891b832609e404c471980ee085c21380ed026616642cd87191462246c5f6889b113e2d1464a84d1148532563c682a30ac613a4038803111ae23ac0038015120e098405e4bed800215ec3a5886314ce1ab467e850709fe0cdc5218a7f0d72285c70d82af0bae379470c491b884e0a8c07680770ac613a424b849d094a29cc533890715e6141c13c8a7f1486455400a88d7006220f443186ad0d72285c70c8859855e386a41ec03119291c6615184e910b2140c44f84a3094e127c3c688f9144a09e42839155143a005407788c4884f01dc09984e9122e109c07689350e3216142cc859b1266247425185028e3301dc21380ed107a13fc4968133122e24d41528719042e13a4095812903260654181825504f609e40038d551266237c37984a717da226a41ec935042e04cc48b856109d215fc09581290c922494418874b1266226c131849f168a140c2c28193032a09e400380bd11bd1c6610b8133122e13a409581290616064c2c285990b3624cc48e84a30a061c6449a450384c6216431491a0884f04cc48b80770afe00042bd812901da24d421385d10ba6141c28083db041e1924492892d038218b415786df01ce140a213c133122e03b449a82a5126201dc274812b000215ec09480a119fa141c27f891f19b224b42138301061a0c2c8aa819315aa161441e886b233e1bcc35c891b1bca0abc70c483d825620f40f3891299b304cc076893500ee0264050827909fe24b466c8e1b12361ae482b4cd98afe04ac2bd86df0dae0b7c3898147122208240d7891303ae3bca03bc13300ee1c6628480a0899f0af409485cb0833084c0e140ed8a12336203bc13309d200042bd84cf19b233f428384ff01da0a0420c89e5122e258c4eb89df0556046c0ad815d02be38c4719806f1c36038c15780fb0bae261c0d78f1900e20e5c3c5871913b21d0403b8ec500aa22fa719c13313ca1ccc274857f025615ec35686d70de60b7c4508e1303a6079c4d34e318266245c182830d1c36144e289828a883303b466c84ff0a0e15ec26784e90832056c0ae812f0746175c4d0891113221ccc152811b1c6638c41868e1b0d5a1bcc44f88a10f1a384c03881d30062261410588b89c67266c4d0857f0af6269436b86b120ad38c616f812b03ce075c4c24e1183ae272220cc97f121e0a947088e19055e386c35684189c3700048fb4e198af6175c77f4e11835e0e8c4ae40ed99b213fc267857f000215ec36f80e701da25fc4b389771c071ae47d84283835e3bfa076c15d02b613fc09984e90506279448b89d1055603b2141c4ff02b6057400080e70af615fc36f8cfd050628447d384cb1f610a0e27f84e9053203b600080e70af615fc36f828301da1ccc708892d0d721bcc70192409c231ccc702c11b190d03b649a8a81023603b46c0911c85070a0c7d84dff87be46a26fdc12b040e079a6efc2af1a9f0a2c69ac3050381208e0d78ef28a2704cc4eb89e50d5a0a1c28d8d6f130d133e0958001099e144c4118d6f055e336427f80e71f29336609980a0904704cc2684513826604ac2bd8513035e261c4d0862d2016265428385d68a2704cc095857b1de6175c268c5070141133e099812b014211bc80643a3855e35ba099c57f025615ec1d18cd90266133c310864304ee208c26885010a2634d463b86d7055a0b7c0a38d4f1bbe06c46fd85d30bf6085c6f98eeb02c23bf26fdcddf0a2606c46a78efe9bef057c74e4df392fe21dc4874ddf9a9e36760948eda9a9f0e8c41181290afe04cc267864304ee13442bd8d3518ee0ab428086d705be051c2898cd90aae04ac0da81af1f9a04a47ef857b0afe1b5c31085d30432083410b8e2f0cca3674017887711b134d626885011bbe37dc69a86b9104624b46f980010fde039c28984cf0c42353c2d788769a6b208c26885010a261fbc6f9800101ce284469a83db1a9f06d46a74d35825234d26fbc5131be6000441184d10a021fbc07381291bed377e6f980011046134428087ef01ce144c099812914322a046ef8a950d7e37de0d78f929bbf04cc1d18a6909a2140454088230afe24d42238a750a2637cc01788d9099e190c2b185570cc60ee43948c1d060a377c0554df38002208c26885010fde039c7684c8585d61caa289c4d10a0233641d1851313291fee3fd8bf08fdf) (q (ReplayFast.packedGroup 6 0x198c4ba849b17c2259c162829918f52f8614686d30d5a35944bb4b1792f225bc2ed89829143239c394834d12d2002c45b843d066e20fa416c27b04fa239c2a1872912de156c09583130606151e0f3872d12be17844c1454384fa09c405880d504fa09c46b540d584fa09c425680b0816f01dc13d827104fa1a8405b854711ce03542a18729886e10cc45b86af801625a206ac27d016e1a8403b827101aa067c21b854704f602dc6f2812906160c4c21a84310d3f070434ac96d12f222dc2bd895d0baa00cc2da8e5a8a9301dc2a1c19f01ab14ec05540b79bca1a5434f862104f609dc138827d04aa0c0c05b85150a82150c06a854712c625bc2928519130625dc3948b170d961ab44b3897f05321bc45f0889a8a8f1a7c6f28e31025604a40b443d19442110446441699b26057c0b6900881ab15242a385410a2a04ac000812911e623c447388fd0a4a146448589030e522c5c36586ad01aa242416282991c621bc46c988a102d2384a05bc12904fa0c2c18980b70d5e0f4237ac00d11f11abe13e80b71f121abc47d827b11ce09dc4788de50d3e1a842bf812f0dea1924890834d1dba23e237ac27d04ee1bd2357c27d04f6239c13b88f10d5e1bd631d809e8d5f22bc094830b062624241c983d1838223a21c9c3b50af604a40d3812f006616dc2eb8ee4816f3e246f2869f0d421884094827b04ee09f412a830b06263b6405b896312de22dc21181c112ba0a840fe839312da00cc04f863b12fe0f442db8efe872701dc21c819f07260e44199917512e61cfc29b8535094225dc49d898309d61aba1e8c5af076a15ec2e883d112fd02de05b8f890d3e09dc1858313001220b21e8c2a509f210fc37a8393113a0c9c40b83d0905b22fc095812903823b4c45c40b79db2379434f86a104f609dc138827d04aa0c2c04f809908e218ec1c98439015602dc3bd8fbd18d220b40678e31192131ae4c88c6b148939fe0b08e7e992325bc4bf896d12ee259c1cb8c909f83122c0cf4ed9975a3b627dcc1611cf13e8674a83591d2d3e6e0b08e8906b23a2a6cdce7d1b3639ea76ccde50d3e09ec13b830b06263b62719ce3322713b661a6812903823b627c9c96f12d20cfc4ba4f8f8012003c4624f899bca1a5434f86a104ee09c413e8313013e11c4880834d011e156c24880b09e5714d436b4f1f9dba20fc7194ed99db2258c4e9800f1c6138ce0958e329db33b644b48f09907e3a5474b83591d3520fe41f8ee986be0d848134edd825239e47ec835f1fb93b6609581291c62003c4c68ed3825e364a718c12b1c6238ce74381611d3538c60948e789c37257c097898493d3259400789e89ad701dc6b5819e9c3314dc2484e0393260cfc4cb4dff923a24a419f89209bf3239c0a288ec9bcb09f413d86a104e201dc011801d0882067c6cec0b11ad714dc0554d55825643da6a6c0ff1e561c6a69fc737040638f269dc5230a5229e267ec62b04c61a2a3eec1b10fb9336605980ad05b22092645c00100de0b6c6454c95825607a25f6c0c5033d2f8e03b834f090a2b32448c26f05ca094a42cc12b015a224405947bd8b3a06523b8c42909f201e4379919f0ee11d165478a690c56279238cc4390876167a289c129071a142c38c8e7b1cfa0d642894719825604a428581671f9e0d84289ca310b1228b2285c97912fa161c4b444ff841e4552268ca57067e28c210fc8a3022904ce159828c80ef13fc2bd81330a12141c10f84d10bae01dc0948fdf026611b410f84d10af600040998cfd0a0e01dc09481b513220f2c1e28fe889ff01dc6ce44d18266142428383a2843f0004099850b09fe01dc07384c4826704cc2688133043e028220cc129083113160948f84843f01dc094850f23523f5c10f857b0a1e01dc09480f301ee35bc2eb8f8c843f15fc282857b0002143c1d891a90266192403b8129043e3fe42308a3b0796353210fc57f0a1e04cc324821f00ee04a41de8a45147618b40798f8e843f087c03b81330afe00042bd8129098a143c28283b113be03cc07b90cf1f11131609980a1026613fc28584c50266142c48b850709fe27942bd87190a26175a38cc1330a16245c28389d700ee04a437289870b6e00d477246e58252071210fc1330dc901de0998077043e1b9628484d18a22028203bc077026606c44c381291ad513164e889e50afe00042bd89df01ce1b7c701446f8b5e06e41e28c1e843f01dc09980010af6087c05080f70a1e14146b791a9076211bc910902907963bea237c1b11321087e10f86ad09fe142c283857b000233f403b85630aae11bc57384c50dca2a0426581b113423e9c42c80e6898b40bc82283bd099628fa10fc57b000233f410f84c508de4112262cd3b09fe116c03b857f0af611bc817905b0362134210fc221043e01dc27f850b0a0e15ec0008cfd08b6158c2ab84e915ce1312268c6df05021d12262c1b10afe15ec30884c520921ef436f44c58c2206c409584c523e6400a262c1b1077a42946fc891f0fe61cdc08d82f321321e340d18be30341109e1de80ed8c22224a03bc57b025201dc287851101da17442eb8213156d03b603b850f0af6000428283b10a1646a438c40778266028403b842701da04cc262850709fe13442898987035e3862268c9df13ca15fc000857b13a21b7c07386b91f8d01de262842701da15ec03b850709fe) (ReplayFast.packedGroup 6 0x42748f3529d87a6067a863c61b218d4a6e3488c890b4a085c0c851718c2e2102655c61b0b5245c2572c237221a46b4572864686a318341a8468d83fa1a32250c4a119554a66181830b05194a5e219844100c533b62ba83ff19d94a5620283aea4fb0d3c1a68bff24f94a4e0ac813ea52312d40cf5261a4c2308a68bc4371a2d4a3e8ad8a9f028d4a360f18b7ea5170ef4408528997c20b9c07052878646152a942c43d0ba9061e0c3813c99970fdc66591a8903315a440c50b7830642da941c0fb22050bd601482f48a9f0a642a787d705090bfe0fd82a105fd2bbe0fe84fd0d1910761568aee87531ccc20e83a8a5031b2c8a6474b8a5a10c40cf42298c5a08a43a5527f896e1a9a93ec5331041141e67c91fb15ba2f2c25485070a662ffc0cf527b8646160a8b0c4b322c149e62458409069542de0a98321070a2b54010843d2382013c85b4dad87ee0d0a350c61b0d4211a46d640bf99020ffc05f4d1780ae345a0c2c60d030949de135825324eb0c0411c526f842a021a936c2790331354e00983a70b2900466a98010a4d70f1418d5267816e092433850bf877e42fa932c3210a95498e1a7926189161f241a652518a1e404a924c0c101551f2619b915908622b9a0c2c6790f91044619980c10fc6061421e808b15ce122c0608c03003e04440408ae6a48b210c84e8b18a46316b430d87b49d4b094465f8ea50165488618f8b66829708ec0a5520796fe092c17380aaa3eb027c04d818f23e947f61e588929a5f34bc04f809b17a647d28fbc023003a11041c44d599ab2027a8fac2b7047132ee1e581b91a950d461a88cbaa3d30c341898238a3c309ac0554d5d87ea35728e7d05f003d472e1fa8c3ea3670efc71651a1891e094405883170ce1466686592069be312146f8517f9b7638041f683b51ab945ee1da8e00a2e70f14703463386a218ca8afd013013545062ba835f22e544e61df8e0b0ae94486257809aa23b07340d05101a2ea31043d74fe98a423fa26fcc5211bf143e610b826d028d3f261d783ab00563f22649c5af0c091a363ae802f1925071e0e38c4f0381090e12c8145048505c62c481710d1921d643a90d4a1ef305c006858b10e943c613c8190a1bf0b3c86ec5270201433e005825b094a02f285cc301061a07aa85bc20b011542d61b786db23b60ddc299840308ca067c1eb8334987b174461e85d4a1574374602827b213f473c8ed50978c2e3ec2849c52f09b9418e39b8733151141863088e9e99470aac65146e7823613f437388628b37085c2cd886ca03312741949140a02f165c86c4fff870245627fcc63b0d553fde18683010e561bfc3024ff38d3a067a7f6c2bf01313fa6329871a9f9718ec3534fc98a620452766c6871d9a06d47c64c7b861631ea7e3c03f19fb07dc03d449f893e33f27c4c1190846010476fc5270efd3b762459174909f148c4274ed98872067a235c43d08d53b4e25d827d0d4d37e632c871a962b1cdc58a4de58cc6473a68ac42f1a29364e6c98ff3036a3b7a6c9c1b1035e3c426b5c4af033d35261da85b70652176419a8f068abb16742ae86a90c321922648c12f22be1f0c0dd4c7d8862097263dc30d05720af40a0819097c30ab416d814683db185c0f64b718c2e2dc25bdc1b9078a17b46a445bd8bda36a42de884d10a12c960a98155027e04f41708b2485270e840cb829317d52cde0da8b370d72068a3cfc16d0f3e45e2584c3f503ae43e2475c6151406482a0a6d1e10299150e21b88ea816f09c413e8d9d016d035625b8433033d02de2a180b700ee09dc13e80d5033e10cc218833700ee2dea37acf8f0dea22ba4f4c9b314a6177452e48e58af600041d98b3f14a11a6e00088e48a8f37e447945438a8e150a2a4c48922e9151e34d827d04f620b42b48547016e01dc13b854913d2274c5848443087a27842d1833713ae162c754832908e6276a584c27d04ee09ec416854911e227a44e984a504e2273c20d854704aa22fc470820120fe00f458449e984fa09dc13d882d0a9209c44e7854702560c4c181844103ce238645f89d9025600044d38065028a010c73048a18606079a416c01d0882008a34dc547025604a434d81688d47003c7c789ad0886177c516469f91fa003c510469b84fa09ec2a38313060604ac0f382710d3e1a6c000857b105a0d4c220843906e601941d786a3167e0f42351c12b001223f435188ec905b04ac000857b0b460d34221843b1f1e01941d788fd11da22bc351c04311c11a7e47989e900121104460469b9bf205140078009135a110445d454984e209f4058855b06061a6c63f812b06260c0c2a481e713991a6e0958e870ab6151c181814518fe09c450085498a8e38c42a3812b04e20c4c18181e70a9226cc4f78699828a3a1a2a4c7310a8e02dc03b827104fa0c2c2f085db11da26a44e182d10886165c2fc88bb135a1c2c25289c9054a31f22a3c12b04f60c4c18186990a9225bc2a1855b0a8d152606a869904f602dc138827d0a9215a421984350b461a8a34cc69904f609f4094827106160c4c34d882d0a9210dc21a8431003a1a7a416c27b0d3609dc05b807704e209f404f80b10cc62c5c0558537033e10ec21f833708e51a6613d827d11ce047413b896304e2259412a830b0606150c394896f105a193434c88a1088210e421f88b712da25e41028737162e))) (q (ReplayFast.packedGroup 6 0xad413b85af0242234456081d100b6051c2d1802103e21aa433288db145e22244f889b512e2232c52a814584b2051487b488991121b4c45e85df137a26e422389c0917b2994538844714f922260a9888912f6177c4b0488986420c8c40b8c71124e26f44dc88bd138a125c28f84f50b162222493c5df142a27ec5328a71053e0b1c12c84f51c26317246dca8914b6177c4e548d184ee1c7c92186a8902b16a437b861b04260c240a386df0db21c8438f84d3079e15a42fc86a8879f3fcc30340038c361bdc32185a9226a174c21d83cf064a2ebc610853d05d6000c36f8c77033e1a4c5be4003975e44d41e7832518420bac29e85a90dee174c5e1861b0c8610ec1918bf70642000c86382770b5e188415686d3028e17ec10b820d04320e2487580650d2604540cf80cf09d22054468892f088e249a468c877146a296c4d1898111b6108c006868c902b266453b88d1102a24aa610c5a90dee186c36c8cab0a0214c406e84de975f186c37b8643226a16a42e9843b079e0c8c5fb90c7087616a437b861b016602b425d8baf0db232ac156841d0a0217ec6544baf84ee0b943329017175e1cb25fbc4ad167232ac3318b5e96731404295819e871312dc1c443cfa26a16a437b85d30876186c32190c7079e32ac2808b390d3a165c0cf8baf0a622d1e29580b2902b00bc40a4b39a26a0f3c6558501184216a437b85d30876067c30d90c709b21b641568bf696572ce45a385e11655308630d86f70c8644d41e78cab0b521b642d485d3087612ec2808cad22bd0f3e89a85a90dee174c21d861b0c86431c1e785010a5e067c25686930b0604ac90843cfa26a16a437b85d3087609dc30d8c35055a0b7c0a385fb079e38bc3498c20879f15641e74cad89b2035c0cf84bb013532a60cf84d917ed310e0a3841d05ba02ba610c19f00ee160a5fbc607060a0a2a5d7c5a90dee186c5d784d90a5e1b64156911a975f09dc2ac8cab186a0b9438e841d23a6094c2fd817f0b451d4662184a70ea12bee1ff8afa82732fa42478251197e346c059859d05ce04e2123c24d048e051a59dceb9036a3cf259ac3d917d612c48d44b3387b20e8460889ea944f199456f46c78d921b1a503c3530cbd27ae8d4833708662b9a38bc3bf0e2d275644b83c500da4664404467384120b84654462f83160e14317413997ea123c09c87c50ce526be5b990891901263e342908921b51be637b86f907cd25ae1ff8b7303be1eac64e85e690cf10242018ae70f921c548d4475f86de49f22b6c3ff0b562fac1ec83530ada1d7a418c1dd1902219c8ae4701a19642b401d833101d6308234cc1b922f918f6454882b0901182615482a5053e2eba288c5590ac22fda214c42d106509760ab8192844b089412e84f509ee2cd212ec225166613f4658422589e613e427d8b3a813b097455a822505660274190825d0af210a4288809f04fa1234050806f019e02cc127828c8a2332b428845cb823e20ea288c09d0642172a214c09d0642067c288857904ba0282112c63d0852027419183210712089401083bb84324962112c09d077608922e5c57904ba0c5c04f45798c761424239445d8a1a34721e7c71d255a1aa21ddc32106463c22112c09d06460c8431e838904ba0f3c1128317106247dc09f896b02aa05a474d8fb91d0d089604e8323064218f41c4825d13aa281c1e782990c76289c214862106460c841c489d513d6095c2be8579064a04fc4b5815502d21a6430485c90b961c0450f898f033e04bc28a8fd71b3e08947ed8da308ba44ac1dd469992d6083410c89af00421a621e7c09d06460c8431e8389140e09c48e986ab079e084c106898f033a26ba1e7c271079d18f655a825d857209dc31e86ab0ac246242e58429027a08e204ec09d02520974618c2b92555097604e80b700ee15fc55a86a91ff2067c04f80a11862097429b80a30ce9097605b8ab50d523fe412e86aa9a3b17241f04703825604a45128c2f13290f3e127870284bb01dc0cf80a118620afc28a812902562a9426780010c0e180418281f1041a08642d785c90dee46a4146925701d20974295917511de34641e7898312de17844af4d1993ce27642f089a6879f00848ba857f025615ec094825f1922205c4c68a37144a231450f89ad0e620b541e74c919c3604bc4d285e1132530c615f807700021c74297853d0e460a3407480f8985f04bc40b4bdf816a02aa552c21703252a8649e8bbf11711c0e3048703028d205e40b8d9b06c20d6c7f84a9d83ea002491c48179cf63fac0b38fce8f23087c05646a59c9a3964729816106b2393c3da8e548c6b047c08e8aa1153a2a940978db31a320d7c1a78daa8853085c303427d897609f43544425884a13cc80c43cf823e13cc21480330b820f3c24a8c31054232421e7c0330852047c41b883b0e82205c17f8079079e2f7c01e8043072a07bc61745c189e6127441b88170f210276352809d0c3a181c18683130c6a1aac2b085c10e1532b637b8600813b1a9465692af0c320c5c04e830b057e3474355409d862e32b438385090a2202722e0c5c10b053b8678c81b11dc11a9695686a50c6b18d4957c5830b821802956c3130c0d170e28685c30e112d3e3688b4ea55709dc31e8238a5530b5c38d47fb8ff601d2953c3af09aa0352952c53519554a8e21d819ea54316b41d5529f9016) (q (ReplayFast.packedGroup 6 0x1b5c33a82d90746175c05684bb00ee04ac0e5841d03ce1f4c44e852d033e03546208437066e0e4c34887cc917b16d42db8a8687270cdc09581290326008445e889b0bba291c1c989e69137226c4d848bd825604a44bc8a2d133a30bc4f0489d93d2076e0ed85e10bbe2a2a35aca4f129a297424b86b48727260c4d28a950726237244dc95f134e261445d8393139122560948d5090f724f44ac851b1219209e26c819e8fa701dc000857b0612181462c855b0f9f0ebc26f47cd88e602823bac49d092e297a377c4f909f624d234eca4513222bbc48f455791aa161c46b45158e6e1cd45424421825204ac40b842102da057c80a4421825604a402d8ea887e300042bd8417181607ba1c5d22b033d0bf617482db0db10b4604880aa80b73e6c6cd40038006016c8638213056a330a13bc53105ba037408a40af859a0b44612405b8c3616a41c585830dee16a42e8861b0c8602bc34e912707e21f348638003225e0bf42c282b504ee16bc31085570b4610e40cf85150cce016c37784211ae11bbe09489468ccf1b7c29786d888431ab4377889d176e108446490d514a5108635686ef113a2edc44d8b450eea199c10184208ccf24c453788d514c6046c21186668eeb1f94048830903e210844828a6f04ca1dd2210c4210bed1bbe65086ef1946298412189248f9b10c43a587af19550bf630d86f70c8602bc34e85a907160bf42c185578dee16a42e880770b4610e439f92a5033d0bf605785850716186c37b85a90b5e1884356858312de25d44bf897312f2108428f86670dde0bf444e8bb70bed0fc62d4861b0aad048616c825280b70b6c02d40af8dee431c30d864304ee0484354827d1c5615641f890eb0e5a0b94057450f841e455a274c2d31f110fc630d90c70dee190c13b80030b5217440908e2b0d521b6492783f104fa0ad42748c4287e332ac26d8bad1195090e06b87e482431bdc2d485d1218e000c15a861b0c8609dc34988bd0242051c38f86d919560a2428084df218e186c37b864304ee000c1c585a92336174434988bd024221ec15a81470e3e1b6414487e5195614043a582dd17c21074161864d0b5e188435685150a56236c3e789230a1e1254595811b09ee090c1f88b611856340c022873708423b7a1f8c7310e3622a4455882b0f3220ec24083f1084204045ad424398a6337c606871b0fa6090a287c4950dde225489e84c70f9a209c38d8927122a0464080850f0902090c1f88c0e922b1ccc58e8b5d122a2d4a493c73318aa2cbc48a8c5e92470ad413b81470586188449186ef112a44f4263871b19a22d5c60d80450201248e60c8cf10bc2333a0a2c20502891f3e15a8277028e0b0c4918259124e1c6c59e8c1519d2339415582430f9e046c58a4927914e22a48cf87cf04862ca44318c129247315c5f385e11899236e46d89230e36229c455919f0f321bbc5ba8b49155e437c5c84923972e2e945c98ba1163e1254399891588421b9a46dcb9516d217845c548bd87aa0f6c0cf84d50e3a32aa090c003060a186c37b86430d2616a42e8812107be0f740cf871d0db232ac26c9176906739841ff8e8a8243000c103861b0dee190c34985a90ba20e2c86385af0c42048436f86d918ee1d2c33186650b0602c4048881510ee35c240ac9311226177c4904667892a143a090c003040e186c37b86430b5217441c590c70b5e188440a883301f6160c03b83e3086210e445e8667024202ac04888da917b29bc4dd85df149d20ce40a86f70b52174400183050716431c15a861b0dee190c2d485af0c42160c03b828b07c610e44198877117a198c4a880cf125122f637b85af0c4232ac61080d7117920ce03b86f714ea25640908c20902b000c10782070c361bdc32186930b5217441c585af0c421ab423a8815122a1b4c38e86650b0601dc880819f106610c49418d7110ee248c377889d176e111c53d8a2b182e25da491c94f019e249248ac0030c361bdc32182070d260e2c2d485d10b5e188465584d301ae1d2c2c188db91a221dc52c8a950bc22722468c9371226178449048bd92b221dc48646ef89ea1bba287c73309ea143a40ac00309d30c148bb438b8006186c37b832509d20e2c40a88bc919715842b483e2917b16a436f86d90a5e137c2b185010ba22226109860690670e2421c921a902b431c00184e9056a08dc6a744258a521092287c833233e1bba1c5d0c700060ad41c58213038208dc8634429823e125c214438b8dee16a42e8861b0c861a748938321064a000c863838b0a1e168c1c383e30aaf155c2808e2e8a1f000c89790c6871716a42e8924306420c8c21c838a89d30c8419290c700060ad430d86f70c8609dc2d488150ba2222445e850f225e46b42748d35224e0f8c2ab872c8a1f0ba402d44e98c361bdc32190c704ee000c15a85a9102a174444488bd235a0c8c5fb86210646418c1928ecf11b60c8c19083890b5e1ab451784e9149a25c452a84f5182e473437744e9883e0c8419285af0d5a34d427483e3137a143c24b851f0dce2452274c321064a16bc35683e309d2155c377872d0bbe2254326866513f625ec3e682cd048522f619083250e7232aa444c6f70b52186c32190c704ee000c15a88150ba216bc310843111121b64655828901ae016c46d8877127224542f08922911316a42e88439087a10c42b4856320c6) (ReplayFast.packedGroup 6 0x22ac24a873101de2164056893f097610bc2f0894c81df0004356864d229a08a419980fd12a2256c290873101de253c24a83f10da21534165871b11560bfc217c52d00ee1d2c0cf894b083610dc27985cb11690fc6223895281df03f44ad89510a420ccc114914d0afe19d432680010af603bc37082b305b20a2c0718093015903be2598731025230c44a0807700021ab4368852d0e9615340cf894b05960a6421a84370e36255445a88a7115a081408f91151c2603bc130890d0126238a07ec3330452453405b857f0cea193403b86ad01fa02b425d842f0c7a0fc429680d5033e10d434b87d314d51a5e05684bb016e3fe42d18c03041245521f8c64d0afe19d48a680b704520ccc07e82e1015a12ec217863d000215ec35686e105660a2c07187d307e110be03b857f0af61ab420d819f0a5a1b841598ab3160e1f4c545842f11b918f632686ad0c7a1f4c53c8447150518f68a680ad097634ec08c83330452193403b86ad0da214b43a5819f086a1f4c46d8a7914362a2c279849505921cdc8db4525825610140f440fd86664534114857f00ee04ac2bd80fd0df60acc37080ad0a5a12ec18b80d5033e10d42d180c118f503f669d83330452453405b857f0cea193400086ad01fa18f436882d90516051c07180ad0a4a1f4c54189cd13060b4c10a80ff00c21e4c0f7882f072a133427583f08c7b03f48a68229066601dc2bf80010af61b8429680d5069e0bfc0cf874b086a10dc19b806103de136c2bc8b65066615ec2bf86e10a5a01dc0cf843508361d2c8a68229016e19d432686ad049e051c10792570fa629e454589a5148e29ac49b84950e6e213a101c4950eea28a207ed14d04520ccc0948c31016e15fc33a864d00ee00042bd86ad0a4a080c01e8061086e18f471f8693013a067c07e852d0dc118f619980010a4a4534114820300c210dc01e8129186202dc2bf86750c9a01dc356870b0c7a03f461d852d033e0bfe25d80ac81fb34ec08c82d9028e08443e980fd13ce273454589a50f32097c169873705fd18f621b809d04321a5c0a3819f05b214b461d45259a760ccc8a6857f0cea193403b80010af61ab419e834f01aa14b437082d90516038c05687d314f2273416980ff0f2a20ac240849507e3024c5354203a29a08a4199852502b234ec08c8129186202dc3268077000215ec35681ef0c7a0ec41f886d1254e15a421b85a300423fe4468873105ae4aa4455913d0f32080c5df85dd11a9234619b8a47146e29ac35ac329084118f669d8119025245341148c310c9a1ab43e989e7139a2a2c12f82d30e6e03fc3cc82ff134a15162e781c48a4b01dc21a809d0d22165c385834f0b920fc2199c129229a08a461880b70afe19d432680010af61ab419986e10566151403485251a32046469d87d314ba2734169804501fe1e6431e898304be227426789a51922357c17f463d85b218f22a2c12b00022acc03181e88a4b25344ad85e1127d0cce2bf8675049e0cca101c9a712be245410181fb1386133c4c2433384521b44094914d186202dc2bf86750c9a04ac35683330a4a046469d85450d6a1cc416b92a9115644f43cc8101007a07a44688d19057e051c0f889150bc2282c92a896e922b26ac92a895e8d6b286c4f3893713060b2414c82bf04be1ad42678b070f7b26940ce89cc8d6b297408c812b151634fc2638101007a01140f489cc8a8b1494114914d016e15fc33a86ad0d6a24dc15f8545028d1ad669d857f0cea193416b92a911561e64080803d1966234415f863da1f22272292c129229a08a461880b70afe19d432680010d5a15344a8895b121a25344a082cb0a420afc38d8147227a149449d8545a1f2082444e452583e21cc41659255023e176c45a821912a90e4e09581290f790cce11486d10a4a1ab432683930a420ccc8ba80010fa6153414e82cb0e36229c88a8c0305e613ec27b894b2186253a292c22912b61b4450d82c90d5a0a7453c852323bd0cce1998a7912b6286c52e8a370a460b2419f849701fe12044158794866714941c983330fa625221c9c7d312a10cce00084970fa615344a682cb067e18f438d4229a29a15fc33a864d00ee15ec35686d90dae0b6405684bb07261d2c8ba82290a820ccc29286b50a8a28cc53a895914b2125c19f863d25511ad648689290a4a37fc48e92a9092e18f22a0c0d724e114962a085248a8b08a403b857b0afe1b5c8a686750db20b6405684bb07261d2c8ba864d0d5a13f419989150a4b151429085250d6a28a248ad14d0af615fc36c86d70cea0b6405684bb072601dc3a59175066613f408d82290e62193435687d310f725444a687e912910cce05b857f08720be426c84d5051645dc156887b0d560e24199864890f710e42bd85970ba630b2114c0770af615fc36b914d0cea02dc36c82d9015a12ec1c9874b22ea193453c895b152a297429181190e6621ec1459177061a0a5c15682b1134a279c49b84fd0fd228dc21c8da11306097c0978915045229ac19984731c7e0e2248ac5af0b662a2c2cb92288fd3125c19f841f0fd121ee39980770e96297426c80d705f2067c49b8a37083613f424b833f0fd3335c3f443938afe19d42bd86d905b21b5c32686ad07460e4c186828b01ae236c43d87d3134a24dc28d8a9491b7252c52387d39a760b5c6a643938af6453405b857f0db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11043c281e911ae131c5df89c6893f046427785170e66155441a84470f1e451c15283cd13b6024c48b82ab05e50a962778a6713c60a9404982f312650be64ab894109320a941e6862923210bc62bd8001186e0b9420d80770afe04ac09486ad0d9a03a428182f9086a10cc21b81ef0a2a0cdc2cf85b7007a01843398dfb03ce18f42ea830d0e16495c310849f0a2e1a2c178894b129222d449e893b0f7b00cc3c4c00d0d491a2e27884ed123d0bc608c88350efe451c17882c90d16285a24fc953147e266c427892c85f3140c00080e90af630dc20d854d00d20be4221843f099e127c4a98a511456234c51f899b067e01040198ebe893f00040348789093e255c4a58949129a22d439a84ed023e1fa224fc5b7093e1cd42688d8a85f31e24000857b186e106c17c84990f2b271c3a9ca570bbe2a1217cc515000203a417c800100d2127c4a689550bbe24fa24fc119093e282c51c82c909da46da24fc119093e03644d845038af6000461b8431087210ec21e87190a9a140a2dbc499092e28c2281c00100d203a42db89570a06295a2dbc00100d203a42db8949129a255445a893f0b0e0cfc0218f6a8b6f140c46489b314a6288401f85871e5d140e24f88bb09d30104693449f808a349a17cca5114f6177c4df42f78ad2156c2bf857b0dbe2a0454784f70e6a126432282f7086210ec2a68d7085ef256403b8a4509da111c534847313d6153452c878313910bbe03880b302560b94056826f04a619943c981730ab6106c08b8077000215ec09486ad0d961b4c3ca87d305ee0bbc07580e109be0ebc2928435086610dc38d81c50a2a0be44ac8a45109e268217cc0eb044a0be4291894f1296252445a893d0062352217cc11b0aaa1b9c3a991c7154216dc91742f78fa615a42ad841b05f210c421d843d0a9a1e2428a8d7105ee253c45a84f5023e21ea17bc11909d20bdc531849f14a513a651289ad1442231427a84e885ef046417b89b71366127e27a87e885ef046416985df1496232427a803f0efd0bbe3e980b3015a09bc20d82ef12b229a449a8a8f148a046429184f30b961cd441a89e5228e127a177c7d3016602b413787bd05de148c3c48957121a252c21a84330b9625544a489410b62161c28142ef816602b4137841b0afe190c000857b02520bbc2e5912501c2175c766891085df1ef4177811905ee255c4a78941079a189c8c847d38932125453347898a46147c4a642ef8e661ef42aa883510761d4c8a3889f05de255c1e6894085df03fc17782c90f121bc23dec4f509f228ea3cac55b00ee00043ca84df012603823cac5690ab601dc2bf80010af60254322847307a627ac1d7479380e204ac32680b3112202b238dc57b086210d42e84697841607920b9c1730165195e1ad89688a9b04ac00081e703d2082c0314333825604a48734173a38601c417280770256094c056871d17d9045e0388077025602cc05682e504de094c38e81170666067a08bc071016602b41378c0312a20b9409582530c9a1994539811713760b4c20d8735023200040948173028e064414b897504ce15343f38e130e8222342dd869714de195c65e86d1252e28a234bd25910da233c514800d1f8d16ee2d2843f0b4105ce4dd81730b7625d434b86d10bfe1682368c1dd0cb304ac094865902ce05b479946978002020c0304659825604a479d815f1e9116ee18689bb12a204ac000857b025243e410a820f032a29bc4678061132e1c6401f8a3d0baa16d40198ec482e70c344dd8c41047625440958001025216ec0ac90f9042a065446780610b3e00fc1a98e6102e6399a2ddc9bb188225440958001025225d432b85ff0bfa16ec21a843b1452293c034833700b60114735465792ea29cc0958a6f0b421624251c1d71d1d045e20d823b025600040e681e90ce6079c105820d007a4a5c031897503e2233c5378a2907da099c08b84a3001a33240b8432783ba0c9a31ec12b03ce0214095800103d2082494b80208b9715fc09482b718c208e22a6c12b03ea079c4dd44f780020ab40488af488c7273432989c6878f286c3298a1681df1ef450d407180e20f1c23f80ee885f279c32989e287e3194c32b8a0085ff2a4432c89fc81df0f1c03880ef0afe04ac2bd812910b202cc056826f0242094c36c86e106020c1417f8fd907e2273432989c71da61bdc81c81c3036226121f8c12b03ae4012114c34f096e08a21e3ca7901de15fc2bd8859016602b44dd826f02421b64507819d132e133c2ee8a6e8667031405643278256075c7a04071816603bc03886ad025602b413782530586048469d80011f5e1f4c07f80e114361e4c04887d713ce0a6414242ff869e12e4114429d8126038a114c077194d01c6038894f12b62544077857f025615ec42c80b3015a24fc13784b502421b647e589570ca6075c807407181de15fc2bd822900e203f4370422981de15fc2bd80fd0db10486095812081fb04ac66c407192a212544ad87310a42000435686d10a9a0b2c07e89570ca63fa445388a91156445489f9147093e250405682b900ee04a413a80910472243431086f702360a7427b883b00e2118c20d83c7064e0fac4a540fd92b60004368854d12a203bc0958129016e03f432c894304a621640568301060a24fc76986f70386067449e40fd8d5a256c4a8852100021b442a682cb0e36) (ReplayFast.packedGroup 6 0xd445c44ef8d5a01c42bf87e70ce202dc11280751882051423b87750ad205642d1868a88530aac27742a7828a056405b8c410ad210c421c843d0b461aac31086e50f661dd423b873309fa2fc444f919f0f1a1d7414bc9970852264a0a2c159016e0bac2b4857b0b5e1c6c2e885d3087210f46fd85a30d5620543108877150e236451989ff028a272203ac57f0fce19c405b822500e20bac2b4857b0d5a0a5c03a85d10ba610e438986a480eb15ec00082970da630dc2bf87e70ce202dc112864d00e20bac62086ad054e10c421c843d0c1201945a8830903e2310420d8129038a1dd43d9811b08ee1ccc27e8075132e264c4c6851f0fd101d60948d93005e01d47704477825207143c28a5880eb00bc03a878b0f1a1d0444f807910c60fdc2d98a52854f310420d81290dca0a9c5208a3d148a247c51f8c1f0e6e16cc28b8d9308ee1b9a153c0b7000222d42bd8c371882229c46081ef007a017c1538911126a07f445e803305521dc2153cd7f054e26744d082050b620aac3b842a7825607f445e82a71de61dc470848c1816e000445a857b186e04a422288bf12de243c4ae8977072e35fc77048bf8726006c05848b59882110421b87d5107602c400a926e914f2364459851b11710a5e2bf87e70ce2089403882eb188201dc09580010af61ab436f8297088210cc21c92a70ba222a402188b7093e22aa021c57b0ba204a40e28043122224846c980331069010e2bd85d1025207146bf80430ddf26844538a58808715ec2e88129038a04ac377803d03d2146c4c98043130922a62bd85d1025207144638a39123e307c6bf88a79b2620d61fa8ee0852f15fc2bd86df044a310403886ad052e10c421b871b106a00f402f88a9114e28244d8819d183d229e09481c51156229c4888b21126a00cc45648a7825207143778ecd13411bbe09481c51afe1bbc15588a7115b07f445e8770915704a40e288bb1186067445c48a980e20a5c620857f0af61b7c0818834914f26744888d7f0bdd224645c800b11d120d65a884db03dd0a5e2bf87e70ce202dc112864d052e10f4058883512f225d44b6896f12d2243c39b851f0dde046c3f44835825604a410a801503211f566208129010602048aa81c510750a5e0388c4105d6089430480b101820a5a214c98d0a3e10a23bac129122237fc6c94609825615ec0f38dfb0412174c41d42978afe1f9c33880b7044a01c41758c410ad2106c095857b02521ab414b814703e21a940ca820f0d22174c8f487b3023e18f43c286090eea1f544884785825229d44d0879314651dd627e82f30f161e343a0889f0de6471c02185df00f200bc4ce46a5816e168c487897f0d171aac1d4c2ab05e10a5e05b830d052e45542d1890f12fe1aac178c62109dd08963f3807105d615fc00084350876110c21f882b00ca2d442ff869d028e0c24352867105de03c407386cb044a25d445b896d12de25a4487897f092e047c37783a8844b00040388443086a0bac3f3882b00ca2d442ff869d0612051c2bf86a50ce20bc407880e70d9612fc21d8297087e0cdc2bd83af02521ab411282b5038a17e434546a585d6199405188348d171a7462085690afe19c435586210d161e3c3528a050f0a274a352c201023e15fc095857b0252003421088171f361a946948eaf11c238cc622469d8afe499a112c07105d620ac2ff843b087e0cdc2b480770af6089489a85d708e61bfc3eb8146844b10ec000844302b21f9c03882eb105617fc21a806516a210fc19b8c410ad2106c03b86ad0c061ecc2dd811f016e1a440a3830908e603c407386cb044a194400687750d3a22444cb899313420ea44884891887e10d4620841b0252364c3468dfe8ca315fc2bd898d143e247428d8a328bff0004221843500ca10ec21f83370af60ebc620857f042617f410b85ff0f660a9441d887b131a287c5108651135921ee2bf812b0af604a40068421102e3e6c3528ead1d663a3c75781b907962bb2427c12b0252163440b81b11d6520ee094897512ba25bc3c98968906b110c21f801f087615ec0a391550b76180c37f85d7056a0aec04c482b825608340f347e780e2156c87547d7818602c4135809e8fab01c403b857f0af604a43858d931bfe03e463487d3819e1b7a3e3c01f03291ede4ce85b11341194601980431b7e3b12291c57b00020ebc0948523131a267c4c989851c06010c7b78f6d0ca23da2291c3370af600041d7857f0252364c2918a1f067e28e2291c0331b7e148a3d9c129119e22e446488c50f270cfc6c946518ca2058a3c7c8c1117e230c2a9c2990aa51e1e4f68a41141218e44eb47858aa61a2e48c84ef13fd154e16287b70f8e1f5414245518aa2154c2aa463d93de294c50589d90c731cdc2aac2c50a9d0ea628f83a88a4711fc79045038182065227bc10300e113be5f884fd1905127e10481e685f30be449f804311690be6022804111750bde5ef88e685df02dc095812905dd0bc622180b7025604a415287b315490bbe2cc8aa4854b110c21f802082e70cfc31c41178002018421b806880e31e4c0b98c410836045c038857f025615ec35680b3015a0b9413782530cca0bbc17886df05ee13dc39982a512a629fc4ef81190a4612641e682630c52222c3c3883b125a13d40498a60854b106c09580010a2e13bc17c849f093212542db82a5252e)) (q (ReplayFast.packedGroup 6 0x99c0eb8170810b01c408180848e0710c4377c7290d29140e2d0857b00d6110421e843707a20cdc2ea8a5712de264c24dc00f109d0366094890111f21e4c4744085808601c415382bf0af600040688c37044a1f9c03a86650a2a19341758c41083604ac35681e9014607bc34e8147010a0844101820f0c7a144c06c8901120e22bc48188fb0932140a06cc515023a1bbc5398a4314fe126c28f80d88ddf09942538751017616243c088d513861d0454e463d94ae23f4529896f04ce16243a8451392fa22dc473896d12ee129c2814085808601c415382bf05d61f9c34e814700ea028c06780d10cca0894326856900ee15ec09486ad0a26175461a83dd0109144e2bd8001186e31040f7812b03d2145403b870b0c420f9408d86390b0a20b410d8441066e142c2898d1f02c205b417d883311f90f9621c8bad07c918e60958129023616140ca800701a60bec480890711fa240c31c88fa85f721e45398a5705f6290a31cc4991ac90bee53f849b1ac90a5e50b886f11e9046e00082fa80871f9c03a8665047608946208071025600042bd86ad0236010c38c85bb0b3e0e1c136867308660df427f83af00ca17545a8824911520ea4352854f050211dc3408ef28493000412440438236089403882eb000215ec0948297008637ec0e283dd0ba20cdc36586cd0866039c0328b5080870a5c08d8075044a1f9c0388c41025604a4021843108720f74051801f032a20ec304c6f51c61092636586cd01cd010e175812b000215ec35683370baa10cc1bf82490086079c0328b510612039c36583a8808704ac09481950af617548d480770d5a0c3402184710e1516c64bc85b512b9010e2bd8001075e175445486a50a9e010c34588b6852f046c3f38075044a01c4620856900ee04ac0948297086610e41c68249014620b40c9820f010a02642bcc57b0baa00041d7812b0252087404d845b0c8222a4352854f1e363bcc7728f0719ba3c422a7c5450b62244223bcf751eca0efc76243a98af600041d788a9008622aa14bc07500e215a403b8129052e11cc050826b0146356214bc07500e20a5c178c0a301310a5e310811b044a1f9c03a86650a2a01c41758c41083604ac2bd81290d5a09ac051801f032a0bc411a81470436026c0f4805f0c82174c30487b30eea11dc37a8aef09fa2fc48cf829685e304ac094811b00ea01c417580a3003e06543108225188200046fd81c50b5e1bdc38d8065102a37cc43b86f514b227240eb883282371f9c03a866502361b2c3568071044a0bc421e8441066e153a178c57b000210f421b83af0ba23104220859f0ab601dc094826b08ee071405187750666137c0948103010e0ea48f4411b844a1f9c03a8665088210f419b8437188215fc2bd81290d5a046c2e886df0dca1dd423b82ab0a9e107417891e88a9f15a403b857f0c8a1f3208dc7e700ea110421e833700e20bac2b48077000204a436680e716a2028c34e8083028e1bec042c4731ab101d63f385690afe04a433880751862021408d8441087a0cdc2bc80a0823701d436586cd010a15fc09487e70ce230c411286ad0dde046c15e863c8237153c3818431124223245298a0b13de276408d81fd0c71153e4ce89891222262c45c89870e6e0814162811b0a9d1c0e2bd85d50002039c0948ecc8ddf01c4175800100ea1b2c366808501ce2d442bf81290fce19c4618822502560fb403281e7061a18f63c280a08a8b151401786ee8a8b22cc019891e810b15ec00080750d9630dc2bf81290fce19c461886cd016e089403882eb18821ab415f814703e21e240f7808504222cfc2fb4503823e3592101c1290a89021662087e7044a01d42bf86710af600043658c370f1207bc472807105d602c409581e9016e0afc0a38085042a22fc3c2844522b2080c2d783e484071ab411280750d9a04a42bf87e70ce230c405b807105d60afc0a381f10af600043658c3718821e240f7812b03d202c44728085042a1e1445f85190836080c2c285028bef232408f863c8a3307bc59f8a5284071cdc2fb8bb704061c0c4ed420389d6080c28c811f088e233a28cc63d0a3220da381c8cd141a27cc08f8cb6810b02dc17582bf028e04a46188c410af6086c220843d010a168c2ea8337116a024c3ae84470e06276a3c4c07100ea040c3b84785816e15a403b863b1ff215e43858bff06fa0f742224771857e495a35ad1a9118e231435a88cc8ebb46a451e8a290d6a297a389c35b02be407a03ac57f00e20bac2bd8075054e2d4438992710dbd1c4e2ad8077000215ec389843d086e1f3a389c55b00ee04ac00080f9061a079c26f840500c9146e03b812b000210c4277c06503ce0c3407c42a78afe15ec06887d2828b41b41ad8eb280eb15fc3f38671044a01c40948075028a071435680710fce08942bf867100ea0a9c0a2815909de10cc21b85a30a361b9c6bf86ef8b62231a373c1590042168c19b857f0af604a434586a518721e2446346a5917a1eda345c12b02523bcc772815f1cb5146e0ac8021066e15fc2bd81291166244448f87bd123913be35680710fce08942bf867100ea0a9c0008145188215ec09483af09de1104454851b1166244449089351b2600cc1548ee107ee22b228dc57b00020ebc45481290b621bbc2bd8001075e22a4356851b0af600041d788a90d5a010c45c45b19afe) (q (ReplayFast.packedGroup 6 0x125e0e18075093e15ec000843b086a0ebc021855b00ee15fc24b84a38db21b5c18484de892f070c03a849f01b2010c03886fb0f1a125a24fc20d0bfd125e21d84430832151400084350bd631042bf812b028e0b8c173867500ca180c24b81590b320bfc77a8f1312d63b2224bc1290b7630c431d80a08387036403a843f088610ec21a8043188201c403b857f025604a4189830b016e09bc13c81c30cda0bfc2dd883b07a21c2c3c685451dce3bd40b08f1c87a30c2c181857f0af61b6436b80dd0515036606c80c3008601d42fc8071086a110c13b86f701b20c5c2bf866d07a20bfc21d84cf0dfe17f42bd814705ba1b840828c670a8a3c0a1d1c12923250366038804300ea10d422182770dfe1bdc09480d904720bc613580b084ef15fc2bd86d905ba09da06cc12b00ea110c21f85fd08760cdc21a80430ad2156c038807700021bdc06c830303ce019410f87510f99036603a86ff0bfa01c44518146815f1d4404c408581b223f203ac04300e2127c038804300ea02dc2b4857f025615ec09480850b0a1aa4355867505c6028c057849705e21b6436b82770a820e8c219854506661b9c0ca86ef11cd0bc603880430ad201d405b80850b0a15fc3548675014604a4178449780e2010c2b48075016e02142c2857f0d5219d417180a3025210c413b82f198623fe404f42778afe04ac000857b0db21b5c06e8277246a019418681e6815f15ec3c984a322c90216038804300ea02dc2b4857f0af604a4057808507aa125c25185d318621bdc35382f10ce9128e2bf857b0b9e1b6436b82dd01ba45da24bc4310086156c03880770afe00042bd8751092e019408a82dd1bb5125e03880430ea2156c03b857f025615ec17381e7061a48d46ed4085815e10e42188071008601d405b8c410ad204a40e287b3092e128c04285a30d561e343ba802f0a3726944ce85db1325128e02180af0862227224bc497010a227224bc129038a04ac2d1802110763b8c72c815f1de102be038804300ea02dc2b4857f0d5a146c33a86a70f261e340948c41038a15142518d930836153c44e84331dfe1edc5458a6f11aa28b452089f9015e24c43988521023e125c6fc84fb19a91ede2da8a470bba26c22a7c12b000215ec09481e900be00f41d78ee107ea23245298a390b6a19f2251c9a5133a128c2ed805f132515162a2854f13211e3603b857f0af61d4407c86fb05621b6228dc075016e15a403881290146146c3c68433003e13fc2d186ab038a1e4e2bd91228f1b01c4021807505c6146c6fd80a30ab600042bd812900ca04543a881c50ba21e2e61880988f132484464803114711d462bf857b01a2033c370451b80e20b8c021855b00ee15fc09580010af6146c1d7875100ca040c0f3830d2236376a3a8c51b00861c0e095855783d2227228dc07105c631042ad851b03de380408a451b80e201d405b82e3014610cc00f857b0baa04ac129804300ee15fc0948405020611bc71f85a303220c34685446f8866007c2bd85d5025604a40ca84ef0dea11bc2ab405f8256017a237ce811cb211bc75944ef886610dc010870311cd01d602180710afe19b403a83d1025600042bd84ef113a0b9c0f381e9061a146c21c83af0ea11e160b0875c8ee7295c2c48a528ea3010c2ad80770afe15ec673828b1bb5146e03880430afe19b403a83d105fe127c277889d010a1684173812b1bf607a4222802119ce146c3a887730a1605c454885db15091dce0958129204a3ff475a8f1d02be1d760d7898e8ea324844648a2114ae294c4c9802f0b0e3c72277c57f0cda0f44620812b07da10c421984ef00bf017c0f444ef8b3e0cdc17f857f0cda04ac2779025203640841ac8729946e28b4329c5dd135913be19b82ff0afe19b4094865309de3fbc7fa835903ae26b2329c59f05fe15fc336904e89df167c19b857b02520584285827904ba083c2ea84a31b26497c83381b51e15128e4d2899d0bba26121e8c12b05c6209217fc3d105fe29ca03ac04300e201d424fc437113a0fc609582e723fd01d62bf80430cda01c403a826701610f461f88a790caa27d2133c2e31aa9021609582e7093d01d6021807508662c5c021882d00ea10cc04285a10afe19b4095812904ce2a2c53788d5120a194c00483d11d0a05847494267808620b403a8433010a0d4c2d0858904ce0f4448585db11f90f460048e9a84cf23742ed83d0810b2a4454285db14ad01d6416804300ea0214112c171150a162c51841718b1216345164085808620b403a86f50b423a6a03ac5a10afe19b44c1897d116e25d4473850b12d2194c0058eb4808701c403b812b00020bac3f3864d044a01d43328043010a2d44051869d04ce05c41f684a309dd19ce13487508b6f04ac09486f50aae0fd47458ead02c239f22abc12b02523abc73f8e8c89470fb441685a1188215ec0948441087a020c0298ab70baa1f5406c86a31c61099e09581290ce6099c22082151b71099e095800102520194219859f0f8d05c60b8803d1882106c00085a1105a128c2ab806504ce25f445b89790e520814603455780be18f2251c12901062adc2814267807a106c095800100ca10cc7c78267118a22ec2ab84a284cf0994100807b180e1dcc5398b450b6e02f20b8c12b02522404483890511fa1264219843700be167c00f88af11da065410288e70dea) (ReplayFast.packedGroup 6 0x212004c5b7000215ec1d780d3031a00240b888d7115e234c46484a71ac900264cf88e9001222e20c6ca4311f6231c004c00910f105ce094863f18620a9c04d4171806636fc34540d38a2625ba042c9090ff6237a03ac12b05ce079a038c0a90085017e203834c808701c403a8085008601dc0cf85ff033a15fc02f834f177212e425b821f0cda2d2c26f818d120205cc47f405f80e201d4042804300ee067c2ff819d0afe0de426686710146034c0c6846904c60674038837905d615fc3568075010a010c03b819f0bfe133433880a3088e034c0c6846909622d443268493025615ec09486df09be0e5402f82690ce602ec2c28885066606544458261146625a41e6817113a647a430342618b0a04a42c3858d12f225fc30383cd23d2258a02fc03d14e628c450b8a8f053e098405d877b0f02206c3a0826500be01544e388d7085a002c67e42659462295c268841f0a3e1002130c12b0252098413289e312fa025c8f484eb0326001c2c2859f19260f82223c28b05620ab404c42638252098c8ec809884c701dc15f80f8831b01c42bf8075010a010c03b819f0bfe133433880a30c9a124c0948d590c42190c3658abb14fe299c2238a7281a701c40ce857f00ea02140218077033e17fc266867101461934094890101a612c46ac88ff0c861b2c0b9c4471205034e17580a3120e1cd44808b5100ee067c24984bd11f22b9c27b84eb003e0ccc069818d02e62de42cf814704c623f47fb88f10a3e172c48487e909fa237a27bc8f90046169478f88e682e723e4003801f066601542c288fd083e05ca275c12b025245540ca82170b3d133625d866501610de60388075010a010c03b819f0bfe15fc0948675229a028c17dc4b304071a4c6ac419d80e2040c0388379054e06741018e0105f6010c042841486f3010c03b8085033e18d4258837901351206081841686f3010c03b808517d9067604280710206010c17d8417033a010c03b8085033e0d3c5dc84b9013506760218077010a2fb4038875105d601d406780d105f6010c03b8085033e124c09586ad0c6a12c427b858901620cf41bb837904a6193402f8415072a13340ce8a0f141a120450844cd937626fc4db84818a2e13ac24084cd105e20a22dbc11f0b6d18d603882fb069e040c2c445b7823a22ba2c4c0850086105a17dc07102060bea291c2bf054d10660008211040e019217dc04300ee02140cf80c50c6a36ec021808500ea106417d85230b6e16142c44639951e1fec49945b7808601dc042819f0c0211a40014589808601d40428dbb0c6a01c409582eb0162094c332841905f6148c03b819f0b1211a425e458980e218d4058812b00ea0bac1298665008602146dd841905f6148c0f4862100ee067c2bf84b10006190c90f86cd0235148e03b819f0af604a48f48239224a18147fb8d5915ce232c2eb43e1817219cc3be8a8f1266467c27e86f285f71064095863500ea01c417580b104a607a43328dbb22ea010c03b8085033e15ec09486ad05f647a411c8895224a0adc15c8d5915ce174c25883e10b3e0ea4199808e85f701c431a80b1025601d417582530cca14540f4864d1b7645d40218077010a067c2bf81290d5a188429184bd0006190c94086cd0df207148d48639023616841c6800701a60bec48388e70b122412291c07708d2067a20cc12b0c6a01d403882eb0162094c332804300ee02140cf857f2402010c03b8085033e128c0388635016204ac03a82eb04a619943268dbb22ea010c03b8085033e124c35684bd01322b9c1f180d1054e03c40a3870b0832494c26790f90bf60074291897d12de1cd428944198af6167c2ea83330422083c20c85b70c7918d60218077010a067c03887510c6a453425d86af8966026a31ac071008601dc042819f00ea17fe2a785b3818a02c22a7c12b24050216038857f0af614c429e80850dae0b741598107051501d62a78075008601c403b80c90b33041c0cf454f80ea0c2c021807100ee48d404280c9033d0bc637a88b70d5e239a03ac075061602c41358fbc80eb0bc403a804300e201dc083819f094712c404f4075816e010c0388107062601d4081869d0b4a0d3c30384a28a4701c409486350dea3a6c29182a70131148e1a7857f025615ec09486ad0b921b2c19b805b145228c450f8a2b1442147c39a8d6089470c4c181812b03ca105c396889c8833169401188e712d2142c45b800b1d350f464b7897906260c0c09585df03ce257a0e1c90511d216cc48440d98b6225b2042c57f0af614c429e86e080eb09b4058404380e201dc0218075086a10ec221843f01b2070c042830b016e0f4420c870b0f1a1514251852184e60262251c01f188204ac09485bb10761bd424bce4f1fce3932042c075088610fc0e1801f093e036421d83370af6000421a83af00863104038812b0252455424b84a3099e02143c6883b1f1e15143458e571ca639547278e4d03620ef457644a380ea127c21d857b000210d41d780430ab601dc2bf84a2892f070c06c857b008601c42bf84970db21b5c16e88950a82026224bc0770e1646247f641c380ea127c06c843b087e0cdc2218435008631042b4807100ee15fc09580010386125c29084cf0e160c0415f87b30a8a079c03280a30cea1a9c239852305fe28a451e8a5f06523c2a290c075088610d4021827700e1)))) (q (q (ReplayFast.packedGroup 6 0xc2429180e68013010c05280430a6e15fc2bd812901ba002404b808502e630c45dd819c810b04a400480dd056e021418182eb0f1a08e2042c00901ba0adc03b80850ea203e2042c0850256007c094800904c6065417881f922b2010c29b827f80ee067c0958129032a38c474d89690a1648247d04263a3c6485210fc1291d023aa47598cbb1cb107e60218537090e1cb2004c009013d074617581d080130374131875105d607e415f808500e2010c29b807711620024385821f016e379210fc5af003e087c09581290bfa17e413f8146843f007c2cf821e852f0a5c43788f30aa623c2004c043000215ec06e826301a22bfc29b81f9116212a40678085003e01c409581290d5a188437b863b038a2eb41f2878f04ca10d41a68491020619340f48009032a161408d4009869a04a40e2801f0b4a0024130887b0e6a28c2132c01f025604a42cf8445032a13bc112846e84c703743b881f884c3239c55f897c83f3037404280430a6e15fc2bd82a7013e07e43228261033b067436c426185ba111a0fcc0430a6e01dc254819f054e15fc2bd81f90dae1b7c175844683f312a413140dd810a010c29b80770afe15ec1308099177603748af84a9033e07e436f826397a21b5423941f9808614dc03b82610252026406e915f0952067c042801f04c609940388c31057246242d282390b5e0c0c08a837903f21bd411280af035e3a021bcc001086a20ac03240dd81320374021853704ca069c155826101322eec042801f04c615fc000857b0db21b7c175837918fe190c5798bd1075310d421d83ae86f3168c0c686631c5509fe0ca827e84ef04ac09480b7095a2c14355426584ee09941308085003e01c4021853700ee26244c688b91122096c252842d06f20264131895d0402457c58784a90a8a067c21d818d0b46311a1bcc01f06f22574131809886f316bc45c898d085a129412d8891008601dc100915f161e02f425485450f02067c5db843b182e2672155c04300ee15ec37b8003226a174c25492a284ef098413b809884cb0984042801f0b6e01c42c0857f025604a435688f311f222bc46f826511d207142d7827711e2095c15182ab038e246c18586ff11ea064448482c511ce1ccc431820124810aae0f8820f040e084c473854721ee241213bc129038a010c29b807700020ad491a81c1060a47a41038213022a000c61a879300ca11a43a54265915e237c00f809904c6239c37a827684c701dc095812904e613ac0c891e90c7e457a130c26102e60262130c085003e1ab4130826304ca14842754265803e04a44b488e7116e243c005827712ba09940e24277805e3942132c5af099e17344bf896d09f20aac41e886284c70984042801f0afe15ec09481590dea1694057826304ca163448e88c5006200bc50f88871319099609488d7126600c40178a43110e267a131c085003e05642d286f51d350986042801f00e2167c0c685af043f18240fcc12b003e04a42cf819512ca25a447388b70a1625e486a8873110a433a0c6c12b003e04a42cf8195038a06344b488e712ba22dc285890f001600bc72c418d8b3e007c30440af825604a424b4085815e010c04280a5013102be0fc80850086029403b857f0af6027c05780f91f6e18c2057c043014a02140fc853700ee12ac0cf843f015e0a5421c80710d5a04140818751019e14542db857b00020ebc095872d03d2123c3ca88e50a3206343c385f71aca129c47988f10aa223d20fcc085008602942bd800100ee0a5429b84ab033e10e41d7809901a22f44809418d83f2081445d40af816e021402180a50af6000403b82950a6e12ac0cf8439087e16042bf8129031a17443c985d5187a1bfc6f281c700ca0c140578114831b021402180a500ee0a540c6830d043e09dc385878d0131087e0c683050086074629b8c7e831b010c29b818d033b0bac63f418d808614dc03b84ab033e10fc14a8075113902160218085014a06340b9c129186202dc021864f02e63792042c085031b010c052857b000201dc14a85370956067c21c83af0afe04a40c68065021e01d48f4915f088e2f44916418d8086029403b82950a6e04a408a8b5106020c0c13b823901f20376320809a810b010c052857b00ee0a5429b84ab033e10e421f812b025204140818085000e2af41bf83871a6e09cc0e881930baa47a410486211c3215e432680cf01ba1e5443c88e911f600cc45740dd81a61a6c08d88790bda2a12069cec51e363c1c78883ff24bd0216021853700ee12ac0cf8439087e16042bf857b025202148f480d30ba2175415c81c681a7010c29b80770956067c21f82950af6040c082812b025202148f481e50a2a02940008439075e1ab46ad9189054e193c2a2809b0e5a123c23983a911520df406e86a5032a1a2c0694085820a010c052857b000201dc14a85370956067c21c83af087e04ac0948621045e08d43c98147038a02145e0836b06e606540c6821f04c2067446b88b715522352130c99f12ba2aa44ce421f94862904554896c833b04ac0948195038a05c42d880331dfd063609481c511d2239c47d8171115d021609481c50206010c052857b000201dc14a85370956067c21c83af087e01c42bf812b0c9a19bc0f4821b032a16145a6808501a21d4c33988fd11d2240c47d88af00660e5c77040858d5a151412486390ce6) (q (ReplayFast.packedGroup 6 0x15ec09482a705f20b7444e85d505be1b3463f828b061a0c2c15682b1056a2c4c2cf825d04223d5402281dd238e386c7fd42b5800201a415a42dd800201a416e80771f650be615380090062010c29a80cb0566227403b80f9000201a416ed253056b046c2a28ebc854f010c03b82a70a6a032c44e82b30b921c2a153c009008601dc14b8129087a10e421d889d05be31fc1458719033a0c34185825c852f067c13fc4af015501164d389d9008a2502130cb3f064e26ca124c4a9224108961a6812b04260894117835b0487075c7a1422f8256075c7a24225945a177c51042138256075c7304211844a142a103c9ad138e16344af41f983ae3cca0b9c58b0ca628da08fc12b08250456095800100c607a4094811b0cb2014c72f81611cc102be2bf857b0dae150436c4085815e010a018c031025207142e78115008602140b9846b1a0e047a0b9c085006204a40e285cf022a032c004804300ee15fc000857b040e10c40b9839f0dae1b7c16f872d1bf601840fc40858252071401885cf0afe15ec441912f010a1b7a103c12b0002002403181e9006204a40e285cf022a1734021857f0af6168c0ce80b7095a1aac35480030cc618fc04286d6822b010c255811483f310c420b81d18906067a0cec0210b420004030811b033a071e4af81c392f2177c4b7417390420f8a042c0430252071401885cf019602140b98ab7060a1cb43358c7f00120aec4a38001040e01843f2820f03e21734356824309b61cfc92d80210b420004030834d0bee146417c85df12be0676112805282e704a40e280310b9e15fc2bd86d704861b62065c0430afe15ec2958f2a810b032c0188129038a173c08f85cd001201dc0958001033e1c6c1ea806303d2021448d830522ee038c369889c810b0024021857f000215ec36f80e10109047e09481c50062173c03b857f0af6084421e891b0cce067a08ac04300ee15fc2bd84390e7e3cac0cf40cb808612a4050403182520714004804300ee15fc2bd8031099e084c6b7891b156e0c0415a86670dbe1b646fd80cb0886067c25787430155032e2bd857f0db21b7c3338009008601dc000806101960ebc38d819f082e120c39640cb801200040708085008500c609481c5008615ec61e80310a6614d444e40318afe160409481c50af6174415e81c706261e4c0218077006200fe0cf88b1006b12bc6ac4031825207143c9857f0b0215ec2e882bd038e47a4107831303e20c140048c3d0002032c0308077006a45dc07c8115006205cc0ce803f03ba22ea01fc00905f216bc0218077023e070c164803f1226269c4e189b30546097c14a8aad0b1626b20e1c00900861ab44aa89410e6e02642aa80a7128506764a288c3007e26aa0b9c12b02523c9c72e815f1e4900c649d88b712be25b44bc896312ce243c01f829909f600c42f741158ad200240008061008601dc2bd802106ea0a541c383af0d56045449d88b709d225ba08ac0010012018408a811b85f207744d941158af600041d78d270ee61e24761408597a2028201ac569025207143c9857f0b0215ec2e882bd038e083c1898009187a032c0218077006a01c414a889c80e3000403080210b461aac5b2822500a607744d688bb001a3a6a029c6591cd500d600480010d9a1b2c0744009808601dc2bd81290a6e0024029925301ba10f401a81c50196174201ac115001201dc021853700a6037421e8441069a494c04286ad023603440528105033a01c412481d1006901c600480530086021408a811b00ee14dc06e856908820d3424880a501a201c42bf81290c9e1e2c337411b8af6000403b853701ba10f41d78bd1014a457a08ac00916f201dc02185370012014c21b819f010a136c08a408580ee010c29b800900a6021421b80dc822b121440c40dd833e12bc0e1408581ba014c00480430a6e01dc2bd86ad010a0a9c32782eb014a067408a819f088210f4221834d0ba231fc37280358b3e194401a8abd0a420cca08ac0dd010a010c1538114810b15ec00083b30012010c29b8077010a10f40cf88b1156212ac8ac408580a6002492980dd02e60924291805300120bac0ce8043014a1b342bd8001076614dc03b90eb18fe1934243848f033e110406585d50e161884042821504c2089408d40858c42014c02180a501ba002403886ad010a021c11780070a3207e443c82970b0e23e20fcc9fd142e154c4f141738af6010c29b80770afe1b840b9819f0012014c16e819d088622720e1c08b0112085455e419d82561a5a0b9c0dd0ea2010c08ac0a50952026a06ec053008614dc2bf857b022a2d4416e86e0819704a415e894680a7010c0298077095e12a4081915e815f12bc254809e810709cc06540538012014c02a80430a6e01dc0cf8443113a15ec000800900aa010c29b8077033e10f41d78441066e014c0408083088615fc095812905d631fc2cf8195014a040c26f80af01322eec36f82b9028e251c1e8827f0d3e1a8c34d40af8012010c29b8077033e110421e83370afe03e415b809f057e19142394035888610f42bd85d5025604a4220859f032a0cdc05780dd028a243c4b6803512b905162cf8225028a108206ec12b02521104221859f032a10f40e186a5238e140c2ef8a40815f04ac094859f032a03740e186c3001e02ba06ec12b0252167c0ca868b0a163c6a042c001028e) (ReplayFast.packedGroup 6 0x41aa0fdc12903f63cf20f8c117130a04a40f883e9087226cc08d834d03f63ce41fa8f3683f707ec0d88f6c83f706c469141f1917626140958129136207c419b837f06fa06520f8c0331b7e3bfa0c7c00900ee04ac00081e90412063c0f382db05ba067c94b80812419063606090f0823b046408e88e2805f00bc3a2862713c502ee04d80a104ea2252057c0c106650216366896680f3129c05d403f87960c6a017c62d0e890056021801500f22e9c01f830304de02bc017803f06260c0c00a826f04da021409581e70012010c000818d00d2022a0c6c077052a008c0474085807e0c2c03b870b005e0c4c095830303ce00540218ba700f206342e4889d0a6602140cf418d801200fc189812b0606079c0008061002a09b4017804300f215bc01880770af6175430385a5052a046c0f8402f807e0c4c095830303ce0054137826d0616010c2b78031001201dc2bd882d0b76045c0c6870b005e07ec2ea8435022a0c9c4af41fb8b9210e4218819c831b00fc1818043002a09bc5d3818c807f010c00a8ba700f215bc018800900ee04ac01f8305061a094c24680a7090e067c0fd870b015d07ee182812b0af604a42fe802f0baa10e438c801f086206542a6819c807f0054018804300ee15fc2bd812903f6051c16c82dd0db21b84385803f03fa07fc1a68431086a17520ffc73f087e17520fec569049e12420fdc01500f2010c0538fed002a0c0402180a7031b01e4057c0af013101e6021857f025615ec09491e904d649dc20e82390cd60ae436c4045801e3a6a01ac12b00ae07a200ac0770086005414a812b0252011401a91e903fa079c8f19274806b010c00a8079006a01dc14a8337013202842578472808b00d403b8043002a01e42998031001201140038297083610dc08b854501f2261448988bb136213ec34640f9825607740eb8eba808b00d403c8043002a14cc03b80310012011407c827f033e10dc21a821a81f314cc03b829501f210d4613819f095a169207cc077052a14cc2bd85d50b4609dc07c8211086e151477e40f980ee067c04784af0319011601a812b0252011487885210321011600a8079006a01dc0218295066e04a418991e909d612b43e6403580f201dc0218015052a00c4004812b000215ec0948035008a150c0ca818f00c203e427591551bca0bbc182830d015e175438540f9808614cc03b8295061602dc07c859f1c0210d420a418f825604a410488a10321011601a80770086005414a8129008a10dc9064083930a22ec01989b0808b14cc14a819f095212bc00f8215166247d4041825c806b010c00a853300ee0a5401a8021157a10dc6b54035808600542998077052a063c01a84ad0d56067c21a85a2806b04a403b8043002a063c01a8079052a00c400480010af616940fd81fd00c2011415b82bf1136175c62c821103ba3d52022c079008600542998077052a00c400480f91c0201120fec079002a00c403b857f025615ec33d81e70baa0c0438582fc83f701dc0218015052a1694094818f006a01e419b853300620024095857b060a0c3407c8e01008a07a433d85d504221c2c05787a903f6017c237809303fa1b9c35a887b143a00cc4c641fd92d225744b988b712da25fc0198d4883f714cc0cf8483081d00d62998437033e12a401a418f80f2010c00a853300ee0a54018800902560c0c189830b016e079c07c8e01168601162d28077000215ec0308415086a09942ea8211008a1c2c7aa81dd113501e60048043002a14cc03b8431052d00560188009008601dc2bf812b000215ec00a81e90a9a018c18082db05fa0b743858297005f110c9424015806200240008069031e00540fd8985127e26cc4d488bb02320b3c293842303fa04043cb84c70e8201e40178913015601144d382a104ae359c71e41fb801200040348326808b0adc1d14015802a36ec000800900d2010c03b804505ba0be41a68260808b002400a818f050e07ec12a80b7008a0e1c0ff404580020024034818f02523cd40fd80b7031e0054000800900d200c41938985127e26cc4d48045138e386c15085270e6a09e463c88ec83ff002401889a713b225044e7898713c60464167852703e61cd45de84c71c7a0aa44f286cd0bc2279a0fdc18f002a0004004806900622254184821503e107e6095812903f107c60948f35064e386c4d3418f802a36ec000800900d2010c03b811b064e09844d9834d05f214d416e818f061208640ed418f80020024034811b06262c4a022c031130a07c40fd81ff0612257c4e1838f031e496200ac001001201a4021807702520a9c16e8015008a046c221838f04320be40cf8607095212b425791f50b490116000800900d200c40948f35064e26140d78ebc802b0054000800900d23ca200ac2a705ba0024021807702360be41bc8015016e12b46f286ab05da168c10a8146802b00240218031054e01dc16e811b05f20de4022859f025604a400a8194808b167c10882b5008a0e1e1d180aa86f301dc02182a705ba002408d82f9069a00c42bd83790572174c09481dd130a26cc1ff8d9286f30c2c186807700860a9c16e800902360be4018804506f212b413b86ab0b46005600a80aa86f30c2c18681290b3e097410882b485f312ac220819e85bb010c2bf857b0a5647aa15ac1dd0252386c7ee42a78002002403480310086))) (q (ReplayFast.packedGroup 6 0x222004c00900a600542bf8043006612b425486430dc6191c0188559055612ac2b48821095e1a8401a8d1709d60bc40074035806a007a007c21d04c613ac0204009802a010c01980310ab20aac2558569104201dc004800f07d626c2007c043006612a400489b709e612ac4d68329095e23b425689c704d2005431086a10942001c00784eb12bd002602980150afe010c01984ad095212bc32380310ab20aac255800904e613ac00f8333042a34e2042c11d11c623e447f914b1216109447d404584b609a44fe4009808600cc2428043006612b425585a5001212bc08e80150afe12a432180310ab20aac24985690c42180428a8211008a24ec4ae897d11ce0b4c0f982690d1e22347098b6505360212022c0330ad2156402184ad0956169400a80310556180410884af00ee2af4065898d008a23a2065c1f5008600cc25684ab042212bc2ac8077157a169400a8031055615a4410812b0252032c0a281b1102d032e0218033095a145400484af023a00542bf84a90c8612ac2498621129228b451888f905a61774134868f146e22343668e130536281202dc12b02521084389881680a700540218033095a00c42ac82ab095615a441084af00ee0d3402d80cb00a62af40ee85a5130a271c47689ad0936257a029c043001200c401980150ab20aac256857f0952191c32186e300a612ac2b4812b025209cc10a8193225a167a065c0430066002401880150ab20aac256857f0952191c32186e30df6014c02d803d20fe2acc13f405b808600240188033002a156415584ad0afe12a432386430dc6014c2558569095e016c02fd1430b3d016e10e882108ea01dc02d8abd04e60cca02dc34d02560004094819500b601a40e68adb0a2a084402f8eb320463ed47fd405f825604a40ca834d00be25744c689950842205c1948d4a80bf04a41a6812b03623fc47408fd31fd606cc0d5835b1292288447c81230a4e31e202dc12b025206541c7805b04223de40d88f3a80a712ac1a685590ad2208425784ad025600040948063003e098c0ca82f100a6046c02d8e6d0362397a029c12b025212ac2568263032a08742ac85691042010656d8211043d00ce00a8031001200042bd812901a6014c019805f01960ebc89a81f108860a9421f834d066e07f46c981fb00823514770868b07ee25ba020ca391296010446341fb836a07ea0fec93d1326010445c41fb8af600041d781291b2636fc77083f7147107c600a8031019644d402f803300a600f40048077033e0b740b88ded023505c609581f08197017c0198053007a034c00a8009008601dc09580010af610ec59c819f0b7214d406582dd19561174300811f071e07c408d411fa3f60e1431d85a480bf00cc029803d008601dc095805f033e14d42ab405f8066156c02f403380a600f408f80d3002a00c4021807702560a54299819f055610dc21a8431004207a44af89851362270c45d85b500661a2a029c11f01a60054018804300ee07ec14a8533033e0aac21a85a3086e0084095817103d2257c4e189ad0b16014a0b8c431066e10d42d18437004201dc2028acd02e225744c6887b117105c62d180210252364c0b881fd12f225a445b896d0d2a0d7c019867c83fb0cdc3458d4503f905c619b85a3004203640fe81710b6a23520fec3370afe15ec50f887b118d07ee0048043000207f402f853505ba1c0c034808185b6153202fc11f01a600540188009008601dc0958001033e0aac02f8439087a00842d18063022a07a44af405f800207ec0348063252e017c2a6808105d2146c19b857b00020ebc0ff896f14a628e42da8d450d1507fe19b81ff1482176c52341ff8252364c2d181ff0b6216d46df8a2d079610820ffc1291a8a20d20fdc57b00020ebc03b812b03d226144d989b1138616d40fd86dd069a0dd417c817283fb047c06980150062002403b812b000215ec0fe819f0556110c152843f0876018c19b83af03d205ca0fec11f002a00c40048043000204a42ad852b0a6a32ac7af898500d2070a0f8c2db1999070e59d81af03623b1202dc12b025225744c680530cb2016a0b9c95f130a26c40b888ba823f000400481cd02e601a40ee804300ee15ec08f819f0a56032c2dc81c3008614d400a852b195600c45e280f883871be400a411f800200240e6817300d2077406980150062156c155811f087610e421e85a3004204540e1411f800215ec1d781f9025603e419b837f06fa084c0eb8353023e1e7c7a5417383ba07340698015006200240218077052a14cc0cf82ab022e10d421885a3066e047c07c8211031e100c248866302e62d92069c0150086034c0e681fd01a607340048077033e045c19340f983f203e40d7899108ee0f141e58f60831f073408b80010af60ebc21b8435133a2354520803301f1034e00a80310012010c03b80010af6063c0f885b909aa067c15580d30752270a069c077033e045c000857b0b7226142f581ff13660a543a5843708060cdc4d888bb092216d40198c8901a507fe2f58077033e24fc09580010af604a41f683af087210f41a688bb023612446448195000e007c68a80a70ede26a426390de83e3063c00a804303e207f62ad85330a5614d4655912d113907c6018818f130a00540048077033e0aac08b81f1088210f422184371362270c4d9834d0b6a07ee0fd83ff07fa) (q (ReplayFast.packedGroup 6 0x118c35989c9052e076a24cc101001201dc24ac52d09c1118e20d89bb06ea15fc33684631f5d106e0808009076701dc29584e08763167c2e482a686eb040400480770a5e13821b9c9b1136e0ca44d642418012040403b84e0823326cc4dd833f13590406004806f0232284426280790af600041d883b30b1a01dc15e899b06ca2a04359810115050466004806f0b1a01e42bd800107620ecc09481190482389450d86b114320d944c582bd1f09090608c800900de26ac0e8c12b03ae3e5208cc0790af600041d883b30b1a01dc26286bf0d720af408c810195fa14e4080411980122a541b289a48203040403c857b00020ecc004857f0e4a1f146f082e505d612ec055410180f200042bd8c370b1a00240378077025604647d2908503a2040208cc57b000201e41d9847507da002484b90a08203443c19381e9139a26fc35f89aa80f300242c68fa7099601e41f69097218101e62c6800900f213947d384cb020229441f783f31b0235f484b88470aea33dc864881d0ffe0efc08c8cf30689046619f85c108b104062c6807709963e941a6917509563f04095812906ea0dcc0ca82411c6225da03ccfa31f4e16c42c6800909ca132c2628a5100f229b48ba8fa507ee0fbc19f8a2b00ee39d400484e504820df41c0819f14da01bc50884c50b1a04044ef841b15021acc541853d12a60b2408c86eb14c1046608c87330a3e125427a877e8837002457091a906ca266c15ec1af1da1040673a800909ca131415e8a81020211c48d485bb06ca266a15ec00909ca09042c282bd12ee0e4c53f84990dd10af6262812b02be3e52120c12b025206540b4897680f316342658a51001201bc50885cb0836277c0808a810d662a0c29a80790bbd0406004807702561c1c15e8c7b0b6d01e6233858d09962944004806f142201dc2bd8ae70dba3e9424883f307ee01e454186b315021c141ee924d087e0cda03cc64d00120ee433189f714fe095c16282410fa222143cc810112a6029403c890288372944004806f142201dc3ef8a810d662a0c29a85df08ce2b9c04a809708361b74481892d1f4a2d7c27e83f30cc60e9c53f45df80ee45648d484ab1db1172e004806f1422163403b8471175a46a42558439033e14d454186b315020d944cd85bb13be08d438485c90bb629ea2ddc57f043a04bc323839312ed16de4cd812f12ed16c62c685b11f4e132c5288fa703ea16d61fa8fa48b630024272458d80123ec22c4c0b30b0f0b842a6429186be4414148411d995614e408e4581835e26ba2bcc66d1baa19d22b7d1310081159e70e90e122f115562d585d68aa31d5c0244547891e02ca2a0c2df0e55148621f8bea832f16ac18c81970a421752293c4330f5d148e2d5924c8a430af465c451b83ba075c7a3451997d6180a28bc5ed03ae0e7a15cc3650e120ae40a04515825204ac0ca4513836226ba27bc5ad159e300427b41d18912074202fc36f00bd0dfe1bf819e8a230f5c94e450f80560f6c285c5ab00562b441d743db8b560f6c1ea8b390b710eae2fc91d0869316ac35b83d90dda2bcc1d5834917d5141629585330755140e01492948a030ee460e80aa89f70f741bf833689f32b3c28082f489ef102c93c83d3069612140cf44f3876a07b2277d29f1f3113a663685eb226105360ea814d21a21a04628829b0f5a0b24853839d0a3a477a26fc371175913061e584c089a30f2c564832c899b0f6c1ea819e85db06bc17644c1a1f6331225ece6303aa3a1a0c3c187028d129e1a6917509163b62252c12b221512860ba8177028d126e4258497835e1e9489942718ade09c493f834e890706146b6822088df334c6db912688d71efc3dc87630fea433401c832d001a04c2134c2690179117630d86fb0c89111e23f888e888b184c38785e4884b20e4866836102da33d45ce442382da2e7220fc1610827075486b42238b2a19dc88b8670809b03049068023042a01340c9830304e62bdc04c404f8182088c0bc804e84170d4c5f4404f80460074027820b1625103e85283bd226d10161ff8d0d18dd10060eb814c87d700ac26d80e887cb0d6c3e543e1877e383463a43d192c2257c00243cd804e01a21d4cf7f20e20fdc83b43a3887a02221cfc1b51c410e1e238809e86f31bfc2e942fd983a0384074850521250be62d6910682cf059c342416582ca0122176c2ed05f22f343168bda85f318ac3148bce85db2ed45d9862717610b761b68ddc85a709e45ea42cf8c22185c82d42b78606066a15ac1b110610aae1fe88308553077c60442a78b4a45142cf424383ba090a152c691036619c41728cae853f077c6fa4297887e165c04e426583c2091c947426184a202ca12ec3052511096e87e800284ab0a7c3bc423988d2489a110c60d21e5087e0f7826083ff10d427741fd9dd23e820fdc55b0acd04762d4811c808301040a0402f88b600ba0fac37124c107c6139850e828b14440a241b38c3238fa0d5c2b3169d0516280874a823b186c71740d38c263cb2065c6910c32190c15c8cd280a719c429a866e8033110400c911080872e340a94041827a46a419b8ae10b36176201acdc7239d00ce0d887a30f7e04c409a81a30342097c0fa8221058e1f82018c3bd036242c485284c10fe61fdc84c884d0f4a068c0d085bf026204d416381f5053e1bc412f9240802b12b40cf400f8882) (ReplayFast.packedGroup 6 0x1e60008057014a01bc03880e301c201dc02a84bb0a66067c2188437086a029c05b80090dca06ac2a284630dce030403c841b01f901e603780010252028405d84a30c420c1412e8b231be501c603780f1001201e45968055016e02440378057014a000406b80e900ee12ec299819f086210d42bf8129038a118c06080930c920c5c13b8de50b46082403884dd031e1774077407980aa01dc25d80570a66067c2188435014a15ec09485d501a630f40e080c1022e0c1410785a304fa2fa405781d700f1035e03b80550976015c299819f086a029405b806f001204ac000857b02520ac406b828d0b72322c182811703de2fa42b5818d0b45037624a80dd0562040202bc0c1069e015425d8077025203f402b8c31012204040cf8435086210dc38d81c5028b15142318efe820301bc000810081fb015425d806f00ee000404980fd033e0406083852d01c503f622d805507da002403b81290ab610d421884370f92034c0e2854501fa118c31d870481fb396c7838d731e21034e218843500aa00242bd871b0c76493202bc055097601bc00480770afe00042bd8129014203c402b86490e1203740cf8435086210dc0698c3d234d03760378009020e125405982d90519034e03b805500de028407880090afe015c3248709016e15ec09484350862175461e84ff03820c141a78431086a168c05781d7069e10c421a85a300f202be8ac8001135a0f441b9842080f3168c00487c502562d940ee86d11cc1015e02a806f014203c425d800900ee0004769870700ae02cc127828d092a03a40cf814509ba10d438d8d6f0a4a118c03c807080af015418b858500ee01bc05080f100121c1c769857f22b212ec000857b0252040c08380a301a2067c33a8afd086a10c421b871b1c4a0714231807100ae01f6095900a80e345641b9902c80af074c0ea847708f1015602b807d00e215642b480fd00de01dc057802300aa09b405580b10206037202ac0af01fa008c03e806f00aa040c6e4402f805e10bc4ed40b98afe02a4336826680ab04ac02a807d043203f405780230252064c2c28071000e124c0378009000202b405584a9090e0ee46aa8121058603a40a2809f025604a493b8621010a02e4437877b1522255c263852901fd02be03e832b00a901f603880fd025604a405784af0952007c03e819509d6478c04f407d80e202bc243800900aa156439280fd095e007c24284a9178e124c2d282f10cf6027c6ab8e3105e2169400f812912d225f447388b712be260c5d18d9b04d210b40fb82d50f022d543a0807d036e35a44ae40af80e215642b480fd00de0d3c02b8c97082d016e2d28e9b025612f41034057818a01c202ac071018a015407e810080ab01c4004805500ae12bc243850080af015403885590012015c56f8c1d0165015e004857f1bc10156038857f078e03f405782110b3e01c4037800905da015402b8be3018a008c64b80ab08ea2f1c11d8b650e52016c75b80d31d690bb603885590ad203f417684af069e105a176c0fd00e202bc06485590ad204ac625830504a6105c24280b0819315a418980c9189502be07e859f00e215642b4806f025604a40ca80c71be20ccc1368481015501c607e806f001201dc2bf8071020a041c0cf8435086210dc19b8101014a028c1a7872b0ce20bfc157827901fa01dc0378071020e067c21a859f086e04042188337014a0d3c2bf80a30ce20414004872b05fe02bc157c59f025604a410880211ffa4094832906f1d6a057c32b407181fa01dc0388401092a067c21a843701860402038c0fd00de01dc0008071092a03840cf8435086e040407880fd00ee01c424a819f000201bc07084350b3e02bc10880e918fa00242bf81290122024c32387070e3635bc23190791e360bb47fd40af81fa02bc275407181fa002403b812b025210cc299819f086a10c421b859f093202ac038819301b30c14186828c80e3167c03780090afe084401080d90562024406b8093051a322c32382df00e1036600480d9055e131648d830505190366095857b025215142ea8e591de23b8c78d815f01b112662cf8009014e0b6400f828d0a2a0ac4157821105e2151472c4433801215fc0598de1024103f603780770afe0a5421984990f5e067c336810701fa125224cc06f00ee0a5425c80ad020a0c7c004857f025612641358de104a5128e00482ad0519126625c84a2885f00bc3a2862914cd09564ee89d113b6269c21789e713ca00bc16384f504a9125603780010a5a14ec074447993da275c60f8a41118e095c1508aac88c715ec2ea86a52479106e20184dc801726b4476800b117510060049298878f121c33643b3835e1002101c0b10406153a1c4c5390e490dd609591c4848300042c380688453121c12941db8256146a0e8c0ad077202aa037c1d100dd04062cf812b0252007c0ca821105e23a6a03cc57b0a060c9a037c00902020ecc004810100ee1254004806f03b60dd450d8101048208a403c80010af60ebc50583c70872106c1c485970bb6284a20dc12907b207144c5828308f23f7a141c1b105050f1e0ed800900de282c5078101048208a4502833f1f490906004806f03b626ac08082410a5e3442120c00900de076c507857f0cda0f1c7d741db883612640ed8101048214c42c441db883612648ba8fa506ea16344d989cd0232))))) (q (q (q (ReplayFast.packedGroup 6 0x67c03880b70242367203fc077096e067c05b800b0d5215241c8407d80ee00f425b819f00e20074005806f025601f408583cd00fe0b6c0f3407d807a01dc25b819f00e2002403e8083051901f61868b1280e301bc000807101d201dc2cc8071007a12b4259806f000203a405b8129040501c601e806f00ee01c4068853100f901c603b803d002b02b4295801480af041c037403d802e01bc2bf8129007a015c06880710c86027c8f08d5880e301bc01e805701a22bcc056405b801601bc044870d0799015e004805700de01c400080e90a7a321202bc06f00e20004074805700ee041c695819f192a021405e80b901520c4c3eb8dc5011612c402d40858016325403b819f002e15fc09480b1063e12a4321809f1ab2478c8f48607113901c6037803d01e20024067828d05b202aa01ec06f001201dc04c803d033e011425187ef021a01c2022c06f0002475201ec09b013204ac094824908d200f493b85b2807b1564004857f0cda4584172872a802f00f400b804500121caa02ac97312d20ca44b640458a7a14bc02a4017802e01bc2bf8085013a19bc06480d30a6e177c0818c95008a40c42bf8017013a19bc0698475010a14dc064800b00ee067c255834d00de040c64a80091b22011406b889d01ba075c1b940dd81a601dc0428537033e005c25585c90762180206bc12b204233b47a64045864e0112069c09d010a01bc03b81070b66067a064c09d010a01bc03b80d3020e4a44058409d810a00f400b806f00ee02f4136826f013a041c0818c95033e12c401180c900b70bc402d40d38a6e22c205ec57f0256094c054866c813b002403b857f061609ac3238706810b00f4042801700de002403b857f0256000407082bf0e0e02f40cf809d1162191c069826b0451034e13f809d8afe027205ec03d00aa005c2bf852b013b19b41ba80b2810b0024099405580de002400080e301d20afc146403d80de01dc000805500ae00f40cf80ad0a5603a4041c2d91b3901164e689c70caa26a201ec05700aa00f425480ac807b124c02b805500ee00241808707060a005c2bf8647010600f4045801f04c604a40958303060a007c0c8800b01560b84303819c807b015403783010606005c03b80090e0e015c31083050586002c000803d00c60f3404782e105d2001c19985850762021402280bd0ef62214263888b0d1e295c86e8956810712ac0564057820a01ba02ac06f020a01dc00483010e0e005c03b8bed060a01bc2bf80010042191c04980e101c614ac16c80b2804301bc000809101c2038c20e8b46802f002c0378077025602dc02b8021096e0a5c0cf80d5002e01540fd807901ba155a03cc06f020e0024095800100f1015601080b7002e43640948c3100aa18ec02b807700121c240418297023e01dc25b819f01aa002c00480770af604a41f180d7187a0c14393889c80f30a341298b4701d1005e0948c3100aa18ec02b807700121c240108083096e067c14b80b7001604ac2a48691072223bc2e7809f002e01e40f4821b028e1c8c44e408398b60e4a010c0770012015c38480550c7604a405b812b0af6456406984bb033e03540418691013a00840c9820f0e75008603b84bb033e002c06a9159069a15ec09483e301ae30f42ea8419128e008405781dd0449020e06980c101050376037800900020b7c17e40d780ee15ec09481c10e750356005806f000215ec8c6408380aa18ec03b80d30976067c0048d9104fa456402b8709025230c405b800b00de04ac000857b020e07ec044808321e20bbc27f83050baa0a341f184d701d1020e005806f03f6041c1a6807700121c2409580010af604a42d185fb099e17240f48147075e046c06a852b01d20a040418e671e8a3cdc0af90828107002c03781fb0002002c2bd83af025607a475e80830256090c0ed83f51681035609581e900160d3405982e5024203548ee8f93023207e40ed812f07ea264a06ac12b03d200247b78f710e1e03ba069c0550c7604a4618809e817709040554079801601bc000810b00c501c629580ac80af015403780770256000415f82b301c2039c298838a80ab04a4618806f001201dc0008707057e0acc07080e70a622ad40cf400b80e2015c005805502521e2c005810100e2015c02a807700f21b9438d807c80f302ec38d80788177002c080807100ae015403b807d8d5e067a03cc00b086a10c421b8144801701c402b8055016e002403b812b0af601e42998bc7095a067c21a8431086e007c05d80d308062b345f4856b071207a42d1915509fe0c142ea828d165a118c63580d50016075c03e40d59cb63aac1df8eb0817701c402b807700f214cc02a84ad033e10dc00f8431086a02dc095857b02520c3415d82bf0322175423185a30175034e03b80790a660154256819f086210d40388bc7001204a406a809701a62cb40e28463017611cc5fc849081ab01c402b807700f214cc02a84ad033e10c421a80b70252356404f8c311ade1c6c23180bb1912124205dc07100ae10dc00f812b0252145417881ff1d223a0c0b08eb280f301c402b8055016e01bc03b80010af604a405680b1020e03442a78079186e0bec0cf407980e2015c0378c97069e07ba038c05500ee0a5406e80d480af015425d806f001201dc000857b00ae14cc052819f086a10c403880e100f21c6c2ea82b30989) (q (ReplayFast.packedGroup 6 0x3e1404dc61510961e947d48dd11da102467d78fa701223e8c04d8dc10c2a210485690a51f55026e7ca8615108242b42d491f3034e3eb423087cb06ee224c1a9834f076a0eac24585d70dfa067a048c3230d5a3e9c3108083011a36546cb8f911f3e3eec7e281b100620ef48f990db089642f2046c6150117058c7d5408982be338a02ec45b00050016000815717ea123c2a3800500ba14ec7524087846e44342388b80810b02c40ac8cfa80ff1a4430c91db0102475c188848902fe01fc23280ca8107000487140818db6476c299836f02a630142d2820d24ba10d41e7846507be0cd203fc247028e34f40ab407d846e2eb400d838680f3030423891a924a21f02029c0010c321a4494d85a5060609b413980530cde2fe4363872a80ef0dbc5f4407580020c845d684710f360e041be91a9224e032c28685c3033e1b1c24681b280e32b7408887d8809b0dc4026405183162f2c9028ba900a2494a026d20d2392013410a826d03250136000914f1a5a4924245804c80df05640094069800249ea031c0010b05016e0bc91ac80af0d4c32e40558002453a022c25122d900f60008e470c3a1bdc3488c8904b62fe42d285fb083a0ab4139866f0e3e051a017c47f0441008e1c1837e802f0004553401587ea075c148400b88960e6a004c0050003002c03780150012110c5c280010af610ec1d7843f069a04ac0f4821e8013002c004889d0046005c005812b03d20fc405d40238012002c037812b170a155a004c0150ab6002439582eb002e00240e840178182005a010ccb507fe0ff48344017802e00542ad800b00de002403b812b000215ec0948021087e110c21d833700c60ebc01784dd01d2008c0b890f10236246c01e85f9008900f6005800100c60cdc1a6812b022a02bc02a8242805f00542ad800900ee13740384021802e0054037800100ae10e4010915907a600f414e4021825600bc0f480170016005402b843d023615a421c802100de0004094805b01d200f41ed81c5038608944c2405b825607a400a855b001600242a0889c80af04ac01781e9002e002c03780010af604a41d7803d01d2038c01190f10126021c55b91a902361754022c0f902e500f600a855b001201dc26e402f802e00542ad800b00de002403b80010af6336c5c28075087a03a41d784dc8043005c0598021002a10fc2208001252e09bc2ad80090afe04ac094802f21e20e4c182926904a500be005812b03d200542ad8009005e04542d08a27113900be00581c68043005c0598021001645d400a812b000215ec094849f088610ec8788063075e0cdc6f4811b005e257c45d8119135a0034733402f801645d4095824303b608bc10983f506b62882010c01701660054005855b001204ac12081e90042093c395889c804304ac005824103d200542ad800915be227200bc015001601bc004812b0206028c08280a5002e127c0108c1d0aad008600a855b001215fc7114017814a01bc08280a3002a156c004857f1c4601bc0828103025607940528009183a002c8ba8015000215ec44e843b075e087a00ac015018200bc0058069007a005400b806f00ee15fc0008079004201f40cf80d500ae0114074809101e2016c29786490cda32542bc811b00fe45642cb889c80ff00f400b80770af604a41f18d6f0bae070c07c898480fb031400a4021802a01dc5f6802300f201a4017869d002a015c05980210396028203cc069001645d401e801500ee04ac25a819f0126035402b80450166008c6f4821e805f01a400a806f00ee00bc25a819f020e02cc137812101260112017c0690afe00f400a8017001601bc00480770256000409480790972067c06a810710b202cc137812106ea011417e8301060a016c0e0807d012243c408d8643005e095479f83271c3501e600a807700fe0c14186831300f22fb203fd159007a005400b806f00ee15fc095812921e2023403f84bb1da6067c3248107004101fe2d2800b00d245d401e8015001204ac0f48607033a0abc60e80a305fd01f600a80170afe3b4c048864880e301bc000829c80d301dc00a84af033e035401e852b0a6e0024037800101d2322c245821e807b0054005806f001201dc000803d095e067c29b852b079a322c074403d802a002c0378077000201c401e84bb033e042c07483cd0a5e2164005857f048219d201ec071002a002c03780770afe00f43368d2b02062e14297819f018e016a01ec00b00de000403e803d021201a201ec07d05c200f203ec015007a09bc2a7837480eb008c00582db00ea1532038c07100160054037800900ee15fc0818cdb10b2322c336852f17d901c600a8077097602040cf403d99ce01ba00ac06f00ee00f403880150102067c2568c96802b005401e812b016e04a40388023032616740388023025204ac01e80b7002a0644045801e8047002406c401580e200f403b8015033e12b425980ad00de033c04d401580e200f4005806f001201dc02b8023079a0054645402380ae01f40118071001601fc0b8838f05e2046c731407f80ae01f403880090b4601fc14684a30562026203fc07d004601c4005830505b2023408a82f680fb01c401e800b001201dc09584b7033e01f403f85970102020c34881e9010a0ac414682df1139021601e80b700e2225404c4081801601bc08580810799020e03b803d096e) (ReplayFast.packedGroup 6 0x16a40a181d503d2089430e811100d207bc59f89b4844b0ff42d4822500d2182c8f98b77212a08a60d383b5193a13a2113c5eb18d908960c681f71df105361fe814c8443070c7a982210386075419e814303d207bc59f89b5044a07540d98e1d08aa3432112c5850d5a444c088904706c61ff43b59099193a0ffc6378c8118da01242f482cb035a43543ed82848443070c7a981c3206a3bec0d7875d237a2c6c0af861504763a6482380c11009087e1a98184843743a46c44219877e344a0c9c1931b89085618691e91f79084e30a861120b10846308903a841b18540b1420b87fe077c06742098c223c02103c6151eb5080e30e809083ff186c12d41f98e8e46ca0fbc1af237907ce19890af2365079e2d4806883cb00ac02a417f9e9e3a540bf902c8387036c0e18f8483b70c9408041d1805200220e1c3250396070c7684035870a030456a83d30069070e19281c3039700ac00441c3835e16b419281110385071e01581168387035c8f941c18c2240ba0dbc3ff055106ce0d891bc83570c9400441a58b5a0bd426a84f908162b3c27b8715069506760ea8e1c83230584289418f80522cca0c6c615207905fe0af851282e706bc581417188e2000a0a2c35f239504ce1df81af15d904a60d791f282430fdc00f411f85a6066a046ca03088d007e2388bad23520d4c2c84015803e023400a8fa7023e3ec40028120823f187404881331f09022e1fa8d84803f007c7d3808b023d03265d6847100f246a421c83910ac203148098ae8803f3ebc00a8fa7011602340648f851c521d7c00f8fb116e2138c09440c981163e9c064808c811702347d381451f5e035c045832101063e947d6847f170e1ffc8f34145828a3eba00fc371069a308c3af80c1003e34bc245843715cd05167d3814501ae022a0a2c0152302035c7c2808d03ea1d7c93183530253210c4248fad1cea3ea433c816d0b29022e0458fae811b3e140468129002904ce5c48faa8253094415e9152811b04a4046412b83c2369a094cfa7014a3eba046cf85011a3e9204ec61b04b60a0404e408d811a3e8a084c3fd16e102367d3808d173e04a206bc6151f5d023600a8fa70212023406b4109864604243058fa7025315d470583bf1da100161918251000904668538db481af3eec70f8fc481130fd45b840159f2a00540448f8501de210c8438d008113035c7d4403d891e308a00ac0d7007a02247d386190232047c0488fa9025201e405c8014823300f404480d70c3204ac7d48f85212e210c4248161023104ae0fa861901223ea47c281610256123c5f48c4106a636bc099412b90aa1e94095413386421864031914d0e3a1b24097c4650c8504a67c58f871f1a17b40eb83f50bce33ac6c2886508a242a206bcfa7011200f406b8077025104ae7d58e171ce904a67d38fb10996049c7d240cb864203745e284710196170c89340d78c3a02447c2807501de212c3a48077025203bc06b88428253422c7df412787ea035c405839c8237184456940538a0e0dbc029403d807a3e8a08ccbe902320d4c6d7403d811200f484b811b1f4e3e147d881271f5245c486690d302c204c41508843210e037c67181ed16e236046be8fa5059a07cc12b83b707e64134677411b82363e8a093ce4516e104862da8b70823700f40448fa70236047c7d884cb17ea2fa41f68353073a202485687cb1f59046e7d3811b023f3ec426590970aea429c2da839c82371864348811997ea123c6f040d58aea1fd440f87cb21820cfc5b5403d807a3e8a069c44f065d00f6069803d1f0a3e9c06a86ad0c423ea40b081191b0235f47d583bd006206c4225813116da0e6a08cc16110824334766813081a700f404481191f4e3e940698fa8813b000c22d809c82330c8c00b80ef1f5a1184105865c807b022401e8f848003000417c4035800200d208bc0012215036e00080da822b00046e34111800244a2085c0011c8d0426000911e820300048c140fd8002441a07cc00118650376000879a806742943fa8032807b00f47d380dd01a903be3088fac81ab3eb406a8faa81bb3eac06cc1b101a100f600085a90c3a49ec7d380d90c223e9401e8fac81b300042d4861d24f6210c7d280d783ae0fd406740d588c2109a069c3f524bd03461de846f08b6103c8cb86e3043a2fe201ec003007a116c1a98d24819f217c6c3408981123e52064cfb108e213cc8d440c7870a472205dc36f1759026e1fa886081133ebc7c28089013500567e18e77002a3efa05cc161017102267d780891f0a3e9c05d8ad5076a1d7c7d2847f09dd02ee30a80bc8173075c34290891c3902460008321223d02267d18faf1f2a02440448b9f1f4e3ec47d28847103a132c23f88eb08b20ca40f640899f0a02445cf8fa701763ec42658575214e48948b890cd0112392c05c83531f52434c10e80c68113433404484251f5102e605c834c818f197422d921281773e9c7d88b9f017602f2044c15f0112049c8f890d7047a08fc150822703e636046be913a817b02dc73a40bb979602e61f68b70816f057c92340af83ae0fd405680af0d7a1b042f48bd9073902be1fa81d71612069435d8c98815b075c84d90c10d7e0e92051c3bf18c502467d78091014502a60ac91c88147028c7d340a588fe18548f740a38c2a3e9423f91ee813b224c8ce83b5060d02460488faf1f2a))) (q (ReplayFast.packedGroup 6 0x2f120dbc1b704ce075c0e18fdf01962eb47f183531db6482c6828cc484cf3f3413382b9966600ac014856d1e49099e0e182671fbe075c4258749198a3b6a0dbc33d036d08a61ff8c6c836f06dc7c2421586be30fa0dbcfcd03863f647ee8fe50c2e06dc7eb8c7317de331c23a83ff0476339c79a41b783863f9430b802b022a3cd414981b71fbd047e5f4848f04a2488206bc2511a362a7c08f8804819f1da4024405181ae01c40268fa70646035c00480271ea63bec10a900700a2410481482290c2a184430b9047208a461c88983cb019d08a606b804d1f4e0c8c00480271ea6085491d9006842b38ec06bc0d7009a3f6c77d804d00aa412430b812881af013477d8fdb200e035c3088617208a41248c09043032607d48144193835e125c6da83cb10ba1d8c16185be81af01347ed9007009a020e24d8efa809b020c0388215009a020e04182150646002415c80d7004e01440c982291eaa075416d8e431b4908a61df82db0452360c10381490a2e3d5a0c9cefd1d7a48ec30a86171e063c140a481931dfd035e02882151f523b441df81ed1f620b6c06b81490a2e3eaa15cc32300123e8c0138f4f2476014481583230c16185c8198c4f057e40b2114c3bf0571033e0ea81b5098238842c589ae8107005410a80cf064608a416683bf05b207b47f282db1af2020c7ef8457089e42ca16dc3bf1f050b661df80550f0a07b482842cd9db63bf402a8f050c2e107c1108ebc845340ac7eb8ef71ba201548669171206508560fa82150646002411482cd004e38ec7758f41077e204415b81ed036a1854808900b0292403a166ce3b1f2908a671d9002842b0054110821520063d047e68eeb035e0efc408421580360b5411491390c2a0a5c10a42299db63af478183fd1c3e18545b882cd23da2ddc84a82291e090b567eb8ef71b1e126a166d1391dfd0b2e0d78810858710a401d404d8a0e050c026426f846e09ba0a4c32302910afe155923f034e1eac884813c857b0f140f640cf8646040406742bb835e47b20d1c1af0345006e5f48d1b04a2006c40242b99c5a429c13d42b787fa2dda14fc5ed073d0a5e1918d910106084a10ac2971fc5064e1de85ed053d03d610a819300fe3712073c0f501cd0abe1df918e855306d48b942a182b2281a14ece9b1b523a7214bce1f20a909ae04b826a852b0d3c8ba84090e290a4664d825c850b49fc2d0427f953e055415b8ed684f71eb43df8e4084ef04fc571814084e70dc456e87e3087a417a12dc25b0cd909be13580a084db0874949426b827e3e5c0a04269845604fa133cfe10c1e3f92131c1b5055509760ab815304760564241425b8a72105212bd0570c1e414a028c32300a20022102c20510e909561ec8522832f0f640cb424f8272468203fc2791705014e03f8052849321b428c42438a1a0ae203ec07d235909061ec855480ab04b402a423f84f61572117d0ab00be316418986a6844b077461442218646040210dc3bf10fd074e3089000833b101c36e40d38fe2034c421417f804e045a08dc117004e005205cc1611af501a61fa81f880ab02e408d8027022e01540348e950247057c0ce406980aa048c0af81d302fe01a40fb83bd077e3bfa034c5a903ee0efc77c80690c1602da0e9c12302be070c3ae8efa8247048c0fb83bf1ca105761df81f68247070c74c40558246046c05c80550206300c924847504760fd40eb8cc880ab046c05c802700aa040c9248ef904760eca091c1c32052086c05c811b03863bec6f78deb035e040c0608c03249211d411d880102b205740ad91c9003a0d4c035834502461fe40e990cb219a00e401b813507920a8c643421b8172046c0138055038640d20fcc84321824274229834683ef3e0c2278457216106763ae8ef681773e645c784ef10160d4c23a9087017505fe1fa821b0d09052e30d80688237070c00a40df9ac635ec72440cf97960dec9068dc9239102ee8e4814b1a5902e605d80cf01be3d5c05c8f5481bf033c06f82831605037e05d80cf0386410482581d5033a06c43dc90cd026247c40ac8e9b0182007477e806b24d5033e05d81c3019e037c7aa81610f4e075c0d3811b024e05346bb9246829b16a489a9165076a17ac5ee412787da2fd459f411b840e491a06fc0cf023605840ef90d701be08bc3d6411b819e02ec1fe811b1b4a07dc77e411b8006116c238902b14920efc77e40cf8176070c7a9904102e63bea05dc2250442070c05d833d167e033c7ab81d703621f745fe83b5077a398c56a8f4e819f077c067812708ae210a05dc225044202ec7a88f5703ae06c470e87bf0f7243348f88e630a0e38547a740bb844208940ef81c30d5a02ec08d807703f241f4310817f029a03646fb41f983f206740d987bf045f115c853873c83f3414c308828323e505362898e9d210605342a98fb48237077c81c8b3f03622b4c22b84c88177077c11780bb03f2141c11f90550236416211fc615041a46ec74e40bb817607e60fc9055206206c494541f98c2a083481681f91dfd08be81c820d2079089611081c3044a08bc0f78f51167e08f42d48111028607a40eb89b4847b02947ad422f8b5201a4305884b0e92075c3348ebc844b089419e81ef045e16a408883f70286077c0f489b4845f08bc05290590c2207dc781422f8006116c1fb80a508e240c45468f02844b) (q (ReplayFast.packedGroup 6 0x3d440408163206a409c02b821f2071045e22d8461022d087e81a8b59029a40ec3088b411df1015e02b903682c700447a8808102c640e40e9818d0c22037481d4193a2f63e920b1c1b1206e409c0ee85ed1c420f2c77c408180223d440b18081032640e4048860b1ea2074e8f681af1df1064e85b8e97206a2d644ea8ef882c7004404083211ea2058c81c85a90822063484a9099101a327481a8b59190238b463681a7211d058e0088081206a40dc02b8f50810300447a8808120720f647008fa4810306c42d680810abe06348f64081836240ec30891ec802300448c080811eae058c7a78e1f22d63d4a0b1d1811eae06c40008f53041a454c073c2511eb5020600891810c4202040b1916b0d5a064c0e9813901cd064e0c9904282c700448c08081043e0e54028811f01ce415430a8162843f087c00dc01b023d087e30d86ad043e444c3da421f843e413c77e86150935087e0c086151b1e3c0c10cc3cb053d06060d891ec81031d7c0fa801104fe4604000808104a2060482a861505763bfa0c0c1b1041a0aac8274081a0863a640d881dd1902159c3dc9041219a458c0404011802235dc041c49b1d79015e0d882aa8023020c1ca80510022047c3af801101060e5402880d68023020c0088181072a084c16a8dbd1e0211841bb867f0d4e475c02b834f23ca0d320c0c213072a014424d818105a9058e0b18eff227240b2008c0830ebe084c1ca80510432087c750904f1e0605b40d7806d24c604c41a98010843f0bc424d8efd02da087c93142f588b6113464791a885e30e54127c051093639420b1c39500a2058c6da8ea11e061d8c34c421984260862041c083049e084c425849703ca3b420c0cefd1e023c0c0c08e50849f18741274227a05a06c4640414d8b520ff40ee814d034e320440887bb076a217c1139122853f077414f42d987b23802159c3bf077a3b92146c1af08d6320213fc27f02ad047e09c811e83e70efc0f9428b877e1c02132c3bf1ab9090677e81451ca1086624d8f0083a740b46de8efe81cf083470f903080c3134c18480e6801701840058b4b064602720cdc0311fb506062308422823318540e94117800640ea06cc5a90c36000c37b866708c9035624b8218813b040400a4033970e03543fa81f9072e39ca005c11501b2066c005903b0232409c230861111260efc77c400b8336002c08a80610066409c08b800308b616a40c68893013a0ed4013818122461a241dd8b848067018430d80330015066e06c812b856201a208cc2650029045e8ad8241051a04ac0cd40d98516002c08a903501b2020e822861101050366030800308b60364814811722b6090408c87f105660a3474c42b38eb242741ad82ad810a0d1208cccff065e3a641ac80452081045e001845b208e18546778fa70302410206cc0610c3600ce2d48b2680633f7c0b78fe28017045403086ad022e0a2c0058033207240ec00a8de31bce099401890268067005413283f500d21844817811920a500c623080328017045400a86210516018408a81170d5a0ab46f38de3207205bc81e80d904ca409c1de8db50062429c00540d98362099481383bd01b2381c81b42ad80c2045408b82b10559046608c85728563115422b90ba855b01a408b428b814a3f6208bd043051641147d38611004e045c814846123fa3bea145cfa70c423f6c82186ad04ca064e81481931df5099601384a48257456c09583110d22051c11a845c848307fc120830d0515060637b861b0b5204ac132815702aa078c0c083091a8230d2132c6f70c3647e41848a9a848307fc37b828b048216a40ff91770cb5090637f81ff055a2fe20cdc1030335076e0d78f1a81c70904444831880c30184872801481c33f947828dbd209101860138af100c20a340ed406180c2009c0818cbf0e9e066c0e6826501e2038414082ad05662fe4167909a80c3038c0fd82d91b2201847ec849b1df10186125824501c612fc0818d91014a009c03081e1028e03c4070828109363c143628f02851b040c128924883b7009c00483250206076a030c10300c107ee29681fa80c3009c1e680610a86054a0edc0e303b6300a0cdccbf1a361d3c0f0819a81c7040c0138d2b01c60ac4699828c81bb0c9406e42ef86ba210a142c2850b450bb623f85c6842f2b042ea40438086085c5cd42959b763804204829485cb09441694295852a1214288422f8db61bb48ed90b500ee0ddc1a4822e85a7098405882d315450a9e23f8cec81f703ec1304197874230440cb8521082d04be30c8693025d076e29584dd0ac212420dbc2a7075905f61ad9244817700ac8e040a5836e076c17480a51fae3f3417280ba814b3e14052817d03b5029617480a51fc50bae060916d03061d34125927300390ba67c280db1fb505f60608251197e346c0be92072492040c0f540dd8b560372042c47501090b7e8bd832c83b7076c16f8e7906b62e3c172c3bf1db50b7e0db8fd683b7076c7c2408584a2021468d41db83b63f6a16cc1032432339a0edc1b71fae076c73c8edb1e6a0d6c03683ff03ba2dba166c6171fc906de0db83f5003e35e40fc41b7836e3f6a15cc76b21de1ff44059168836f0ae40db42c38202032215fc1b51901099e2f68228836f06dc7ef8edb036a0afc5d68353017e099a15fcd7923da099e8728f34836f3f3413381b707b2) (ReplayFast.packedGroup 6 0x8c7a98b3f007a3d54022823c807b0d6485f8ebc803f001c7944013800e007c7a740078022007c0008007007a004c19e8b3f08ae115492f8d75008d00f60088007003e000401e833d167e2fbc034804785d6410201ec011067a2cfc01e4013856240a2003c023008e16bc008801f0002001c0a18fa31da206bc6408013017e1eec3dc835910be433411481350262097c10240478022011c02b845708aa35d48218b891c4d015e1418dcd042645ac6c8403d83f240a2011c3250175007e190801f004600f46c18411040d00f6011801f1eae2e2410340238046004400f803d1ea60cf459f81f8807b003c7944023803e3d5c0088023067a15d485380db1ea62cfc44b8ebc80473ca400fc011004600f402b800f01020c8403a833d167e007a040c32100ea05c40974075859e10441094057807a008c0008011067a036c59f80db216e0ac4040403d8022008c03a80ee8047008c02b800f0022487401e40578002004402b90b7067a2cfc07d8081a0820ad4821405781b6008e008921d000242dc00880571f4e13ec19e8beb166a16ac1ec80e311de14240118505180634b4171853b1f91015e34391ec801f00ac1494001800200441ca833d167e003a000c00101923d4a000c0110256020400080570022020c06b835b01a6035407c80dd025e038207ccd9102f9034e06982cf02f9035e0089029064a16ac06b80f923360484153903081af0ffc81786110aea1ffc1a3836308ea40c41308251197e041476a40d5867a000c0b6812481a70d6c19e816d1b121fe485682df01a9020e0088e99064a16ac041816523364182041c3ff0aea1ffc1b183471d4211d41288cbf21720b4a040c011022e020400080570022020c06b811f02420ffc069412f8c2e4122069c35b1b12427406941218c2e40ca08fc3ff023e035e19e8e990306066c0158575248a0ffc3ff81fd01ae3a6a041c081010600448b58192810745ac74c40818002015c0088081059e0ffc08f8e951d3e3a740cd846123fa3942040c33d02da020408f86110106414a08fc575212a1ffc84c8d89044d020674a8e9f1d3211843088c9f1c010006008800102420202007c2b103f100060408011000216bc007855f01ba444c74c8617023d003e0088081000205c419e8bad178a003c1ec8efb1d322d640f79047209201b423f870f15ae443c56c40018102015c0088001067a065c30c8bad178a032c21c83910ac2156411c812f046a1c220cdc6171d45065e0c180db0327020c82141839b220a9c75040018102015c008833d00022eb41a9816d06864274421916b1c4d05b61f68dbb16b1059630a8ea080031ab42af80012226020c74c4163a47e414a040c0110102045e15880fb87ee07e2040c05700220cf404080fb022e411474c8611023d04e60d78efa823f0cf45ac857503ba1db46908efa822f00ac0cb40fb8642104410982d9054e411a040c0810022015c08b808320ae095c6768afb07fe15d40ee847520aa1db407d804a822f071c74c408180220204041904320a61844676810b08fe4152040ce9f0c22212c3a48081190103e619284db1b76104408e40e186b615d43ff875b0559035e34880dd0c320d1c1a1847506a60a946f081b68193036c02b4075867a2eb4064835300ea23ac7d740579e52004473a80571da1035682283e52051020e0d88c81017e004c3dc800d0f3902060d78e5080af01b40d7801387fe07740b28c808023004c7ec801300223f9479a805700a23f6c2658081023e08947f140818026015c7ed80111fca01443af84cb1e6a09fc112872e80af004c7c2802b15e1004e0098f51002237f40e9403183720f2c01c402589720e42009c01100263d7430b80828027009400980110062038409c8057099636f41128f0280af038430b803d85763bea018c011002600c430b875f09363bda018c75f206500960088013004a00c430b813903ba0ddc15d8ed11e0647b4588828307da0202018cea3045e40cc782828d076a0f2c82b8fb106ee142a009c03d002200c40098617049e126c77e8efb02da0d84265865d01a643245b8845f0eb221241db83fb1aa5004e008803d0062185c06a800704fe08ec02b8efd02da0d842ba9171108633043ad883910fa118422480130b2a139c55f40d58c2e015c72891ed05063b446f880d195a202062879174806300c402b81091df5015e30b849a8063185c01882bb1ded00c60218031008f0a0c8f6403d80223c1482881af008e00f481991ed0432364416780dd20ad011e0d7805122a63a8c0b682511b2235ea01ed051008607748f680311b22415c01e85671d45009667c818322da0dec053802524a6168a018c3230b560f6435b831901f2148a008c0111fb23cd4023805700623f6c7eb8edb01023f7c8c08fe108c207ca040c5af0272066a018cfd900ae014473c8fd71fba0d847ed8edb1596047c3fa8031052e15d202bc32303963e12023c0111fb21d7c0088fd900ae3f6c0fa8e791e6a1ab47ee80811fbe46041018fe11af23f8c148825d214607343b5909903420a6c76d806d0092011c1fd82c923bd02060088fd900ae07d42d780d70335015e14a8f8480230044040902700ae3be40b1903501a240e408b80d481a306bc0b19035041a064c81e846101a240ea0c9c3cb19c20cc20b1d16b2076184423085750fea064c19840578022)))) (q (q (ReplayFast.packedGroup 6 0xd1c228839c813b014474c409583ca0142045c5db0b1d01c60eb8e428027004c02a808b012a01c40098143007a084c108809d021601441018da5008e41840b3827b0f56429c05e8d77015211b48d483b51c8a0e6205ec61102c5027603880950026050c01e875f042102562f1801300aa022e0e180ee80ff119c704407997d22fd42478ab906d6096a038c01300aa0294190801300f2050c01e821300e201fc02340898c22414a03fc5ad022101e62f1801300aa0292038c3f504f61ffc8538a92808f1844822403d8c3600f40234057839204f2023c47100fa2b9201ec471175a46b411b9236806b2b040c340238112008a009c035002601c401e4013806a050c00983d9166a2fac8d48bc50a46011c290805700f20e4202bc013006a0f645e282cf031e003c07f8ad50179004e08d801301fe022c5e283b500ae360c30b904905963c1202bc057013a487403f408b802603fc167884b21ea34040454057a08202e477d401381fe025400980570ebe0c8408b405781fe02543af80130252015a065cb0d0b2502a670782dd033a067a045c08b02523b0a04ec09d01723b040f68eca813b3dcc0f68f7c811746f403f81af243a3c5a03fc41f03aa46f486b81af02be3c3c0698e588027004c1c280a9248d004e2c28321013a491c0af81292122004c72440579e2a3c3402b8ebe806b046401a407980fe036c03c407f822a036c06080f4806b022c08980ff006a022c03f832103a20352045c0ff00fe00d40d8808b059e185c5d68bc520a20d4c1da81610b79022e08a81b31eaa02e475e4035811600d403f408b8116025403f80ff0642032c0e88f568197212c87a8df716e5022e03f80ff006a022c04ac2cf01963642045c1b10366212c3d291f106420744731407f811601fc07f809501be2f141da81130aea429c07c80b91e460c5482140f9a0e60c5483d40df81fe01fc0458095059e0c8406f409582122eb45e28353076a02546fe812f0bea03e46c14095978a0ed45d6835308e206c4420880f219a20e4371809502c204dc2ca821d0cee192a084c2cf20ba02560d983211eaa04047d4408b81160e1456a91fb08da04241f3408b81fe01fc04580cb175a0d4c5e283b50236364408f90391086427404a920b20e9047e6c88841219a06c40d991f11cc5022e03f80ff02360b3c0459039208615d48538843213a45a47ab4109887a483204ac575214e0c541d48b768117210486681b1036647c40eb8e67011639a203fc095022a1d7c07f810909be01fc0a1819b0226360c0b4851282130b3c07f875f012a1bb408a807f06e21f6493c8ae6812b1d7c07f8109012a044e30b9056812b014404a4109838a050c3af8051032a03fc0d88095059e066c2388169089e2d8a06fc0d502023eaa06ad04b083e3d5a069c0c104e50256190809d00ff01fc04a8d631af63b1204ad1bd083e076a03fc841219a06c40d991f101bd00f601e807f010e01061ec8beb2352010429181bd10d901fe190808701a603540808fa7064200f404380d301aa040427282cf064204040a1807f010e3ea47d6822b043a0c840809095213220347d884cb16e207b47688d8107de0fcc1da83c305ea46a40208633012a069c5608683074e068408787831601035604382cf01aa48ec7a940d5810e0b3c057811e81a70c8408b82cf24763d4203fc14106420404652807e81130f745eb403d807a034c317832101120354080827b214e3e9c265908081ab050c0f481ef167e075c13d87ff214e0d0c1a98337076a0e8c7cc8ac51ea63bec0368e9881130c8408480d51eb900f605d80870b560f645f5803d2352010429185051582166c08986eb027d021e238910d175a46b45e28237010e0d9404440d381a60c8481a827b0996429c39e8fa502023d4201ec03d066e46a41be8ae680e30c843af8071024a04040a180c9059e3ea4421908702ce39d2092c14301920b3c421923b210e398c0b38f54823f48ec7ae407f80fe04fa08cc14302320b3c2f1411980fa035c064407f80fe09da08bc1011f49031e0c580c6821304047d840ff864201140e880ee81f30c8416140ef802a038e0bf8044819344348d680c9041e49b2070cb0b0d55035e2388bad235a2f1411b859d0486192a06ac1d51c860b3c91d40d38ebe40fa030c30b00c1033e2d49122819308dc1c3404d872a013205dc18904d102b609680008017002c0004089896e08fa041c1b5051d01160228f3480af0ff40564045808a02947ec80830112015c0e18fdb038601440a680ba80af03240b88bc5076a38b4409874900ad020e0418f8503ca3f6a064cf85038e3f6a041c39500a23f9473c81df09960ff40418eda81773f5c73c8edb1fbe0acc03680ba811302947ec808903863f6c0648d791fae0b6c76d40c98112070c3af8001019204640288e7902d2104a064c08903861d7c30e8be9091e2fd416e8bab0a4e15e205dc1d50635022617481091fc9020e036807481030f7c23691a880eb033c1ce40579db63f7c0ef8cc4808f1adc1a4825523b60924008830d249501160008fcc807b0f4c1eb802395ce3ffc0cf401383ba0ffc2ba8ced10960bbc3b6847b0e9201240258e1d21aa0b24009401f83ba36c4024804b0bd2435429482d700271d5407f401186321484071400180220004052400781123d4a000c007003e004c0008011067a) (q (ReplayFast.packedGroup 6 0x4ac39080970b4e173c0a0409181222c940ba8177061216a48d483370b3604cc2e8813b0d9e03940499206804302dc010413f9e06061477e413b86020b8c551402185b240d457583210122182c71d884b212a1d244068101004238b41da91a9066e12c41c8843f2262069c64041398bae174c21d8738826f0dac1ee83368263003480240ed81da4032091d0c5104d00de03681cf03b2381401b407587fa077403a40ed88c203b2089c35911d503f60808f4081af06c4411403d807a035a067c0cf0bf20362065c3ff07fa407204dc0a51fa1010619083231b9e47da003c17b1006044c76340018002001c7a8400180823d648c080011b06045c886808597f62dfa003c33d004201047ac808501ba001a042c33d00423d747ad809b1ea6036c794406f80de0542020c0cb067a0084000808515d618840208007800e3d72042c00100ae032c07e8e65242e1884065833d004238d4042857482272c1c142408581961ffc3ad920b068a02147b340fd8c42032c19e80211c6a211c2ba88810fea00043e583531a120d6c388817b1ce219dc68d82ed1cdd032e0008f51024603cc08980cb0c4203f2097c00102f604c2091c0cb1ea2044c0008621064604bc71d8aeb0086425484c808b1a6204c409b81410246069c125911d02ad04de3ef81f10bb104c609881548117022c1f485330ab22d9a065c0cb1ea104ae08680e4824f000405b802c81970004592815924c60d4c0898aeb0c420104191812f1c76032c05b8f2e819706140658f5d1ea6049c5b840cb9f0239bc7648f77019615d442181ed16e217c43ad884907860fe46a941138c4216a41918001234604ac021812f026e05540ab8133039a0b9c08992232261044e059848b0002044c71d8139099a0fa42b18081173104e605981130916129c26683e8826f000459286210b520c8c00091a30256010c125813382ee16a42508ac106f104c6000815305c207ac0de813c825700040bd88031d8e09c4170812a825f182c6278e34822f4464560811681fb006c30f408b9c6e0d3202ec17717a604ea010cf51025e03f4010805d06b60d6473782eb1ef5017604582070cb90086045805d08fe18544238843108246c440e909d215a0d6c22c83c106620d1c25f83b507da4a8401082eb1cd1022e22d84610261017623f861506b2022c8d8805d1eb103f62d481331ece04dc07e8f58826f000430881371ef604e4737805782f2015a09cc1451eee0b64798413795d60002099c00115d63d3c09981711eb104ce23f86150266022c1a98beb23de3d4a099c47f02660d4c5f583371ee60ed4277413382663dcc16c8f2e8267185423f8a031149022e5c38679108e210c3ff888110920d040458be4825f16a400091a302162bac71d8321071a07bc0998e651ec204bc1fa8a2282670c841c681ef1a122cfc511413180063d6202fc6ed06de2fac02f412f86b60d7c7b140b7a4c60db4592817706d602dc04081050496067c24580b2825707ac2fd85a0825305ec68d412580e201540224123827e05040df84a0823f02bc77b411988123b7208bc0b70279044e54c80aa821f03142428790821305d409e40f18dfe06fc11880f10581033613a8279027d030e5e4822b0186026406680aa81930c942a540b980e2070a05bc4a11582465204ace3b001501f60bc80570182092c08780aa8077015401d405fa156017c3028313213d01ee03e80c880971854807403986a246fc0c2400d801a012c05b807b00723b4404a8e5080f70034094804b801a015401c82cf1b22185c02580dd022601ec6c185130322057c828907d1d4501ee02a908d1b21012e006804b00720154028819b02be04bc30b83e11e09012e009800d00723bdc0258f4f0b02057c7d180951d29012e0098039001a01540908ef7017240ac0258e951c720142025c00d0026048a006c0710072011419181d100e2004c7eb80391db63f6c0288e79001a01c47ef82db0c16079c166403980f6012c01c81291df102f60d79148809700e402580551bf901ee01c804b80e23f6201cc1090076045c01c804b212a42640d5802b1da23ca40d791b48097045401cc07b007246f4025813880733d4c01c8ebc80f701ec038801480f7015403d8055017a467203dc1af00f5045e01d80550212034c0d781191b0605cc8da87bb0416045a08cc11500aa04bc09980d2822f185c828407b80f63bea057cf0107ca394203dc0af1e09012e4219087212a42642ba90a70eda1ffc0ea91bd07ee43b46d6920f21fe43445b98669035a06a402584ed0a3a0d5c1aa82c504b2351c6a187ea807701c40524039908243342ba90a70ec606bc6bd8b41077e00e401d922523e204d40ad83ef00f613c415184c305e504260098109064a072c7d1410980e2042402a80131fad04260099029204e02bc81940ff9eaa381c7ab40638c16018a07cc71f0fd903d6265871681e70c942d5886881bf0f1442090952192215c84c8b3681ab341401fc345068e00841ac91af1cca0ff4753400d83ae06d4260803f001a263a069c6171e0903461bb80d081532b2c822401d827a201c54b801c80e302a42f18071059d02f61408d2b004e040c6e580f309ba14ac60181fa815301c405485e30216084a054c0710152178c00982110382011c104827b214e1fd41df8ac3159502a603885e3008e0fd413d87ff214e) (ReplayFast.packedGroup 6 0x20c09a833120221894020900c81473664260409b879607746408219051a02f418d84c10f7e1ee4100842d0fea43341988135093a097c330836680d3042c0254011817200440058069034a011406b80a280d302e400580690135028e05c8027034a042c049804b23d9010605c800b0b5a052c020802280d302e40074041867a0294013c0270186401a007c027200e045401390070046024c020800f0302402a007c00f1f290106096861700fe40445d6801106a6035c05f401187b238040088ddf2269009e0138eea8067000c8084027804605740138f9520060c8408080fb0125009e1588023804e002c098401180d21bdc0118010804f3be40988e3b01463a5c0199035204e0efc0208027207e202407a90ad207621fc11b88f7206d010602080031f49028e74b8fa5006640d419080410006040481f8f5100eb132c0368074808340e4038900501963be40199035055200cc0389035200a37f40c68ef9019e40dc7d2800320720f14020832102020a7c7a840419df237f47d28003207206d40389005031a033c81b8e3b204e3c242f684d0806703240158fa4804f40d481f84cb2449002600680bb0016401405d800b001a012c06380330176002c08a800d200e002477a85750fea0054051817f2035002608d800b0b0a005401380d91dda040c7e780c1180635ec00481590081031e00680bb001600cc74980c702263a22063c115023602ee019800d0176031c80780cd0226021a066c17f1f29031e0069005017702ec04a8e96817700cc04a8ea11cea009c93281131d2900ce071809501c602ec006803302fe031c7ce4033822a003480380bb01c640148079003201200cc0c591ad201902ee08a811b022a0034005900701ca3f546ec8dd71dea406c1df80bb019903960058615022a0034803900305b63baa071c00d01c6002c74340e3801a3a1c5758e9a81b311fc63940d1864a2262067c129001503363df87a318ea32340d1866904be0a6416387b081972bac81b404f809e002a061c0db1f2902ee3fa90a706621134912406188e2018413740ad800a498c1b5841517e900161908101000902ae57385112351025e1208efa812702b47a0409183c2078c0a3403f95d6045c01f81050496440a043c00d200502160068fcc80f709141258146807b00f403d40218606008203fc611201900f6030803c80d3000c0ff4063860604ea030c171010d01560389006806718440194043a13a2124111403b827e3c02012d23f10a1007e119845c802f498c1508b2480273a1c8bc9008800f3e54001c00700c6003400985a92006000c19284db1b76380408883b5009610ac08e900c8007004c00690031dd6401c1df80ed0006116c0068eeb0026400c80383bf002e0ac44494017801a007c775800d0026007c80185a9000e40140a5900d002e10ac1df80d1200d007e0318007801a007c01291ab00a2001c00990032012005c7438cc108b61184001900c804b007c0038125004a005e19186110096005c8064025824a001c7a08025008a00d615d8eea804b007c003801300e205248079003201218547758841215a01c406d8051200e086c743401f800e007c802807100aa3f6200fc03b000e004c8019009003e401c1328eea803f004c8bf9002800f007c6dd8e0107aa002c00380612232439418491b907d5007e005801f221a06f4012807e803f002c01a81bf003e084c0309119010a051a01ac01f006a084c02180692089010e00f8035108242b4009800b063a047c42090ad10864274021902b05b64102021c33d03fa343c9059030806b002c18e801f002616a401a85d5008640dc81d8ef9207a409c81a81fd0c1a0aba01ac013076a001c81b903b207a409c0fe860d231d007e0058061002616a4208861d006a0c9400f4081a51a045a00fc1bf0dfe0a1c00f4061837a042202ec4611981001e00581492302004c040817b100604bc13880272356462c2d091d707c61734030805d000d0206009809500160c8c2a5802b004e022a03fd119022e16a430d80030dee08dc2348aeb0c8a1b6438f86a880c72bac0054035848e05540bb84a10043187412680f8803f04e436f4013806a007c00582d900260084101900500a2012c74380630ebe4022031c84b0f4a45bc0d78eea806b007c07140218026007c005802102e24032011c0d907ba033a010c01f00160b64803861102fe48747a0401f80e20b641908021200e05c4806801f0c22487407e401f804201c4802808100fe04dc0cf8107004601c401082d902e2052411090070b52007c1438035028e15c410b83b51e82084c15b4035810204dc03f819f17920334048401f826e01fc09180e9018604dc03f812301ca008c010814905b2014400f827704a60b42011c081026e01fc0cf812305b2014400f802106060c141448721025609dc0cc85a7012e0cec09e401f8ebe01c401080bb0126020401184d901e200d408691851e820c842d4806305b2401c00f8ccb2009007e01080bb012603c401a808100461c8408684d9230a0b640f7853f08ea01c47a080cb018e04ac0758585200e16bc04b8141034e007c7778e8b03ba1d9a00fc2b9111e1ff464e801e81270a1c14480348123041c055402195d60082012d119061100865928175012217cc09983dd02ee0c240108e3b067a024c8ac8025240d024e1ee8ae709b2))) (q (ReplayFast.packedGroup 6 0x440058aeb2232002408b8007060a212c3a485750ffe008c0058001243a2bac004809502ae07340d081a700262fac8208b3f042a3a62009c02306a621b41a1856f07b22cfa008c00b22322bac07080091c7605540ab9263000a00440ac81cd06a615d4425803b005e1d6c3a48cc510e200047ab401180120044009854901590016004815700162bac1098021000a3b5a00ac00b02f2211400a400984a2002c03080090046498c00580171c762c940a7918b033a023c033836d159a103403d823101ee2b9c05040098426002c00b8aeb06420404872823b067a002401a81451f51005e005801f164a0564931835315d6005c7aa801b1eb206140734017803e005c0058b25029e498c00c8aeb15e207742cd802d006600948208efb00da2b1c2f680b720850096019801f03ba002c592815924c60d4c57583fd005600dc77f8efd004a36a201bc06d0aa221c2019c00b003e2bc400b8aeb1c76027474d8e5104c6049c74e402f9d363a7c0c28ea08057007c00b812715e1005e0058b2502b2498c1a98aeb15e238ec015859b1556005c0178fab072a06d477e865f00660344069401780162c94931859b15562bac7ab8f55002e35dc0688d82805f32043dd875910920a744388eff1b523bf200fc00b00ae008c11d800b04a22bac030801f1eb23d6c0178f54803f084c90e803501b63ea400f8e9f005e3a8200fc213003d00d68229041005e411a019c213059e042c023401f86be491200dc0610015001e0108ac102120c3a001c0330052001c71d801f022e0c045758035221a069c0408003197e006c17280dd039a008c23a80d50341000e00f8035221a069c08b824b006e000c6c88bf302ad00de00f8035010200048868237022e2bac1808fbd04fa00fc6c880410ee2171405086370f6a00da020c117060208dc7de80c5010244340d3824b15d60c1432285770afa2dfc031854b039a02cc01681a108ea1eec84e80411736046426685d08083008c7848344807f1bdc30d8644806b007c08b824b22a2007c01a811715d60084000803f006e16a40018aeb022e0c145928b9b0232043c26691310ba207c43b886fd0f9900fe00f8001006a000c08b8aeb004200dc0169286806b007c08b8aeb0042092c1828301010200d406d90951086426484e8041007e008a020c1571736022c69881cd0e0e1ddc0d04035803e00d404080010c3e045c5758021006e4a1c079802c806f210c84e80231e122c6201ac01f022e2bac010830100360b948ad802308ea33b4000402184260084167401f95d600dc19280db0a96010400f8043039a007401a8f090cba319422d826f1f59010e00f909521323eac6628ed0808332fc00d804f039a3c2476884c11f5500de5758037197e006c12881cd0aca3c24020904309823bea020caeb1e12011402080430fe608246e98088808b443411b81a703421efc3dc87f505160cb41de8efe806f00dc0e68aeb003e025484a90990342069c88680431d32410402e904480872104856804122723bfc77e8d8d1ca101060118f09159602ba01bcaeb003e007401a88411e1242b432e8c6508b609bc0548f00806b00740a98157006a05d403d8231013e09ac04c4035818a029c5b3401d82f2030400e401f8c16084c6c891ad221a08dc116823924661aa400f4033800e00a40198aeb006a46b4886902b02b205e40d38e95006e182c6c78cbf003609440e68023107e010201bd10d034e40b401b9095213206840e68cbf206205bc81982bd1ded01060d080430f7500de01b8aeb205640a481680410216016c0908e95108642743ac801b00463c2415640418bda363c81890951086327484e8041246240cc22281dd1f4608847a74041a062008c23f8229235e00247a7403795d600d60e0902d205e40ac77b90951086426484e8cc5039a32fc818825d004600bc23f823b235e05440bc8e948067001c0148033006a008c01b847508fe045c18082e5206100de0148007006600dc0208001006a008c2d781dd07fe101457c8db10ffa1dac84c8049190201cc03681a7053606ec88687c310d607048a090d48083439481440378052001c71d8e94806b40a47d1802b250d00ce00380291f46045c03e80810002000c8198e9500ea3bda003c007010d00c603881011f29001e0148071006240440198055000e01c40344007800e01c401a845b08c209bc806403580aa01c48088893076a38047ca400780e2001c8084033805201c40ae8eea806300a4018805500e2030a018c1ed077e01c4775402980160212013c1150089005604881508027498c1b583391892055a008d26306d60db443385490155003e7ca800f2016000c80886170026009c00880511d0e370c00a8f41200e212c8648eeb0eca1e943a483c3035e35ec64681a30cd205ac14c8036802b3e5411080268027009c007900b0b56004c842809280273e54007900b0006404430b80348023401c09684cb00660052007c00f0052400a007c00f0046010403b800f004600c40288011234a004a020c0410062401a020c011025a403c106901101be3baa018c1151e820604008c07f025a185c8088011200e003c011804b009a014c743900902d22dec775400f867a003a014ceeb0b5e009c0149007079607da014c0d7067a0f2c096809b012600a420580a3039a019403580310ec21d8c3d087f3212a) (q (ReplayFast.packedGroup 4 0xa2002c007000a009a003c00501de000a002c00700460014001800100e2004408a8061201a017c00980db1f39004e03880011e8247b40d38141027a08740ac8039201d00460018001007a000c0008007004601c4008847d201201c4000900d066e0d4c8d4845b002601c4000900e80270d4413681848023000c0038023076a0014038800100223d0411080088023000415b8054800f001400180070051002603880011f29001e03880011f2a01c4000817f1e82403c000808d01b60152002c0030002001400686151fa9001600080710095000600d800900160c8488c8aeb24ca00040808015000a008c73a80070022045c0108574800b000400591190012055c00281cd0122212c11881410e920da2003c00b00124464000801506420404872926515d6001c73a801110a615d46d28089008e0d7c1e2885b0c4500467d4875b0ffe0d7c8d78475016202cc05a805900dd001e10480968003002c57580110046000400387bb2132217c84a8da5002635da003c0010022008c0058aeb0012001c1a98337076a005c00c904b06be007474e40198032369414f82088033425464e82bf04ce3bf200bcd771d7a3d5c0da80fe800f001c6bb8ebd1eaa3d5c32f8cc502b2459a003c023000e1ff484e8c9d10863694009c2670111001e58c80228003) (ReplayFast.packedGroup 1 0x34001800f0001000e005812d000300a40018001000e01540388005064200c47a0803d00fe48740118bf500f20fb430e8b712021001e06d80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41870 : (runProg 6 (evenMask 217) (s41870,get4 s41870 0) p41870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  intro h9 h21 h41 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h105 h114 h115 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s41870 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3651,Z7564,(R u65 Z29 65)⟩,⟨(R u32 Z1218 32),Z4510,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1999,Z5557,Z1999,Z1999⟩,⟨(R Z2887 u119 119),(R (R Z6528 u25 25) u89 89),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z386,Z3855,Z386,Z386⟩,⟨Z1466,Z4702,Z1466,Z1466⟩,⟨(R Z2214 u11 11),Z5749,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3061,Z6800,Z3061,Z3061⟩⟩,⟨⟨(R Z749 u11 11),Z4098,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1643 96),Z4932,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),Z5870,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3201,(R (R (R Z6989 u25 25) u70 70) u89 89),Z3201,Z3201⟩⟩,⟨⟨Z1024,Z4308,Z1024,Z1024⟩,⟨Z1858,Z5374,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R (R Z6307 u13 13) u25 25) u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3436,Z7172,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3708,Z7603,(R (R Z190 u66 66) u67 67)⟩,⟨Z1325,Z4558,Z1325,Z1325⟩,⟨(R u48 Z2038 48),Z5581,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,Z6584,Z2946,Z2946⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3879,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),Z4738,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2255 48),Z5782,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3094,(R (R Z6837 u25 25) u89 89),Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4158,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5091,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2407 48),Z5992,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3253,(R Z7029 u70 70),Z3253,Z3253⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4362,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1900,Z5414,Z1900,Z1900⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6358 u25 25) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3491,(R Z7422 u13 13),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z309,Z3765,(R (R Z7706 u25 25) u89 89),Z309⟩,⟨(R (R Z1383 u11 11) u25 25),Z4606,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2074 112),Z5649,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z6688,Z2991,Z2991⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4002,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨Z1570,Z4808,Z1570,Z1570⟩,⟨(R u41 Z2300 41),Z5812,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨Z3124,(R Z6893 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4202,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5188,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6052 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3318,(R (R Z7096 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4404,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1932,Z5473,Z1932,Z1932⟩,⟨Z2762,(R (R Z6406 u25 25) u89 89),Z2762,Z2762⟩,⟨Z3525,(R Z7465 u13 13),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3821,Z7745,(R Z347 u67 67)⟩,⟨(R u32 Z1425 32),Z4654,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u41 Z2144 41),Z5706,(R u41 Z2144 41),(R u41 Z2144 41)⟩,⟨(R Z3025 u51 51),Z6735,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z665 u73 73),Z4052,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1603 96),Z4903,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2344 u105 105),Z5842,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3157,(R Z6951 u70 70),Z3157,Z3157⟩⟩,⟨⟨Z993,Z4260,Z993,Z993⟩,⟨Z1834,Z5312,Z1834,Z1834⟩,⟨(R u112 Z2477 112),Z6118,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3375,Z7129,Z3375,Z3375⟩⟩,⟨⟨Z1180,Z4454,Z1180,Z1180⟩,⟨Z1971,Z5514,Z1971,Z1971⟩,⟨(R u55 Z2807 55),(R (R Z6496 u25 25) u89 89),(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3614,(R (R Z7519 u25 25) u89 89),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3661,(R (R Z7582 u25 25) u89 89),Z158⟩,⟨(R u96 Z1232 96),Z4518,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2014,Z5562,Z2014,Z2014⟩,⟨Z2892,Z6535,Z2892,Z2892⟩⟩,⟨⟨(R Z401 u70 70),Z3862,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1508,Z4716,Z1508,Z1508⟩,⟨Z2232,Z5757,Z2232,Z2232⟩,⟨Z3074,Z6808,Z3074,Z3074⟩⟩,⟨⟨Z764,Z4114,Z764,Z764⟩,⟨(R u96 Z1647 96),Z5001,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),Z5922,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,(R Z6998 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z1030,Z4322,Z1030,Z1030⟩,⟨Z1865,Z5389,Z1865,Z1865⟩,⟨Z2646,(R Z6312 u13 13),Z2646,Z2646⟩,⟨Z3454,(R Z7403 u13 13),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3718,(R (R Z7689 u25 25) u89 89),(R u65 Z233 65)⟩,⟨(R Z1333 u10 10),Z4566,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),Z5585,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z6608,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z557 75),Z3883,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1534 32),Z4754,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),Z5787,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,Z6842,Z3103,Z3103⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4166,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,Z5108,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z6007,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3260,(R (R (R Z7071 u13 13) u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u21 Z1096 21),Z4374,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1907,Z5427,Z1907,Z1907⟩,⟨(R u113 Z2712 113),Z6363,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3500,(R (R (R Z7438 u13 13) u25 25) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3773,(R (R Z7711 u25 25) u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u75 Z1396 75),Z4620,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u41 (R u9 Z2087 9) 41),Z5671,(R u41 (R u9 Z2087 9) 41),(R u41 (R u9 Z2087 9) 41)⟩,⟨(R Z2997 u114 114),(R Z6713 u70 70),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 Z601 75),Z4018,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1575 32),Z4825,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,Z5816,Z2309,Z2309⟩,⟨Z3133,(R Z6899 u70 70),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4214,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5206,Z1796,Z1796⟩,⟨(R u48 Z2460 48),(R Z6062 u70 70),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3328,Z7101,Z3328,Z3328⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4414,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z1942,Z5486,Z1942,Z1942⟩,⟨Z2774,Z6416,Z2774,Z2774⟩,⟨Z3564,(R Z7487 u13 13),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z3826,Z7770,(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),Z4666,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2178 74),Z5716,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3041,Z6740,Z3041,Z3041⟩⟩,⟨⟨(R Z670 u73 73),Z4062,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1607 96),Z4910,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z5852,Z2348,Z2348⟩,⟨Z3165,(R Z6958 u70 70),Z3165,Z3165⟩⟩,⟨⟨Z1001,Z4274,Z1001,Z1001⟩,⟨Z1844,Z5333,Z1844,Z1844⟩,⟨(R u112 Z2481 112),Z6132,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3384,Z7137,Z3384,Z3384⟩⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z4474,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1975 u70 70),Z5526,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u55 (R (R Z2813 u51 51) u53 53) 55),(R (R Z6500 u25 25) u89 89),(R u55 (R (R Z2813 u51 51) u53 53) 55),(R u55 (R (R Z2813 u51 51) u53 53) 55)⟩,⟨Z3618,Z7523,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3668,(R (R Z7587 u25 25) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1241 96),Z4534,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z5569,Z2025,Z2025⟩,⟨(R u49 (R u41 Z2901 41) 49),Z6552,(R u49 (R u41 Z2901 41) 49),(R u49 (R u41 Z2901 41) 49)⟩⟩,⟨⟨(R u74 Z497 74),Z3868,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1516 u85 85),Z4726,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2236 u105 105),Z5764,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3080,Z6813,Z3080,Z3080⟩⟩,⟨⟨(R u75 Z768 75),Z4130,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1651 96),Z5047,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),Z5946,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3224,(R Z7004 u70 70),Z3224,Z3224⟩⟩,⟨⟨Z1036,Z4334,Z1036,Z1036⟩,⟨Z1869,Z5395,Z1869,Z1869⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6328 u13 13),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3460,(R Z7409 u13 13),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3756,(R (R Z7695 u25 25) u89 89),Z262⟩,⟨(R u74 Z1350 74),Z4578,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2058 112),Z5611,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2968 u50 50),Z6625,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3976,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1548 96),Z4771,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2279 112),Z5800,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3108,Z6858,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4174,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5146,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6024,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7080 u13 13),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1102 21),Z4386,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1922,Z5436,Z1922,Z1922⟩,⟨Z2748,Z6372,Z2748,Z2748⟩,⟨Z3510,(R (R (R Z7443 u13 13) u25 25) u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z330,Z3795,(R (R Z7722 u25 25) u89 89),Z330⟩,⟨(R u75 Z1406 75),Z4630,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u41 Z2095 41),Z5684,(R u41 Z2095 41),(R u41 Z2095 41)⟩,⟨Z3002,(R (R (R Z6720 u25 25) u70 70) u89 89),Z3002,Z3002⟩⟩,⟨⟨Z648,Z4028,Z648,Z648⟩,⟨(R u32 Z1579 32),Z4859,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2330,Z5827,Z2330,Z2330⟩,⟨Z3141,(R (R (R (R Z6935 u13 13) u25 25) u70 70) u89 89),Z3141,Z3141⟩⟩,⟨⟨(R Z983 u67 67),Z4230,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5283,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6072 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,(R (R Z7119 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4426,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z1950,Z5499,Z1950,Z1950⟩,⟨(R Z2781 u114 114),Z6428,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3578,Z7492,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z357,Z3830,Z7790,Z357⟩,⟨(R u96 Z1446 96),Z4680,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2182 74),Z5727,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z3049 u115 115),Z6747,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u74 Z703 74),Z4070,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1628 32),Z4915,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2352 48),Z5862,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3181,(R Z6965 u70 70),Z3181,Z3181⟩⟩,⟨⟨Z1014,Z4284,Z1014,Z1014⟩,⟨Z1848,Z5338,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6140,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩,⟨⟨Z1201,Z4484,Z1201,Z1201⟩,⟨Z1984,Z5540,Z1984,Z1984⟩,⟨(R u55 Z2846 55),(R (R Z6504 u25 25) u89 89),(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3633,Z7533,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3677,Z7594,Z186⟩,⟨(R u96 Z1247 96),Z4546,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2029 u119 119),Z5575,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2921 113),Z6569,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3875,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1520 32),Z4733,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2248 48),Z5773,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3087,(R (R Z6831 u25 25) u89 89),Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4142,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1655 96),Z5058,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z5973,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u55 Z3229 55),(R Z7011 u70 70),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1040,Z4348,Z1040,Z1040⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5408,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2672,(R Z6344 u13 13),Z2672,Z2672⟩,⟨Z3465,(R Z7414 u13 13),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3761,(R (R Z7700 u25 25) u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1355 u89 89),Z4590,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2067 112),Z5631,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,Z6668,Z2982,Z2982⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z3990,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1558 96),Z4782,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2286 112),Z5808,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3115,(R Z6887 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z920,Z4188,Z920,Z920⟩,⟨(R (R Z1762 u66 66) u114 114),Z5170,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6045 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7087,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1114,Z4396,Z1114,Z1114⟩,⟨Z1927,Z5463,Z1927,Z1927⟩,⟨(R (R Z2755 u50 50) u53 53),Z6392,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3517,(R Z7448 u13 13),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z340,Z3813,(R (R Z7730 u25 25) u89 89),Z340⟩,⟨(R u32 Z1418 32),Z4642,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u41 (R Z2104 u33 33) 41),Z5694,(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩,⟨Z3018,(R Z6725 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z658,Z4042,Z658,Z658⟩,⟨(R u96 Z1599 96),Z4882,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,Z5833,Z2337,Z2337⟩,⟨Z3153,(R (R Z6941 u13 13) u70 70),Z3153,Z3153⟩⟩,⟨⟨Z989,Z4246,Z989,Z989⟩,⟨Z1821,Z5303,Z1821,Z1821⟩,⟨(R u112 Z2473 112),(R Z6096 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3352,(R (R Z7125 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u21 Z1162 21),Z4438,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1956,Z5505,Z1956,Z1956⟩,⟨(R Z2786 u114 114),Z6443,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3593,(R (R Z7513 u25 25) u89 89),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z377,Z3847,Z7834,Z377⟩,⟨(R u96 Z1456 96),Z4690,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2192 41),Z5743,(R u41 Z2192 41),(R u41 Z2192 41)⟩,⟨Z3054,(R (R Z6795 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨(R Z721 u70 70),Z4082,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1636 32),Z4926,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z5866,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3190,(R (R (R Z6983 u25 25) u70 70) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z1018,Z4298,Z1018,Z1018⟩,⟨Z1853,Z5368,Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z6164,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,Z7158,Z3399,Z3399⟩⟩,⟨⟨(R u32 Z1210 32),Z4498,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1991 55),Z5548,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2878,(R (R Z6516 u25 25) u89 89),Z2878,Z2878⟩,⟨Z3642,Z7543,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R (R Z7578 u25 25) u89 89),(R u65 Z30 65)⟩,⟨(R u32 Z1219 32),Z4512,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z5558,Z2004,Z2004⟩,⟨(R Z2888 u119 119),(R (R Z6529 u25 25) u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z389,Z3859,Z389,Z389⟩,⟨(R u21 Z1481 21),Z4706,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,⟨Z3066,Z6801,Z3066,Z3066⟩⟩,⟨⟨(R u75 Z761 75),Z4102,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1644 96),Z4933,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),Z5871,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3202,(R (R (R Z6990 u25 25) u70 70) u89 89),Z3202,Z3202⟩⟩,⟨⟨Z1025,Z4310,Z1025,Z1025⟩,⟨Z1859,Z5377,Z1859,Z1859⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R Z6308 u13 13) u25 25) u89 89),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3437,(R Z7398 u13 13),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3710,Z7618,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1328 u10 10) u25 25),Z4560,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2039 48),Z5582,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2947,Z6592,Z2947,Z2947⟩⟩,⟨⟨(R u75 Z544 75),Z3880,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1531 32),Z4740,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),Z5784,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,(R (R Z6838 u25 25) u89 89),Z3099,Z3099⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4160,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2408 48),Z5996,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3256,(R Z7030 u70 70),Z3256,Z3256⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4364,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,Z5416,Z1901,Z1901⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6359 u25 25) u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3495,(R (R (R Z7434 u13 13) u25 25) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z310,Z3767,(R (R Z7707 u25 25) u89 89),Z310⟩,⟨(R Z1385 u11 11),Z4610,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2076 112),Z5651,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z6704,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4006,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨Z1572,Z4812,Z1572,Z1572⟩,⟨Z2303,Z5813,Z2303,Z2303⟩,⟨(R Z3130 u53 53),(R Z6895 u70 70),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z936,Z4206,Z936,Z936⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5189,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R (R (R Z6057 u25 25) u70 70) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨(R Z1143 u85 85),Z4406,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1933,Z5476,Z1933,Z1933⟩,⟨Z2768,(R (R Z6407 u25 25) u89 89),Z2768,Z2768⟩,⟨Z3528,(R Z7474 u13 13),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3823,Z7747,(R Z348 u67 67)⟩,⟨(R u32 Z1426 32),Z4658,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2162 u10 10),Z5707,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3031,(R (R Z6737 u25 25) u89 89),Z3031,Z3031⟩⟩,⟨⟨(R Z666 u73 73),Z4054,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1604 96),Z4904,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,Z5846,Z2345,Z2345⟩,⟨Z3158,(R Z6953 u70 70),Z3158,Z3158⟩⟩,⟨⟨Z995,Z4262,Z995,Z995⟩,⟨Z1838,Z5320,Z1838,Z1838⟩,⟨(R u112 Z2478 112),Z6120,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3378,Z7131,Z3378,Z3378⟩⟩,⟨⟨Z1191,Z4458,Z1191,Z1191⟩,⟨(R Z1972 u70 70),Z5518,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u55 (R (R Z2808 u51 51) u53 53) 55),(R (R Z6497 u25 25) u89 89),(R u55 (R (R Z2808 u51 51) u53 53) 55),(R u55 (R (R Z2808 u51 51) u53 53) 55)⟩,⟨Z3615,(R (R Z7520 u25 25) u89 89),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3663,(R (R Z7583 u25 25) u89 89),Z159⟩,⟨(R u96 Z1235 96),Z4522,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z5563,Z2016,Z2016⟩,⟨Z2893,Z6536,Z2893,Z2893⟩⟩,⟨⟨(R Z403 u70 70),Z3863,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1513 u85 85) u89 89),Z4718,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u75 Z2233 75),Z5758,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3075,Z6809,Z3075,Z3075⟩⟩,⟨⟨Z765,Z4118,Z765,Z765⟩,⟨(R u96 Z1648 96),Z5028,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),Z5930,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3210,(R Z6999 u70 70),Z3210,Z3210⟩⟩,⟨⟨Z1031,Z4326,Z1031,Z1031⟩,⟨Z1866,Z5390,Z1866,Z1866⟩,⟨Z2647,(R Z6315 u13 13),Z2647,Z2647⟩,⟨Z3455,(R Z7405 u13 13),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R (R Z7691 u25 25) u89 89),(R u65 Z238 65)⟩,⟨(R u74 Z1347 74),Z4570,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2047 48),Z5586,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z6612,Z2962,Z2962⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3885,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),Z4760,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z5788,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,Z6843,Z3104,Z3104⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4168,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5113,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6008,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3261 u119 119),(R Z7073 u13 13),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u21 Z1099 21),Z4378,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1918,Z5429,Z1918,Z1918⟩,⟨(R u113 Z2713 113),Z6365,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3501,(R (R (R Z7439 u13 13) u25 25) u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3774,(R (R Z7718 u25 25) u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1403 75),Z4622,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u41 Z2089 41),Z5679,(R u41 Z2089 41),(R u41 Z2089 41)⟩,⟨(R Z2998 u114 114),(R (R Z6716 u13 13) u70 70),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u74 Z605 74),Z4020,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1576 32),Z4837,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u41 Z2312 41),Z5824,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨Z3134,(R Z6900 u70 70),Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4218,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1813 u67 67),Z5213,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2461 48),(R Z6064 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,Z7102,Z3331,Z3331⟩⟩,⟨⟨(R Z1147 u70 70),Z4416,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1943,Z5487,Z1943,Z1943⟩,⟨Z2775,Z6418,Z2775,Z2775⟩,⟨Z3566,(R Z7488 u13 13),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z353,Z3827,Z7771,Z353⟩,⟨(R u96 Z1440 96),Z4670,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2179,Z5720,Z2179,Z2179⟩,⟨Z3044,Z6742,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4064,Z671,Z671⟩,⟨(R u96 Z1608 96),Z4911,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z5857,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3166,(R (R (R Z6960 u25 25) u70 70) u89 89),Z3166,Z3166⟩⟩,⟨⟨Z1003,Z4276,Z1003,Z1003⟩,⟨Z1845,Z5335,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z6134,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3385,Z7139,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z4476,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z1976 u70 70),Z5529,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2840,(R (R Z6501 u25 25) u89 89),Z2840,Z2840⟩,⟨Z3619,Z7525,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3670,Z7588,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1242 96),Z4538,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2026 u119 119),Z5570,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u49 Z2904 49),Z6560,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u74 Z498 74),Z3869,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4728,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2242,Z5765,Z2242,Z2242⟩,⟨Z3081,Z6816,Z3081,Z3081⟩⟩,⟨⟨(R u75 Z769 75),Z4134,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1652 96),Z5053,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2399,(R Z5954 u70 70),Z2399,Z2399⟩,⟨(R u55 Z3225 55),(R Z7007 u70 70),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z1037,Z4338,Z1037,Z1037⟩,⟨Z1870,Z5396,Z1870,Z1870⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6340 u13 13),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3462,(R Z7410 u13 13),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3758,(R (R Z7696 u25 25) u89 89),Z263⟩,⟨Z1351,Z4582,Z1351,Z1351⟩,⟨(R u112 Z2061 112),Z5616,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2970 u50 50),Z6628,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3978,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1549 96),Z4773,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2280 112),Z5801,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3109,Z6869,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4178,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5158,Z1749,Z1749⟩,⟨(R u112 Z2432 112),Z6028,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7082,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u21 Z1104 21),Z4390,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1923,Z5440,Z1923,Z1923⟩,⟨Z2749,Z6377,Z2749,Z2749⟩,⟨Z3512,(R Z7444 u13 13),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z334,Z3799,(R (R Z7724 u25 25) u89 89),Z334⟩,⟨(R Z1408 u89 89),Z4634,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u41 (R u9 Z2096 9) 41),Z5685,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩,⟨Z3005,(R Z6721 u70 70),Z3005,Z3005⟩⟩,⟨⟨Z652,Z4030,Z652,Z652⟩,⟨(R u32 Z1580 32),Z4867,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,Z5830,Z2331,Z2331⟩,⟨Z3147,(R (R Z6936 u13 13) u70 70),Z3147,Z3147⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4234,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1818,Z5291,Z1818,Z1818⟩,⟨(R u48 Z2467 48),(R Z6080 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3339,(R (R Z7120 u25 25) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u21 Z1159 21),Z4430,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1951,Z5501,Z1951,Z1951⟩,⟨(R Z2782 u114 114),Z6432,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z359,Z3831,Z7803,Z359⟩,⟨(R u96 Z1450 96),Z4682,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2183 u105 105),Z5728,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R Z3050 u115 115),(R Z6780 u13 13),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u74 Z704 74),Z4074,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1629 32),Z4916,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2359 48),Z5863,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3182,(R Z6966 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z1015,Z4286,Z1015,Z1015⟩,⟨Z1850,Z5339,Z1850,Z1850⟩,⟨(R u112 Z2487 112),Z6148,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3394,Z7146,Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1203 32),Z4486,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,Z5541,Z1988,Z1988⟩,⟨(R u55 Z2847 55),(R (R Z6510 u25 25) u89 89),(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3635,Z7534,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3680,Z7595,Z187⟩,⟨Z1250,Z4550,Z1250,Z1250⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R u113 Z2924 113),Z6570,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3876,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z4734,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2249 48),Z5778,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3088,(R (R Z6833 u25 25) u89 89),Z3088,Z3088⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4146,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1656 96),Z5065,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z5977,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3234,(R Z7022 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z1041,Z4350,Z1041,Z1041⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5409,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R Z6348 u13 13),Z2673,Z2673⟩,⟨Z3467,(R Z7415 u13 13),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3762,(R (R Z7702 u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨Z1360,Z4594,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z5637,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,Z6672,Z2984,Z2984⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3994,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1559 96),Z4799,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2287 112),Z5809,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3117,(R Z6888 u70 70),Z3117,Z3117⟩⟩,⟨⟨(R Z931 u114 114),Z4190,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5176,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6046 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7089,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1121,Z4398,Z1121,Z1121⟩,⟨Z1929,Z5464,Z1929,Z1929⟩,⟨(R (R Z2756 u50 50) u53 53),Z6396,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3519,(R Z7451 u13 13),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z341,Z3816,(R (R Z7731 u25 25) u89 89),Z341⟩,⟨(R u32 Z1419 32),Z4644,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨(R Z3020 u51 51),(R Z6726 u70 70),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z659,Z4044,Z659,Z659⟩,⟨(R u96 Z1600 96),Z4888,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z5834,Z2341,Z2341⟩,⟨Z3154,(R (R (R Z6948 u25 25) u70 70) u89 89),Z3154,Z3154⟩⟩,⟨⟨Z990,Z4250,Z990,Z990⟩,⟨Z1822,Z5308,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z6100 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3357,(R (R Z7126 u25 25) u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),Z4442,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z1958,Z5506,Z1958,Z1958⟩,⟨(R u55 Z2795 55),Z6444,(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3594,(R (R Z7514 u25 25) u89 89),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z378,Z3850,Z7836,Z378⟩,⟨(R u96 Z1457 96),Z4694,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u41 Z2200 41),Z5744,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3055,Z6796,Z3055,Z3055⟩⟩,⟨⟨Z724,Z4086,Z724,Z724⟩,⟨(R u32 Z1637 32),Z4927,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),Z5867,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3191,(R (R (R Z6984 u25 25) u70 70) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z1019,Z4300,Z1019,Z1019⟩,⟨Z1854,Z5371,Z1854,Z1854⟩,⟨(R u113 Z2517 113),(R Z6300 u13 13),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,Z7161,Z3432,Z3432⟩⟩,⟨⟨(R u32 Z1212 32),Z4500,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1992,Z5550,Z1992,Z1992⟩,⟨Z2879,(R (R Z6522 u25 25) u89 89),Z2879,Z2879⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3658,(R (R Z7579 u25 25) u89 89),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u32 Z1221 32),Z4514,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2007,Z5560,Z2007,Z2007⟩,⟨(R Z2890 u119 119),(R (R Z6532 u25 25) u89 89),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z398,Z3860,Z398,Z398⟩,⟨(R (R Z1489 u13 13) u25 25),Z4710,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u75 Z2224 75),Z5751,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3067,Z6804,Z3067,Z3067⟩⟩,⟨⟨(R u75 Z762 75),Z4106,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1645 96),Z4935,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),Z5872,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3205,(R (R (R Z6991 u25 25) u70 70) u89 89),Z3205,Z3205⟩⟩,⟨⟨Z1027,Z4314,Z1027,Z1027⟩,⟨Z1860,Z5380,Z1860,Z1860⟩,⟨Z2628,(R Z6309 u13 13),Z2628,Z2628⟩,⟨Z3451,(R (R (R Z7400 u13 13) u25 25) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3713,Z7621,(R Z192 u67 67)⟩,⟨(R Z1329 u25 25),Z4562,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2041 48),Z5583,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2956,Z6596,Z2956,Z2956⟩⟩,⟨⟨(R u75 Z545 75),Z3881,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1532 32),Z4741,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),Z5785,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,Z6839,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4162,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2409 48),Z6000,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3258 u119 119),(R Z7068 u13 13),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4366,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1905,Z5417,Z1905,Z1905⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z6360 u25 25) u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3496,(R (R (R Z7435 u13 13) u25 25) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z320,Z3769,(R (R Z7709 u25 25) u89 89),Z320⟩,⟨(R u75 Z1394 75),Z4614,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2079,Z5652,Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z6708,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4010,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u32 Z1573 32),Z4818,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u41 Z2306 41),Z5814,(R u41 Z2306 41),(R u41 Z2306 41)⟩,⟨(R Z3131 u53 53),(R Z6896 u70 70),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z941,Z4210,Z941,Z941⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5191,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R (R (R Z6058 u25 25) u70 70) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3322,Z7098,Z3322,Z3322⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4408,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1934,Z5480,Z1934,Z1934⟩,⟨Z2769,(R (R Z6408 u25 25) u89 89),Z2769,Z2769⟩,⟨Z3533,(R Z7481 u13 13),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3824,Z7757,(R Z349 u67 67)⟩,⟨(R u32 Z1430 32),Z4660,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨Z3032,Z6738,Z3032,Z3032⟩⟩,⟨⟨(R Z667 u73 73),Z4056,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1605 96),Z4906,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2346 u105 105),Z5849,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3163,(R Z6954 u70 70),Z3163,Z3163⟩⟩,⟨⟨Z997,Z4266,Z997,Z997⟩,⟨Z1840,Z5330,Z1840,Z1840⟩,⟨(R u112 Z2479 112),(R (R Z6126 u25 25) u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3380,Z7132,Z3380,Z3380⟩⟩,⟨⟨(R Z1195 u85 85),Z4462,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z1973 u70 70),Z5519,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u55 (R (R Z2809 u51 51) u53 53) 55),(R (R Z6498 u25 25) u89 89),(R u55 (R (R Z2809 u51 51) u53 53) 55),(R u55 (R (R Z2809 u51 51) u53 53) 55)⟩,⟨Z3616,(R (R Z7521 u25 25) u89 89),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3665,(R (R Z7585 u25 25) u89 89),Z160⟩,⟨(R u96 Z1236 96),Z4526,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5564,Z2021,Z2021⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z404,Z3864,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z4720,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u75 Z2234 75),Z5759,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3077,Z6810,Z3077,Z3077⟩⟩,⟨⟨Z766,Z4122,Z766,Z766⟩,⟨(R u96 Z1649 96),Z5035,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),Z5934,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3211,(R Z7001 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z1034,Z4330,Z1034,Z1034⟩,⟨Z1867,Z5393,Z1867,Z1867⟩,⟨Z2648,(R Z6316 u13 13),Z2648,Z2648⟩,⟨Z3456,(R Z7406 u13 13),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3733,(R (R Z7692 u25 25) u89 89),(R (R Z244 u70 70) u85 85)⟩,⟨Z1348,Z4574,Z1348,Z1348⟩,⟨(R u48 Z2048 48),Z5597,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,Z6620,Z2965,Z2965⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3886,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1546 96),Z4767,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2274 112),Z5792,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z6850,Z3105,Z3105⟩⟩,⟨⟨Z883,Z4170,Z883,Z883⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5114,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6012,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3262 u119 119),(R Z7074 u13 13),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u21 Z1100 21),Z4382,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1919,Z5430,Z1919,Z1919⟩,⟨(R u113 Z2724 113),Z6367,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3505,(R (R (R Z7441 u13 13) u25 25) u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z328,Z3793,(R (R Z7720 u25 25) u89 89),Z328⟩,⟨Z1404,Z4624,Z1404,Z1404⟩,⟨(R u41 (R u9 Z2090 9) 41),Z5680,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩,⟨Z2999,(R Z6717 u70 70),Z2999,Z2999⟩⟩,⟨⟨Z646,Z4022,Z646,Z646⟩,⟨(R u32 Z1577 32),Z4848,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2319 u13 13),Z5825,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3135,(R (R Z6932 u13 13) u70 70),Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4222,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5214,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2464 48),(R Z6066 u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3333,Z7105,Z3333,Z3333⟩⟩,⟨⟨Z1148,Z4418,Z1148,Z1148⟩,⟨Z1945,Z5491,Z1945,Z1945⟩,⟨Z2776,Z6420,Z2776,Z2776⟩,⟨Z3572,(R (R Z7490 u25 25) u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z354,Z3828,Z7782,Z354⟩,⟨(R u96 Z1444 96),Z4674,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2180 74),Z5723,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3046 u115 115),Z6743,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4066,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨Z1624,Z4912,Z1624,Z1624⟩,⟨(R u48 Z2350 48),Z5859,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3167,(R Z6961 u70 70),Z3167,Z3167⟩⟩,⟨⟨Z1005,Z4278,Z1005,Z1005⟩,⟨Z1846,Z5336,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6136,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3388,Z7140,Z3388,Z3388⟩⟩,⟨⟨(R Z1199 u119 119),Z4478,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1977,Z5534,Z1977,Z1977⟩,⟨(R u55 Z2841 55),(R (R Z6502 u25 25) u89 89),(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3620,Z7526,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3672,Z7591,Z184⟩,⟨(R u96 Z1244 96),Z4540,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2027 u119 119),Z5571,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u49 (R u41 Z2907 41) 49),Z6564,(R u49 (R u41 Z2907 41) 49),(R u49 (R u41 Z2907 41) 49)⟩⟩,⟨⟨(R u74 Z501 74),Z3873,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4730,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z5766,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3082,(R (R Z6829 u25 25) u89 89),Z3082,Z3082⟩⟩,⟨⟨Z774,Z4136,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5055,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R Z5956 u70 70),Z2401,Z2401⟩,⟨(R u55 Z3226 55),(R Z7008 u70 70),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨Z1038,Z4342,Z1038,Z1038⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6341 u13 13),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3463,(R (R (R Z7412 u13 13) u25 25) u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3759,(R (R Z7697 u25 25) u89 89),Z267⟩,⟨(R u74 Z1352 74),Z4584,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2064 112),Z5624,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2973,Z6656,Z2973,Z2973⟩⟩,⟨⟨Z565,Z3982,Z565,Z565⟩,⟨(R u96 Z1556 96),Z4777,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2281 112),Z5805,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3111,Z6872,Z3111,Z3111⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4182,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1759 u114 114),Z5163,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2433 112),(R Z6030 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7084 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u21 Z1105 21),Z4392,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨Z2750,Z6380,Z2750,Z2750⟩,⟨Z3514,(R Z7445 u13 13),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z335,Z3800,(R (R Z7725 u25 25) u89 89),Z335⟩,⟨Z1413,Z4636,Z1413,Z1413⟩,⟨(R u41 (R u9 Z2099 9) 41),Z5686,(R u41 (R u9 Z2099 9) 41),(R u41 (R u9 Z2099 9) 41)⟩,⟨Z3006,(R Z6722 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z653,Z4034,Z653,Z653⟩,⟨(R u32 Z1581 32),Z4875,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z5831,Z2335,Z2335⟩,⟨Z3151,(R (R Z6937 u13 13) u70 70),Z3151,Z3151⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4238,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1819,Z5297,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z6084 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3341,(R (R Z7122 u25 25) u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u21 Z1160 21),Z4432,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1953,Z5502,Z1953,Z1953⟩,⟨(R Z2783 u114 114),Z6440,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3589,Z7499,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z360,Z3832,Z7810,Z360⟩,⟨(R u96 Z1451 96),Z4686,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨(R Z3051 u115 115),(R (R (R Z6782 u13 13) u25 25) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z707,Z4078,Z707,Z707⟩,⟨(R u32 Z1632 32),Z4922,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z5864,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3184,(R Z6969 u70 70),Z3184,Z3184⟩⟩,⟨⟨Z1016,Z4290,Z1016,Z1016⟩,⟨Z1851,Z5361,Z1851,Z1851⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6152,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3395,Z7147,Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1206 32),Z4490,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1989 55),Z5543,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2853,(R (R Z6512 u25 25) u89 89),Z2853,Z2853⟩,⟨Z3639,Z7537,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3703,Z7597,(R (R Z188 u66 66) u67 67)⟩,⟨Z1307,Z4554,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z5579,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z6572,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3877,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1522 32),Z4736,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2253 48),Z5779,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3092,(R (R Z6834 u25 25) u89 89),Z3092,Z3092⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4150,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1657 96),Z5072,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z5980,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3249,(R Z7025 u70 70),Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1044 21),Z4354,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5410,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2674,Z6349,Z2674,Z2674⟩,⟨Z3488,(R Z7417 u13 13),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z300,Z3763,(R (R Z7703 u25 25) u89 89),Z300⟩,⟨Z1369,Z4598,Z1369,Z1369⟩,⟨(R u112 Z2071 112),Z5643,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩,⟨⟨(R Z590 u11 11),Z3996,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1560 96),Z4804,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2292,Z5810,Z2292,Z2292⟩,⟨Z3118,(R (R (R Z6890 u25 25) u70 70) u89 89),Z3118,Z3118⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4194,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z6048 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7090,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1134,Z4400,Z1134,Z1134⟩,⟨Z1930,Z5469,Z1930,Z1930⟩,⟨(R (R Z2757 u50 50) u53 53),Z6398,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3521,(R Z7452 u13 13),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z342,Z3817,(R (R Z7732 u25 25) u89 89),Z342⟩,⟨(R u32 Z1420 32),Z4646,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u41 Z2138 41),Z5701,(R u41 Z2138 41),(R u41 Z2138 41)⟩,⟨(R Z3021 u51 51),(R Z6733 u13 13),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z660,Z4046,Z660,Z660⟩,⟨(R u96 Z1601 96),Z4900,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2342 u105 105),Z5836,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3155,(R Z6949 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z991,Z4254,Z991,Z991⟩,⟨Z1824,Z5309,Z1824,Z1824⟩,⟨(R u112 Z2475 112),(R Z6112 u13 13),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3359,(R (R Z7127 u25 25) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4446,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1962,Z5508,Z1962,Z1962⟩,⟨(R u55 Z2796 55),Z6448,(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3595,(R (R Z7516 u25 25) u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z379,Z3852,Z379,Z379⟩,⟨(R u96 Z1458 96),Z4696,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u41 Z2201 41),Z5747,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3056,Z6797,Z3056,Z3056⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4090,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u32 Z1639 32),Z4928,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),Z5868,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3192,(R (R (R Z6986 u25 25) u70 70) u89 89),Z3192,Z3192⟩⟩,⟨⟨Z1021,Z4302,Z1021,Z1021⟩,⟨Z1856,Z5372,Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R (R Z6305 u13 13) u25 25) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3433,Z7162,Z3433,Z3433⟩⟩,⟨⟨(R u32 Z1215 32),Z4502,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u55 Z1993 55),Z5554,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2882,(R (R Z6524 u25 25) u89 89),Z2882,Z2882⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3660,(R (R Z7580 u25 25) u89 89),Z141⟩,⟨(R u96 Z1229 96),Z4516,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z5561,Z2010,Z2010⟩,⟨(R Z2891 u119 119),Z6533,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z400 u70 70),Z3861,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1502,Z4714,Z1502,Z1502⟩,⟨(R u75 Z2225 75),Z5752,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3068,(R (R Z6807 u25 25) u89 89),Z3068,Z3068⟩⟩,⟨⟨(R u75 Z763 75),Z4110,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1646 96),Z4971,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),Z5914,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3207,(R Z6996 u70 70),Z3207,Z3207⟩⟩,⟨⟨Z1028,Z4318,Z1028,Z1028⟩,⟨Z1863,Z5381,Z1863,Z1863⟩,⟨Z2645,(R Z6311 u13 13),Z2645,Z2645⟩,⟨Z3452,(R Z7402 u13 13),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3716,(R (R Z7688 u25 25) u89 89),(R u65 Z231 65)⟩,⟨(R (R Z1330 u10 10) u25 25),Z4564,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2044 48),Z5584,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z6600,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z548 75),Z3882,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1533 32),Z4751,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),Z5786,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,Z6840,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4164,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1712,Z5107,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6005,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3259 u119 119),(R Z7069 u13 13),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1095,Z4370,Z1095,Z1095⟩,⟨Z1906,Z5423,Z1906,Z1906⟩,⟨(R Z2680 u114 114),Z6361,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3498,(R (R (R Z7436 u13 13) u25 25) u89 89),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3771,(R (R Z7710 u25 25) u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨Z1395,Z4618,Z1395,Z1395⟩,⟨(R u41 Z2084 41),Z5661,(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨(R Z2996 u114 114),Z6712,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 Z600 75),Z4014,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1574 32),Z4822,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u41 Z2307 41),Z5815,(R u41 Z2307 41),(R u41 Z2307 41)⟩,⟨Z3132,(R Z6898 u70 70),Z3132,Z3132⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4212,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5192,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2459 48),(R (R (R Z6059 u25 25) u70 70) u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4410,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z1937,Z5484,Z1937,Z1937⟩,⟨Z2770,Z6412,Z2770,Z2770⟩,⟨Z3563,(R Z7482 u13 13),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3825,Z7761,(R Z351 u67 67)⟩,⟨(R u32 Z1431 32),Z4662,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z5715,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3035,Z6739,Z3035,Z3035⟩⟩,⟨⟨(R Z669 u73 73),Z4058,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1606 96),Z4907,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2347 u105 105),Z5851,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3164,(R Z6957 u70 70),Z3164,Z3164⟩⟩,⟨⟨Z999,Z4270,Z999,Z999⟩,⟨Z1843,Z5332,Z1843,Z1843⟩,⟨(R u112 Z2480 112),(R (R Z6127 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3382,Z7135,Z3382,Z3382⟩⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z4466,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z1974 u70 70),Z5525,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u55 (R (R Z2810 u51 51) u53 53) 55),(R (R Z6499 u25 25) u89 89),(R u55 (R (R Z2810 u51 51) u53 53) 55),(R u55 (R (R Z2810 u51 51) u53 53) 55)⟩,⟨Z3617,Z7522,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3666,(R (R Z7586 u25 25) u89 89),Z161⟩,⟨(R u96 Z1238 96),Z4530,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2024 u119 119),Z5565,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u49 Z2898 49),Z6548,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z405 u70 70),Z3866,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R Z1515 u89 89),Z4722,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2235 75),Z5760,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3078,Z6812,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z767 75),Z4126,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1650 96),Z5041,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),Z5942,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u55 Z3222 55),(R Z7003 u70 70),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1035,Z4332,Z1035,Z1035⟩,⟨Z1868,Z5394,Z1868,Z1868⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6320 u13 13),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3458,(R Z7408 u13 13),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3735,(R (R Z7694 u25 25) u89 89),Z261⟩,⟨(R u74 Z1349 74),Z4576,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2050 48),Z5609,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2967 u50 50),Z6624,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3974,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1547 96),Z4769,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2275 112),Z5794,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3106,Z6857,Z3106,Z3106⟩⟩,⟨⟨Z894,Z4172,Z894,Z894⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5137,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6020,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3264,(R Z7076 u13 13),Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1101 21),Z4384,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1920,Z5432,Z1920,Z1920⟩,⟨Z2734,Z6368,Z2734,Z2734⟩,⟨Z3506,(R (R (R Z7442 u13 13) u25 25) u89 89),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z329,Z3794,(R (R Z7721 u25 25) u89 89),Z329⟩,⟨(R u75 Z1405 75),Z4626,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u41 (R u9 Z2093 9) 41),Z5681,(R u41 (R u9 Z2093 9) 41),(R u41 (R u9 Z2093 9) 41)⟩,⟨Z3000,(R Z6718 u70 70),Z3000,Z3000⟩⟩,⟨⟨Z647,Z4026,Z647,Z647⟩,⟨(R u32 Z1578 32),Z4857,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2329,Z5826,Z2329,Z2329⟩,⟨Z3137,(R (R Z6933 u13 13) u70 70),Z3137,Z3137⟩⟩,⟨⟨Z967,Z4226,Z967,Z967⟩,⟨(R (R Z1815 u67 67) u115 115),Z5266,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R Z6068 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3335,(R (R Z7118 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨(R u21 Z1151 21),Z4422,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1948,Z5492,Z1948,Z1948⟩,⟨Z2780,Z6425,Z2780,Z2780⟩,⟨Z3575,Z7491,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z356,Z3829,Z7785,Z356⟩,⟨(R u96 Z1445 96),Z4678,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2181 74),Z5724,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3047 u115 115),Z6746,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z697 u10 10),Z4068,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z4913,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2351 48),Z5861,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3179,(R Z6962 u70 70),Z3179,Z3179⟩⟩,⟨⟨Z1009,Z4282,Z1009,Z1009⟩,⟨Z1847,Z5337,Z1847,Z1847⟩,⟨(R u112 Z2484 112),Z6138,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3392,Z7143,Z3392,Z3392⟩⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z4482,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1978,Z5537,Z1978,Z1978⟩,⟨(R u55 Z2843 55),(R (R Z6503 u25 25) u89 89),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3632,Z7529,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3675,Z7592,Z185⟩,⟨(R u96 Z1245 96),Z4542,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2028 u119 119),Z5574,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u49 (R u41 Z2910 41) 49),Z6568,(R u49 (R u41 Z2910 41) 49),(R u49 (R u41 Z2910 41) 49)⟩⟩,⟨⟨(R u74 Z504 74),Z3874,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1519,Z4732,Z1519,Z1519⟩,⟨(R u48 Z2247 48),Z5767,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3086,(R (R Z6830 u25 25) u89 89),Z3086,Z3086⟩⟩,⟨⟨Z777,Z4138,Z777,Z777⟩,⟨(R u96 Z1654 96),Z5056,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z5972 u13 13),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u55 Z3228 55),(R Z7010 u70 70),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1039,Z4346,Z1039,Z1039⟩,⟨Z1873,Z5407,Z1873,Z1873⟩,⟨Z2671,(R Z6343 u13 13),Z2671,Z2671⟩,⟨Z3464,(R Z7413 u13 13),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3760,(R (R Z7699 u25 25) u89 89),(R (R Z268 u2 2) u5 5)⟩,⟨(R u74 Z1353 74),Z4586,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2065 112),Z5628,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3986,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1557 96),Z4779,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2285 112),Z5807,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3112,Z6873,Z3112,Z3112⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4186,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5164,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2434 112),(R Z6032 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7086,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1112,Z4394,Z1112,Z1112⟩,⟨Z1925,Z5453,Z1925,Z1925⟩,⟨Z2754,Z6384,Z2754,Z2754⟩,⟨Z3515,(R Z7447 u13 13),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z336,Z3810,(R (R Z7726 u25 25) u89 89),Z336⟩,⟨(R u32 Z1414 32),Z4638,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u41 (R u9 Z2102 9) 41),Z5692,(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩,⟨Z3009,(R Z6723 u70 70),Z3009,Z3009⟩⟩,⟨⟨Z654,Z4038,Z654,Z654⟩,⟨(R u32 Z1582 32),Z4877,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z5832,Z2336,Z2336⟩,⟨Z3152,(R (R Z6940 u13 13) u70 70),Z3152,Z3152⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4242,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1820,Z5302,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z6092 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3351,(R (R Z7123 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4434,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1955,Z5503,Z1955,Z1955⟩,⟨(R Z2785 u114 114),Z6441,(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3591,(R (R Z7512 u25 25) u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z374,Z3842,Z7811,Z374⟩,⟨(R u96 Z1452 96),Z4688,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2191 41),Z5731,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3052,(R Z6788 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z716 74),Z4080,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1634 32),Z4923,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2361 48),Z5865,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3189,(R (R (R Z6982 u25 25) u70 70) u89 89),Z3189,Z3189⟩⟩,⟨⟨Z1017,Z4294,Z1017,Z1017⟩,⟨Z1852,Z5362,Z1852,Z1852⟩,⟨(R u113 Z2515 113),Z6160,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3397,Z7150,Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1209 32),Z4494,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z5547,Z1990,Z1990⟩,⟨Z2866,(R (R Z6514 u25 25) u89 89),Z2866,Z2866⟩,⟨Z3641,Z7541,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3704,Z7599,(R (R Z189 u66 66) u67 67)⟩,⟨Z1322,Z4556,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z5580,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2942 u89 89) u105 105),Z6580,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3878,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1523 32),Z4737,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2254 48),Z5781,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3093,(R (R Z6836 u25 25) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4154,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1658 96),Z5087,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),(R (R Z5986 u25 25) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3250,(R Z7028 u70 70),Z3250,Z3250⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4358,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1899,Z5411,Z1899,Z1899⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6357 u25 25) u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3489,(R Z7421 u13 13),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z308,Z3764,(R (R Z7704 u25 25) u89 89),Z308⟩,⟨Z1378,Z4602,Z1378,Z1378⟩,⟨(R u112 Z2073 112),Z5646,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z6684,Z2988,Z2988⟩⟩,⟨⟨(R Z591 u10 10),Z3998,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1561 96),Z4805,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,Z5811,Z2295,Z2295⟩,⟨Z3121,(R Z6892 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4198,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1770,Z5183,Z1770,Z1770⟩,⟨Z2453,(R Z6050 u70 70),Z2453,Z2453⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7092,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1139,Z4402,Z1139,Z1139⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨(R (R Z2759 u50 50) u53 53),Z6400,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3524,(R Z7456 u13 13),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z346,Z3820,Z7735,Z346⟩,⟨(R u32 Z1424 32),Z4650,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u41 Z2141 41),Z5704,(R u41 Z2141 41),(R u41 Z2141 41)⟩,⟨(R Z3023 u51 51),Z6734,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z664,Z4050,Z664,Z664⟩,⟨(R u96 Z1602 96),Z4902,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2343 u105 105),Z5837,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3156,(R Z6950 u70 70),Z3156,Z3156⟩⟩,⟨⟨Z992,Z4258,Z992,Z992⟩,⟨Z1828,Z5311,Z1828,Z1828⟩,⟨(R u112 Z2476 112),Z6115,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3372,Z7128,Z3372,Z3372⟩⟩,⟨⟨(R u55 Z1167 55),Z4450,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1967,Z5511,Z1967,Z1967⟩,⟨(R u55 Z2797 55),(R (R Z6494 u25 25) u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3613,(R (R Z7517 u25 25) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z385,Z3854,Z385,Z385⟩,⟨Z1463,Z4698,Z1463,Z1463⟩,⟨(R u41 Z2203 41),Z5748,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3060,Z6798,Z3060,Z3060⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4094,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1642 32),Z4929,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),Z5869,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3193,(R (R (R Z6987 u25 25) u70 70) u89 89),Z3193,Z3193⟩⟩,⟨⟨Z1022,Z4306,Z1022,Z1022⟩,⟨Z1857,Z5373,Z1857,Z1857⟩,⟨(R u113 Z2519 113),(R (R (R Z6306 u13 13) u25 25) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z7166,Z3434,Z3434⟩⟩,⟨⟨(R u32 Z1216 32),Z4506,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1996 55),Z5555,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2885,(R (R Z6526 u25 25) u89 89),Z2885,Z2885⟩,⟨Z3649,Z7560,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41870 ok41870)
