import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38036 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 900827137522073616) (lf 1126008766681727046) (lf 1589410)) (node (lf 7718002739) (lf 1135043456478969976) (lf 7718002739) (lf 7718002739)) (node (lf 7583965263) (lf 1125974681820889096) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 2818883606) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7674638256168252850316) (lf 756694358199435294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 9298059818845317169180) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 693631311247785996) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 882790193923702810) (lf 1056881) (lf 1056881))) (node (node (lf 120409073901723) (lf 981891932693938220) (lf 120409073901723) (lf 120409073901723)) (node (lf 499761) (lf 9298239993616737894484) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 693632410356760590) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 1062960569982205988) (lf 3309867) (lf 3309867))) (node (node (lf 128105521160329) (lf 981891933633462330) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 630578717038575624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577380161131920359472) (lf 81366679322644) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3490145) (lf 1126008766681628714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155085) (lf 756694357796782104) (lf 9076861061328427384936) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 9297915697060171284496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027399313) (lf 1044909887320309768) (lf 14027399313) (lf 14027399313)) (node (lf 9445854496202495295672) (lf 137447141097494) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3557007381) (lf 981874339568369694) (lf 3557007381) (lf 3557007381)) (node (lf 137451571470490) (lf 7600959365160463040542) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368537) (lf 909804095509151756) (lf 14564368537) (lf 14564368537)) (node (lf 3326217) (lf 9002893898167406329882) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 981891932828155950) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1614019) (lf 882786895388745748) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 78068681326606) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 107756703334438) (lf 3350935) (lf 3350935))) (node (node (lf 59927477723179) (lf 1135017068199903304) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928820162635) (lf 7305550239107557474312) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852679219) (lf 81367216242708) (lf 7852679219) (lf 7852679219)) (node (lf 3408241) (lf 1062957271447273522) (lf 3408241) (lf 3408241)))) (node (node (node (lf 25840603766799) (lf 927831143637172248) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307581975) (lf 7822176175558769311768) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327672045637) (lf 9002902895471056437256) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654822838458) (lf 108857154650134) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30238650343447) (lf 878304193193394216) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091067) (lf 9298122875837170237480) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 1107962482066341900) (lf 138003407790235) (lf 138003407790235)) (node (lf 3473689) (lf 134148203528228) (lf 3473689) (lf 3473689))) (node (node (lf 270367) (lf 954870335466537012) (lf 270367) (lf 270367)) (node (lf 1468229559387799623) (lf 891801247240732698) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7315742763) (lf 1062927584633176078) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 1107994367903711270) (lf 3293511) (lf 3293511))) (node (node (lf 12819226767) (lf 963883580894396494) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 666607517144612872) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104933028053) (lf 882786896328556564) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506553) (lf 127550328815666) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9346855575561) (lf 878297595318222876) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 9298113859841822457880) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254355) (lf 639588115719241740) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153060609606910140) (lf 1108019656671526934) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 828750302635262088) (lf 783720904101576748) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 666610812592488462) (lf 6376087639) (lf 6376087639)) (node (lf 3195173) (lf 129749620244516) (lf 3195173) (lf 3195173))) (node (node (lf 1324114368627277863) (lf 963870386754863158) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 114912455614661) (lf 8657715250) (lf 114912455614661) (lf 114912455614661)) (node (lf 138554573168844) (lf 9076842997451894620174) (lf 138554573168844) (lf 138554573168844)) (node (lf 3539279) (lf 107756703334442) (lf 3539279) (lf 3539279))) (node (node (lf 16174686383) (lf 981902377450422358) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 1098953083653898248) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 69826975031351) (lf 84664945688598) (lf 69826975031351) (lf 69826975031351)) (node (lf 3473791) (lf 891820483862380612) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 40134926016521) (lf 954852740864573456) (lf 9076897071433748742214) (lf 40134926016521)) (node (lf 33538661834789) (lf 7379382255796850196496) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 909801896485896200) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554745) (lf 5503238166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221205) (lf 819744752982736926) (lf 221205) (lf 221205)) (node (lf 32439015923739) (lf 8855392004271011168284) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385289) (lf 76968632811532) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 1062934181702877210) (lf 2105585) (lf 2105585))) (node (node (lf 119859250970779) (lf 1144008874291871788) (lf 119859250970779) (lf 119859250970779)) (node (lf 401441) (lf 74769341095944) (lf 401441) (lf 401441)) (node (lf 194621209395302) (lf 7453178238191565750286) (lf 194621209395302) (lf 194621209395302)) (node (lf 3227955) (lf 129749620506660) (lf 3227955) (lf 3227955))) (node (node (lf 127555698237576) (lf 1144016570873266234) (lf 127555698237576) (lf 127555698237576)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 81369363677204) (lf 16175177905) (lf 16175177905)) (node (lf 3195235) (lf 134148203888682) (lf 3195235) (lf 3195235)))) (node (node (node (lf 42334217805837) (lf 783715955561054232) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036562613) (lf 7600959357463881646096) (lf 134153036562613) (lf 134153036562613)) (node (lf 6107603027) (lf 909801896485994504) (lf 6107603027) (lf 6107603027)) (node (lf 68727731871803) (lf 5503336470) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46732801155093) (lf 1134996726899245086) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 7895981175048344272936) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 76969169731596) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3211535) (lf 9224263834251578359834) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 1135002774548742190) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 3355713558) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960348811304) (lf 78068681359374) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3473729) (lf 127550328553510) (lf 3473729) (lf 3473729))) (node (node (lf 130304812884109) (lf 954875282128011340) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625469003) (lf 8707502788712033533960) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332435) (lf 1098959680723828756) (lf 8255332435) (lf 8255332435)) (node (lf 3506545) (lf 909835981346619442) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1215997190170869775) (lf 963877532842246168) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 93696104730989123407757334) (lf 6715425574329711493144) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 1044909887320637448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084797) (lf 1126008766681628694) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 5838725143) (lf 918841537642201128) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 9150395803058917769260) (lf 12684992669) (lf 12684992669)) (node (lf 137453651968154) (lf 9076680866765797359628) (lf 137453651968154) (lf 137453651968154)) (node (lf 3391773) (lf 108856349114404) (lf 3391773) (lf 3391773))) (node (node (lf 1319071) (lf 981891933230809140) (lf 1319071) (lf 1319071)) (node (lf 117661570228418) (lf 3355754529) (lf 117661570228418) (lf 117661570228418)) (node (lf 1941613) (lf 882783597793673230) (lf 1941613) (lf 1941613)) (node (lf 3539273) (lf 1098989367538040870) (lf 3539273) (lf 3539273))) (node (node (lf 3288719401) (lf 1117005968225271886) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 9076464691784659927048) (lf 114912724033677) (lf 114912724033677)) (node (lf 138555110105300) (lf 891794095583313940) (lf 138555110105300) (lf 138555110105300)) (node (lf 3244411) (lf 137447141425202) (lf 3244411) (lf 3244411)))) (node (node (node (lf 82209907429036952849072136) (lf 900809546141335580) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 6641539521041959993372) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 9076437672385918910476) (lf 47834326425623) (lf 47834326425623)) (node (lf 14093889002893577470014) (lf 84665751076890) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7969822190145161560200) (lf 878301994438541356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 9298077857433082495048) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 9002677718788222386190) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 107757643005988) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663461) (lf 1116992774085738550) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 135247849472033) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114734799) (lf 81366276554772) (lf 17114734799) (lf 17114734799)) (node (lf 3391829) (lf 129749620244522) (lf 3391829) (lf 3391829))) (node (node (lf 11879653521) (lf 1117010366271782998) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 693629114908885000) (lf 114912858300559) (lf 114912858300559)) (node (lf 113039213249465437307715638) (lf 1107970178647539734) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (node (lf 878285499884830736) (lf 9224281871739832057924) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 92919001391241) (lf 981874338628845584) (lf 9003074068540780544074) (lf 92919001391241)) (node (lf 64324987412517) (lf 9297843639466133225488) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 1098953083654029320) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 137447141064726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 417815) (lf 900827138461597726) (lf 417815) (lf 417815)) (node (lf 94902964506261946789871642) (lf 9298239962830412316700) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973286937) (lf 909804095509135372) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 909811792090644506) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 900815593925050414) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564857) (lf 1107960283781840904) (lf 1564857) (lf 1564857)) (node (lf 7047274567) (lf 78068144439310) (lf 7047274567) (lf 7047274567)) (node (lf 3424565) (lf 1062977062656868388) (lf 3424565) (lf 3424565))) (node (node (lf 1342130966965370923) (lf 954873083104755784) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1486246157188956235) (lf 9076428662987640897544) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057856721) (lf 81367216209940) (lf 132507057856721) (lf 132507057856721)) (node (lf 3342691) (lf 1108013059601661994) (lf 3342691) (lf 3342691)))) (node (node (node (lf 112710479126669) (lf 819744752580083736) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339772796967) (lf 8855391997673941401616) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718264915) (lf 1098953083654127624) (lf 7718264915) (lf 7718264915)) (node (lf 114248139091603013227069530) (lf 135247849472022) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 117110136316053) (lf 878296496611885096) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094074909) (lf 7600959370658021179432) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978075) (lf 76971317215244) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408145) (lf 9076843004048964386842) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798358) (lf 878301994975412276) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 108862456250390) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789159081) (lf 1062927584633110542) (lf 132506789159081) (lf 132506789159081)) (node (lf 3178821) (lf 909834881834975270) (lf 3178821) (lf 3178821))) (node (node (lf 129754989961356) (lf 981896879892283468) (lf 129754989961356) (lf 129754989961356)) (node (lf 51132458639373) (lf 666607513118081032) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867093) (lf 909808493555761172) (lf 68727597867093) (lf 68727597867093)) (node (lf 3211639) (lf 1098987168514752562) (lf 3211639) (lf 3211639)))) (node (node (node (lf 113810124972175) (lf 1134996726496591896) (lf 113810124972175) (lf 113810124972175)) (node (lf 135252682408119) (lf 7822320290746845429784) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704470204565) (lf 8707908112678497615880) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 127550328815638) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 963862690173468712) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 9298113870836938735660) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 1062926485121810444) (lf 8389369947) (lf 8389369947)) (node (lf 3522845) (lf 129749620178980) (lf 3522845) (lf 3522845))) (node (node (lf 29140078370853) (lf 1144013272338382900) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 5503238177) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792233005) (lf 8707754993589701623822) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293515) (lf 134148203888678) (lf 3293515) (lf 3293515))) (node (node (lf 3288702993) (lf 963886881576763476) (lf 3288702993) (lf 3288702993)) (node (lf 936861435992506508) (lf 74769609441288) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023543) (lf 1098959680724156436) (lf 2023543) (lf 2023543)) (node (lf 3441021) (lf 1126027458379579442) (lf 3441021) (lf 3441021)))) (node (node (node (lf 114908697059469) (lf 954870333855924252) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 7895963154052764991516) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 666609714020384780) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114816759) (lf 1098962979258662938) (lf 17114816759) (lf 17114816759))) (node (node (lf 3959660571) (lf 918828892922937388) (lf 3959660571) (lf 3959660571)) (node (lf 12819292319) (lf 8855392028460266979400) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 78067875889166) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 909835981346619428) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663433) (lf 900822190994817082) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 1044943972181000225) (lf 128106595147913) (lf 128106595147913)) (node (lf 17047617742) (lf 891794094777614356) (lf 17047617742) (lf 17047617742)) (node (lf 3359067) (lf 107757643005994) (lf 3359067) (lf 3359067))) (node (node (lf 32439284441139) (lf 1144031966183538774) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893198023) (lf 74770146426888) (lf 13893198023) (lf 13893198023)) (node (lf 140204310192311) (lf 3355738134) (lf 140204310192311) (lf 140204310192311)) (node (lf 878294295977984016) (lf 9076843027138708570180) (lf 878294295977984016) (lf 878294295977984016))))) (node (node (node (node (lf 109961364504713) (lf 1144003925214478352) (lf 1126027458379579474) (lf 109961364504713)) (node (lf 64324987297813) (lf 6420223621556246741008) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 882780298319052808) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302812360920) (lf 5503270934) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 679987) (lf 954852741804097566) (lf 679987) (lf 679987)) (node (lf 138001394393243) (lf 6862999530218191224862) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885015) (lf 1107962482066227212) (lf 16711885015) (lf 16711885015)) (node (lf 3547567) (lf 1107970178647736346) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 954870335063883822) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548465) (lf 78068681285646) (lf 1548465) (lf 1548465)) (node (lf 6912794663) (lf 1044913185855143950) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 1108019656671526948) (lf 3359035) (lf 3359035))) (node (node (lf 59926672416811) (lf 981894680869027912) (lf 59926672416811) (lf 59926672416811)) (node (lf 119860459299010) (lf 639585916427550728) (lf 119860459299010) (lf 119860459299010)) (node (lf 9445818463007429755056) (lf 1044916484390043668) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3178861) (lf 891820483057057842) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112160656195725) (lf 900809545872900120) (lf 112160656195725) (lf 112160656195725)) (node (lf 65425170161715) (lf 6641539518842936737816) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135158341) (lf 8560172030501967134728) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204578660539) (lf 107757643005974) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 116560313385109) (lf 878300894658461736) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107741) (lf 8855364989270316662824) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 909804095509250060) (lf 67626072694811) (lf 67626072694811)) (node (lf 3522833) (lf 111055640772644) (lf 3522833) (lf 3522833))) (node (node (lf 855771900802187406) (lf 918833290969448500) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630279) (lf 17247649814) (lf 1630279) (lf 1630279)) (node (lf 131957033337000) (lf 891790796242960398) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342661) (lf 1107993268392067110) (lf 3342661) (lf 3342661))) (node (node (lf 34637770743847) (lf 1144026466477916236) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 666607514460258312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13724936103172250681428) (lf 1098959680723894292) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3408249) (lf 1044946171204288562) (lf 3408249) (lf 3408249)))) (node (node (node (lf 113260302041231) (lf 756694358065217564) (lf 113260302041231) (lf 113260302041231)) (node (lf 3825655849) (lf 7822347312344609701912) (lf 3825655849) (lf 3825655849)) (node (lf 134154714382484) (lf 9076897037348888281096) (lf 134154714382484) (lf 134154714382484)) (node (lf 139105067180221) (lf 137447141425174) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715094446217) (lf 1080956280485314600) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341883) (lf 7822320302841473335342) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 9003074034455920082956) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 108856349179940) (lf 3473695) (lf 3473695))) (node (node (lf 160532187676709) (lf 918834390481076278) (lf 160532187676709) (lf 160532187676709)) (node (lf 57729259970569) (lf 3355787297) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 9224281842053018107918) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359055) (lf 1099005860212703270) (lf 3359055) (lf 3359055))) (node (node (lf 7583703057) (lf 1117009266760155220) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 909801896485765128) (lf 1695823) (lf 1695823)) (node (lf 66528440148023) (lf 9076843000750429503508) (lf 66528440148023) (lf 66528440148023)) (node (lf 3359103) (lf 1108019656671526962) (lf 3359103) (lf 3359103)))) (node (node (node (lf 114908697043081) (lf 1080953531236483100) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416524441) (lf 7600959364060951412764) (lf 12416524441) (lf 12416524441)) (node (lf 16510550231) (lf 76969169567756) (lf 16510550231) (lf 16510550231)) (node (lf 1153061709118619838) (lf 84667898576922) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 6107389979) (lf 954870334929666092) (lf 6107389979) (lf 6107389979)) (node (lf 17114325151) (lf 9298113888429124780108) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 909805195020648462) (lf 778321) (lf 778321)) (node (lf 3522857) (lf 1098987168514752548) (lf 3522857) (lf 3522857))) (node (node (lf 57727649128457) (lf 954865386523361338) (lf 57727649128457) (lf 57727649128457)) (node (lf 119310502109321) (lf 1108013059601661985) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 693635709831168020) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 108857154650154) (lf 3375457) (lf 3375457))) (node (node (lf 7717953587) (lf 1144034163059310682) (lf 7717953587) (lf 7717953587)) (node (lf 936862535504150670) (lf 74772293910536) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 139654554370230) (lf 129749620129814) (lf 139654554370230) (lf 139654554370230)) (node (lf 810737552788455440) (lf 9002920943954426413126) (lf 810737552788455440) (lf 810737552788455440)))))) (node (node (node (node (node (lf 1122313) (lf 918823943845543952) (lf 8707908146763358076998) (lf 1122313)) (node (lf 11289920815357227335731) (lf 1144050655733727352) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5436465169) (lf 74770146443272) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 3355754518) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850312) (lf 774708756708950046) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064487979) (lf 7822338307344378200092) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401673) (lf 693631311784656908) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 891797393312661530) (lf 2105599) (lf 2105599))) (node (node (lf 102265185861787) (lf 1080958479508570156) (lf 102265185861787) (lf 102265185861787)) (node (lf 499745) (lf 9298239994716249522262) (lf 499745) (lf 499745)) (node (lf 1777825) (lf 693632410490978318) (lf 1777825) (lf 1777825)) (node (lf 3326251) (lf 1107996566926999588) (lf 3326251) (lf 3326251))) (node (node (lf 101166882300040) (lf 1080966176089964602) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560226109437932765320) (lf 630578717172793352) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 111225898279994892218925104) (lf 81367216193556) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3514795) (lf 111056177938474) (lf 3514795) (lf 3514795)))) (node (node (node (lf 24740957921293) (lf 878294296514854936) (lf 9076897092324469669996) (lf 24740957921293)) (node (lf 134702591025301) (lf 7527046280379342618640) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948497) (lf 1107960283043020808) (lf 16174948497) (lf 16174948497)) (node (lf 2056315) (lf 107756703334422) (lf 2056315) (lf 2056315))) (node (node (lf 5704687637) (lf 981891931754414110) (lf 5704687637) (lf 5704687637)) (node (lf 137451705688218) (lf 7822320294045380313118) (lf 137451705688218) (lf 137451705688218)) (node (lf 16711885001) (lf 1044912086343532556) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 9224254827052323602458) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228692) (lf 1080959579020197934) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1630403) (lf 81369363652628) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 909805195020779534) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 108856349179942) (lf 3375425) (lf 3375425))) (node (node (lf 59926403964941) (lf 1144024267454660680) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688581) (lf 7453124191697502322696) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255365235) (lf 882786895388819476) (lf 8255365235) (lf 8255365235)) (node (lf 3441009) (lf 1098986069003108402) (lf 3441009) (lf 3441009)))) (node (node (node (lf 43432789811215) (lf 954852741401444376) (lf 43432789811215) (lf 43432789811215)) (node (lf 65425170161703) (lf 7895963151853741735960) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 9076689871766028861448) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 1044943972181000214) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 900812295390167080) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058221) (lf 9298239969427482083368) (lf 12685058221) (lf 12685058221)) (node (lf 16779010250) (lf 1125976880844259340) (lf 16779010250) (lf 16779010250)) (node (lf 3490073) (lf 135247849373732) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 963869287243235380) (lf 270365) (lf 270365)) (node (lf 118211393167559) (lf 3355738145) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 1098956382189010958) (lf 8255266891) (lf 8255266891)) (node (lf 3342663) (lf 1126008766681628710) (lf 3342663) (lf 3342663))) (node (node (lf 104465417232526) (lf 963883583041880142) (lf 104465417232526) (lf 104465417232526)) (node (lf 112713566560397) (lf 8559955857719852957704) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 8560172037099036901396) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539321) (lf 129749620506674) (lf 3539321) (lf 3539321)))) (node (node (node (lf 82208726765350394861289480) (lf 810737553593761820) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 8855401009271242670104) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 639588116256112652) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153060609204256956) (lf 1126034055449444374) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 972865490711117960) (lf 878297596391964716) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8523341871) (lf 9298113875234985246772) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 666610812726706190) (lf 6376087631) (lf 6376087631)) (node (lf 3227941) (lf 134148203626532) (lf 3227941) (lf 3227941))) (node (node (lf 1324114369164148775) (lf 963877534855512118) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 119310502125765) (lf 17247649842) (lf 119310502125765) (lf 119310502125765)) (node (lf 138554573168812) (lf 9003074035555431710734) (lf 138554573168812) (lf 138554573168812)) (node (lf 3277139) (lf 108856349179946) (lf 3277139) (lf 3277139))) (node (node (lf 11879686313) (lf 981902379597906006) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 1107960283042856968) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 65427854778423) (lf 84665214124054) (lf 65427854778423) (lf 65427854778423)) (node (lf 3506559) (lf 9076689904751377694788) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 40134926082057) (lf 954870333050617872) (lf 1126010965704982602) (lf 40134926082057)) (node (lf 33538661834773) (lf 7600743184681767469072) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965257) (lf 74772293926920) (lf 7583965257) (lf 7583965257)) (node (lf 136905775456473) (lf 127550328455190) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 417813) (lf 837759151492251678) (lf 417813) (lf 417813)) (node (lf 67623924949035) (lf 9298113862040845713436) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 76969169682444) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 1125984577425588250) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 1056817) (lf 74775448043528) (lf 1056817) (lf 1056817)) (node (lf 1597603) (lf 693632413443768334) (lf 1597603) (lf 1597603)) (node (lf 3326259) (lf 134148203888676) (lf 3326259) (lf 3326259))) (node (node (lf 32438747504683) (lf 918844286085726280) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 630578720125583368) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145169) (lf 1044916484390027284) (lf 16175145169) (lf 16175145169)) (node (lf 3228003) (lf 135247849734186) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1207006484530069517) (lf 878297595049787416) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134152768102548) (lf 7822320286348798918672) (lf 134152768102548) (lf 134152768102548)) (node (lf 7718215763) (lf 74772294025224) (lf 7718215763) (lf 7718215763)) (node (lf 69827243696219) (lf 127550328553494) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 46732801187861) (lf 1144003926154002462) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 7379481348182792060968) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 882782497342308364) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 9224281848650087874586) (lf 3244303) (lf 3244303))) (node (node (lf 17044242358287) (lf 1135014320159031342) (lf 17044242358287) (lf 17044242358287)) (node (lf 178125984563269) (lf 10804936726) (lf 178125984563269) (lf 178125984563269)) (node (lf 13282196222757367775272) (lf 891790796242894862) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506497) (lf 134148203626534) (lf 3506497) (lf 3506497))) (node (node (lf 103365905588364) (lf 954875284275494988) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132458688525) (lf 9002650693891923230728) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332403) (lf 1107966880112787476) (lf 8255332403) (lf 8255332403)) (node (lf 3539313) (lf 108857154650162) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1216014783430656015) (lf 981874339165716504) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12752191671) (lf 7896017195049270280216) (lf 12752191671) (lf 12752191671)) (node (lf 134704738771141) (lf 1098953083654389768) (lf 134704738771141) (lf 134704738771141)) (node (lf 114852675792889672658419804) (lf 111056177938454) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838921751) (lf 927833893154439208) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 137453651968154) (lf 9224254819355742208012) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440925) (lf 111055640805412) (lf 3440925) (lf 3440925))) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 107756703236129) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 8707745986390446866446) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 1107996566926999590) (lf 3162443) (lf 3162443))) (node (node (lf 3288719377) (lf 1135020366734786638) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323533) (lf 693629111150755848) (lf 130306155323533) (lf 130306155323533)) (node (lf 138555110105268) (lf 9002902902068126203924) (lf 138555110105268) (lf 138555110105268)) (node (lf 3375485) (lf 1062977062656868402) (lf 3375485) (lf 3375485)))) (node (node (node (lf 82209907429036952849055752) (lf 918823944650850332) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7379454319987958022172) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 666609713080860684) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634616894) (lf 909811792090529818) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1269787) (lf 837764099630121004) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 7822347338732888768584) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 9076464695083194810382) (lf 8523604055) (lf 8523604055)) (node (lf 3162407) (lf 1044942872669356068) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174565) (lf 1135007172595253302) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 107757643005985) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114734767) (lf 81366410772500) (lf 17114734767) (lf 17114734767)) (node (lf 3424597) (lf 134148203626538) (lf 3424597) (lf 3424597))) (node (node (lf 16174686377) (lf 1135024764781297750) (lf 16174686377) (lf 16174686377)) (node (lf 14027448519) (lf 8559982879317617229832) (lf 14027448519) (lf 14027448519)) (node (lf 140204444672215) (lf 1125984577425457174) (lf 140204444672215) (lf 140204444672215)) (node (lf 734172510832263184) (lf 1107993268392181828) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 110512261177481) (lf 1080953530431176720) (lf 1062977062656868434) (lf 110512261177481)) (node (lf 64324987412501) (lf 6198808649475800924176) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 1107960283042988040) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 3355787286) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 679959) (lf 918823944785068062) (lf 679959) (lf 679959)) (node (lf 94905178124558541550665770) (lf 7379481342685233922078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8120901657) (lf 76971317166092) (lf 8120901657) (lf 8120901657)) (node (lf 3449251) (lf 84667898675226) (lf 3449251) (lf 3449251))) (node (node (lf 85837127663781805736280084) (lf 918829992434565166) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 666609719321985036) (lf 1564849) (lf 1564849)) (node (lf 7047274535) (lf 78068681310222) (lf 7047274535) (lf 7047274535)) (node (lf 3473717) (lf 1108013059601661988) (lf 3473717) (lf 3473717))) (node (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 1486246157188972619) (lf 639585915353808904) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057856689) (lf 882786895388786708) (lf 132507057856689) (lf 132507057856689)) (node (lf 3178857) (lf 1099008059235991594) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112711552868493) (lf 878301993096364056) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508519) (lf 9298239956233342550032) (lf 65424767508519) (lf 65424767508519)) (node (lf 12470512453668972429395) (lf 1107960283043086344) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 140204713140443) (lf 137447141163030) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117110136348821) (lf 783718705078321192) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 1062926485121482764) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440913) (lf 9224434971037418749978) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550798350) (lf 837768497676632116) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 112163609419970) (lf 5503197206) (lf 112163609419970) (lf 112163609419970)) (node (lf 136904835670185) (lf 1098956382188945422) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 107757643005990) (lf 3195205) (lf 3195205))) (node (node (lf 1433647) (lf 1080976071694614604) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 5682263782215928414216) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 81369363791892) (lf 68727597867061) (lf 68727597867061)) (node (lf 3252619) (lf 1107994367903711282) (lf 3252619) (lf 3252619)))) (node (node (node (lf 113811198713999) (lf 1144003925751349272) (lf 113811198713999) (lf 113811198713999)) (node (lf 16510337207) (lf 7896107267041817853976) (lf 16510337207) (lf 16510337207)) (node (lf 134154915848388) (lf 9003056017858387312648) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792886373586534460) (lf 129749620506646) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210772) (lf 963877533915988008) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 9298276000423524368428) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 1107962482066604044) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 134148203560996) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681447624741) (lf 837769597188259894) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 10805198886) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314407980) (lf 9076689875064563744782) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342667) (lf 135247849734182) (lf 3342667) (lf 3342667))) (node (node (lf 7583703085) (lf 981901277938794580) (lf 7583703085) (lf 7583703085)) (node (lf 1062963875027697804) (lf 74770146312200) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66528440377431) (lf 1107966880113115156) (lf 66528440377431) (lf 66528440377431)) (node (lf 3473789) (lf 1099008059235991602) (lf 3473789) (lf 3473789)))) (node (node (node (lf 114908697059465) (lf 963859940924637212) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622761) (lf 9297915703657241051164) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415303) (lf 8707529812508821061644) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578889919) (lf 1125984577425539098) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 50031738724379) (lf 918841537910636588) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325175) (lf 9298113886230101524552) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 78068144324622) (lf 8523603999) (lf 8523603999)) (node (lf 3309863) (lf 108857154650148) (lf 3309863) (lf 3309863))) (node (node (lf 57727112241161) (lf 900827140340645946) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035269) (lf 1107994367903711265) (lf 128107132035269) (lf 128107132035269)) (node (lf 17047617710) (lf 81369363562516) (lf 17047617710) (lf 17047617710)) (node (lf 3391835) (lf 1062957271447273514) (lf 3391835) (lf 3391835))) (node (node (lf 3691421747) (lf 1080983768276009050) (lf 3691421747) (lf 3691421747)) (node (lf 113813078204559) (lf 882780298319003656) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654621749462) (lf 108856349065238) (lf 139654621749462) (lf 139654621749462)) (node (lf 774708755769425936) (lf 9003074065242245660740) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 109962438246537) (lf 734172511369134104) (lf 1108019656671526994) (lf 109962438246537)) (node (lf 93089501971846011145191444) (lf 7379454313390888255504) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16174948557) (lf 891787497708011528) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302812360888) (lf 129749620178966) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 954870333990141982) (lf 1220629) (lf 1220629)) (node (lf 138001528610971) (lf 7896017198347805163550) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 1125976880844144652) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 1125984577425653786) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 963865988708352046) (lf 103914386186389) (lf 103914386186389)) (node (lf 1515697) (lf 78073983025166) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 1062927584633061390) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1126034055449444388) (lf 3391803) (lf 3391803))) (node (node (lf 33538124898341) (lf 981894683016511560) (lf 33538124898341) (lf 33538124898341)) (node (lf 119860593516738) (lf 639585916695986184) (lf 119860593516738) (lf 119860593516738)) (node (lf 7986913395) (lf 1098959680723795988) (lf 7986913395) (lf 7986913395)) (node (lf 3244397) (lf 909834881834975282) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112161729937549) (lf 900827138058944536) (lf 112161729937549) (lf 112161729937549)) (node (lf 30239992635415) (lf 7822131139562495524888) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 8707745983091911983112) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654890217690) (lf 1044942872669356054) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 116560313417877) (lf 819747502097350696) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685107381) (lf 9298086847040151207976) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 76971317280780) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375385) (lf 5503238180) (lf 3375385) (lf 3375385))) (node (node (lf 87971601793166) (lf 918841538447507508) (lf 87971601793166) (lf 87971601793166)) (node (lf 47834058006599) (lf 127550328414230) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355079848104) (lf 909805195020877838) (lf 136355079848104) (lf 136355079848104)) (node (lf 3162439) (lf 1126007667169984550) (lf 3162439) (lf 3162439))) (node (node (lf 25841409253391) (lf 1144026468625399884) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 666607514997129224) (lf 114912724082885) (lf 114912724082885)) (node (lf 13724936103172250681396) (lf 1107966880112853012) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3424633) (lf 1062960569982206002) (lf 3424633) (lf 3424633)))) (node (node (node (lf 113261375783055) (lf 878294296783290396) (lf 113261375783055) (lf 113261375783055)) (node (lf 3825655833) (lf 8855364980474223640600) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070629994644) (lf 9224479997138087886856) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664527037) (lf 1108013059601661974) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280490633) (lf 1116985077504344104) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 8855337970971087274030) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 111055640870948) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 927841589735833654) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 111059332055090) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 1107963581578231822) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440975) (lf 1108013059601661990) (lf 3440975) (lf 3440975))) (node (node (lf 11879702701) (lf 1135023665269669972) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139655) (lf 74772293795848) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826975260727) (lf 9003074038853966594068) (lf 69826975260727) (lf 69826975260727)) (node (lf 3383707) (lf 1126034055449444402) (lf 3383707) (lf 3383707)))) (node (node (node (lf 114910844559497) (lf 1116982328255512604) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622825) (lf 7822320292945868685340) (lf 16711622825) (lf 16711622825)) (node (lf 135254427492550) (lf 76971317051404) (lf 135254427492550) (lf 135254427492550)) (node (lf 1056895) (lf 1107970178647638042) (lf 1056895) (lf 1056895))) (node (node (lf 102815008792731) (lf 963864889196724268) (lf 102815008792731) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 8855392031758801862734) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 78070828679182) (lf 1056863) (lf 1056863)) (node (lf 3162411) (lf 1107994367903711268) (lf 3162411) (lf 3162411))) (node (node (lf 89464347826477860678582280) (lf 963872585778118714) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 5239505895649074839560) (lf 128106595131529) (lf 128106595131529)) (node (lf 13577380161132188991568) (lf 7231817312605183361044) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3408225) (lf 1044943972181000234) (lf 3408225) (lf 3408225))) (node (node (lf 3959873587) (lf 1117024659922944112) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1044909887320260616) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 134148203511830) (lf 2039929) (lf 2039929)) (node (lf 819744752043212816) (lf 9224281872839343685702) (lf 819744752043212816) (lf 819744752043212816)))))) (node (node (node (node (node (lf 22541666230281) (lf 918841536031588368) (lf 9076843028238220197958) (lf 22541666230281)) (node (lf 1482805) (lf 1144052854756982908) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 882780298319020040) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554793) (lf 108856349081622) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252833928) (lf 783715955963707422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624059232299) (lf 9298077833243826683932) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901719) (lf 8707556834106585333772) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 909811792090578970) (lf 2105597) (lf 2105597))) (node (node (lf 119857371906203) (lf 1116987276527599660) (lf 119857371906203) (lf 119857371906203)) (node (lf 466993) (lf 630578723279699976) (lf 466993) (lf 466993)) (node (lf 140751985574048) (lf 693632410759413774) (lf 140751985574048) (lf 140751985574048)) (node (lf 3359023) (lf 1126010965704917028) (lf 3359023) (lf 3359023))) (node (node (lf 127555698294953) (lf 1116994973108994106) (lf 127555698294953) (lf 127555698294953)) (node (lf 8560262138234951729288) (lf 630578717441228808) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177961) (lf 882786895388770324) (lf 16175177961) (lf 16175177961)) (node (lf 3539297) (lf 1062960569982205994) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42333143965709) (lf 774708756306296856) (lf 9224480056511715786868) (lf 42333143965709)) (node (lf 134702859460757) (lf 7379481334988652527632) (lf 134702859460757) (lf 134702859460757)) (node (lf 8855378520966094717072) (lf 882780298319118344) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827377979483) (lf 108856349179926) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29139004497941) (lf 1080953531370700830) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 7896107270340352737310) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1062926485121449996) (lf 14564270233) (lf 14564270233)) (node (lf 3293453) (lf 7453376403172240179226) (lf 3293453) (lf 3293453))) (node (node (lf 846764701413228684) (lf 1080971124630487086) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1663171) (lf 1098959680723755028) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 78070828810254) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 111055640870950) (lf 3408193) (lf 3408193))) (node (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 639585919380340744) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896979) (lf 81369363726356) (lf 7986896979) (lf 7986896979)) (node (lf 3457393) (lf 1107993268392067122) (lf 3457393) (lf 3457393)))) (node (node (node (lf 43433863553039) (lf 954870333587488792) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 9371702677753190219800) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 8560199052099731406856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727732084845) (lf 1098987168514752534) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 900827139132686376) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058205) (lf 9372062974519473537064) (lf 12685058205) (lf 12685058205)) (node (lf 14698496154) (lf 882782498282045452) (lf 14698496154) (lf 14698496154)) (node (lf 3522841) (lf 3355787300) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 963877534721294388) (lf 270361) (lf 270361)) (node (lf 113263121064130) (lf 8657453092) (lf 113263121064130) (lf 113263121064130)) (node (lf 8255266859) (lf 1107963581577969678) (lf 8255266859) (lf 8255266859)) (node (lf 3424585) (lf 111056177938470) (lf 3424585) (lf 3424585))) (node (node (lf 1450033) (lf 981897979403911246) (lf 1450033) (lf 1450033)) (node (lf 130305886871693) (lf 8707529810309797806088) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641074869) (lf 8707745989688981749780) (lf 136905641074869) (lf 136905641074869)) (node (lf 3187075) (lf 134148203888690) (lf 3187075) (lf 3187075)))) (node (node (node (lf 82209907356971112272592904) (lf 819744752848519196) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 9298239960631389061144) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 8707502790911056789516) (lf 65427317907539) (lf 65427317907539)) (node (lf 2089087) (lf 1126035154961088534) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320454292) (lf 810742501865848876) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8523341855) (lf 7896107283534492270646) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 666610813532012558) (lf 8523604059) (lf 8523604059)) (node (lf 3260709) (lf 135247849472036) (lf 3260709) (lf 3260709))) (node (node (lf 1324114369164197927) (lf 981884785264377910) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128106595147973) (lf 127550328553505) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957301805228) (lf 9076897040647423164430) (lf 131957301805228) (lf 131957301805228)) (node (lf 3293523) (lf 111055640870954) (lf 3293523) (lf 3293523))) (node (node (lf 11879686289) (lf 1080981569252753494) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 1125974681820774408) (lf 114912858300615) (lf 114912858300615)) (node (lf 113039213253971786519593046) (lf 84665750994966) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (node (lf 3539327) (lf 9224263857341322543172) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1188989886728896521) (lf 963859940119330832) (lf 8707908148962381332554) (lf 1188989886728896521)) (node (lf 64325524299827) (lf 7822104113566684741648) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 1044909887320277000) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456441) (lf 134148203528214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 679957) (lf 878304192522305566) (lf 679957) (lf 679957)) (node (lf 67623924949019) (lf 8855401011470265925660) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385241) (lf 882782497342259212) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 882790193923768346) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 819750800632234030) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 74775448141832) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1589410) (lf 9224065669270903930894) (lf 1589410) (lf 1589410)) (node (lf 3375413) (lf 135247849734180) (lf 3375413) (lf 3375413))) (node (node (lf 1342130966160048171) (lf 918844288233209928) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 58829979623499) (lf 8559919828922833928200) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145137) (lf 1062930883167944724) (lf 16175145137) (lf 16175145137)) (node (lf 3260771) (lf 137447141425194) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1207006484530167821) (lf 810737553325326360) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 134153036538004) (lf 7896107262643771342864) (lf 134153036538004) (lf 134153036538004)) (node (lf 6107619411) (lf 1044909887320375304) (lf 6107619411) (lf 6107619411)) (node (lf 69827243499579) (lf 129749620244502) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99516339658901) (lf 1144021518340046878) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107771) (lf 7822203205952626606120) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 891789696731267084) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293455) (lf 1098962979259039770) (lf 3293455) (lf 3293455))) (node (node (lf 86440483642843358226989070) (lf 1144009973803499566) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 178126521434181) (lf 17247387670) (lf 178126521434181) (lf 178126521434181)) (node (lf 136905372803273) (lf 909805195020812302) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522881) (lf 135247849472038) (lf 3522881) (lf 3522881))) (node (node (lf 129754989985965) (lf 963882481382768716) (lf 129754989985965) (lf 129754989985965)) (node (lf 59928551710733) (lf 9076437670186895654920) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 882786895388885012) (lf 7718199347) (lf 7718199347)) (node (lf 3195253) (lf 1044943972181000242) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1216014783430770703) (lf 1080953530968047640) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135252682408119) (lf 7896026202248525037592) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311307415701) (lf 1107960283043348488) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658419772) (lf 1107996566926999574) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 47832447049751) (lf 954855490918711336) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 7527172396562072010796) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 8707754992490189996044) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 5503270948) (lf 3473693) (lf 3473693))) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 44535120453701) (lf 108856349081633) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 9076680867865308987406) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195211) (lf 1126010965704917030) (lf 3195211) (lf 3195211))) (node (node (lf 7583703087) (lf 1144027565989544014) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 74769206788104) (lf 130305886822541) (lf 130305886822541)) (node (lf 136355885252788) (lf 9076689878363098628116) (lf 136355885252788) (lf 136355885252788)) (node (lf 3391869) (lf 1099005860212703282) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79724190736521) (lf 927831143905607708) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7600815248872875294748) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 666609713215078412) (lf 65427317907527) (lf 65427317907527)) (node (lf 14093889002893577273406) (lf 84667898560538) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 32437673631771) (lf 900814494413422636) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 8855365006862502707272) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 693632409685639182) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 1062957271447273508) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 1144014371850010678) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 107760797237316) (lf 128107668906183) (lf 128107668906183)) (node (lf 16174932143) (lf 81367216078868) (lf 16174932143) (lf 16174932143)) (node (lf 3490133) (lf 135247849472042) (lf 3490133) (lf 3490133))) (node (node (lf 16174686353) (lf 1135024766928781398) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 74769341120520) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672183) (lf 2550431766) (lf 140204444672183) (lf 140204444672183)) (node (lf 734173610343907344) (lf 1126007667170099268) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 110512261243017) (lf 1116982327450206224) (lf 1099005860212703314) (lf 110512261243017)) (node (lf 33538661720085) (lf 7379400270195359711248) (lf 33538661720085) (lf 33538661720085)) (node (lf 16174948559) (lf 1125974681820905480) (lf 16174948559) (lf 16174948559)) (node (lf 136905641107641) (lf 108856349114390) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 417819) (lf 918841536971112478) (lf 417819) (lf 417819)) (node (lf 94905178124558541550665754) (lf 7822203200455068467230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 1062926485121433612) (lf 14564384981) (lf 14564384981)) (node (lf 3482023) (lf 1062934181702942746) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 927837191689322542) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 76969169657868) (lf 2105535) (lf 2105535)) (node (lf 7986798663) (lf 882783596853886990) (lf 7986798663) (lf 7986798663)) (node (lf 3359031) (lf 1099008059235991588) (lf 3359031) (lf 3359031))) (node (node (lf 26941055131685) (lf 963880282359513160) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 5682236760618164142088) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057660081) (lf 909808493555662868) (lf 132507057660081) (lf 132507057660081)) (node (lf 3211625) (lf 1126029657402867754) (lf 3211625) (lf 3211625)))) (node (node (node (lf 112711552966797) (lf 837759151089598488) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 7379400274593406222360) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1125974681821003784) (lf 1744981) (lf 1744981)) (node (lf 140204713140411) (lf 891820483057057814) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 98966516727957) (lf 878297596123529256) (lf 98966516727957) (lf 98966516727957)) (node (lf 4094009373) (lf 8855337967672552390696) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 1125976880844193804) (lf 67626072694859) (lf 67626072694859)) (node (lf 3457297) (lf 3355754532) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614550765582) (lf 900818892459933748) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 116561655931074) (lf 10805198870) (lf 116561655931074) (lf 116561655931074)) (node (lf 136355549880520) (lf 1125977980355821582) (lf 136355549880520) (lf 136355549880520)) (node (lf 3227973) (lf 1044942872669356070) (lf 3227973) (lf 3227973))) (node (node (lf 26941189349415) (lf 1117004868713644108) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 666607514057605128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528305913909) (lf 1044916484390141972) (lf 66528305913909) (lf 66528305913909)) (node (lf 3277175) (lf 1126008766681628722) (lf 3277175) (lf 3277175)))) (node (node (node (lf 113811198828687) (lf 1144021517937393688) (lf 113811198828687) (lf 113811198828687)) (node (lf 1515577) (lf 8855337958876459368472) (lf 1515577) (lf 1515577)) (node (lf 118761551593620) (lf 9076842994153359736840) (lf 118761551593620) (lf 118761551593620)) (node (lf 139105067245805) (lf 134148203888662) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 981877088682983464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 7822239238048180518958) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 1125976880844521484) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 135247849406500) (lf 3408159) (lf 3408159))) (node (node (lf 160531650773029) (lf 900819991971561526) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 17247649830) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429734148749316948012) (lf 909805195557945358) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3391821) (lf 137447141425190) (lf 3391821) (lf 3391821))) (node (node (lf 3288670225) (lf 981901280086278228) (lf 3288670225) (lf 3288670225)) (node (lf 1062962225558880396) (lf 882780298318888968) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69827109511255) (lf 1125981278891032596) (lf 69827109511255) (lf 69827109511255)) (node (lf 3506557) (lf 1108015258624950322) (lf 3506557) (lf 3506557)))) (node (node (node (lf 114910844559503) (lf 963877533110681628) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622745) (lf 6862999529118679597084) (lf 12416622745) (lf 12416622745)) (node (lf 135254427492550) (lf 9002677717688710758412) (lf 135254427492550) (lf 135254427492550)) (node (lf 17114816703) (lf 84665751093274) (lf 17114816703) (lf 17114816703))) (node (node (lf 3959676955) (lf 927836092177694764) (lf 3959676955) (lf 3959676955)) (node (lf 12819226783) (lf 8855401035659521736776) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 78068681195534) (lf 778333) (lf 778333)) (node (lf 3326247) (lf 1044943972181000228) (lf 3326247) (lf 3326247))) (node (node (lf 26940786647049) (lf 918836589504331834) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 127550328815649) (lf 114912455598217) (lf 114912455598217)) (node (lf 16107815086) (lf 1098959680723664916) (lf 16107815086) (lf 16107815086)) (node (lf 3539291) (lf 1098986069003108394) (lf 3539291) (lf 3539291))) (node (node (lf 63225610018867) (lf 1117012565295038554) (lf 63225610018867) (lf 63225610018867)) (node (lf 13893197967) (lf 891787497707962376) (lf 13893197967) (lf 13893197967)) (node (lf 139654621749430) (lf 5503221782) (lf 139654621749430) (lf 139654621749430)) (node (lf 783715955024183312) (lf 9224434994127162933316) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 109962438312073) (lf 734173610880778264) (lf 1126034055449444434) (lf 109962438312073)) (node (lf 93091568025198314593337380) (lf 7600815242275805528080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 909801896485928968) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302812229816) (lf 134148203560982) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3556974613) (lf 963859941058854942) (lf 3556974613) (lf 3556974613)) (node (lf 104466222637210) (lf 8043591150937750011934) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564368585) (lf 76969169698828) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 7453367395972985421850) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186381) (lf 963877534318641198) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105529) (lf 81367216168980) (lf 2105529) (lf 2105529)) (node (lf 66528037642343) (lf 1098956382188896270) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 1126035154961088548) (lf 3506491) (lf 3506491))) (node (node (lf 24741897609229) (lf 1080973872671359048) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 639585917232857096) (lf 1679437) (lf 1679437)) (node (lf 8255348851) (lf 1107966880112754708) (lf 8255348851) (lf 8255348851)) (node (lf 3285391) (lf 107757643006002) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112161730035853) (lf 918823944382414872) (lf 112161730035853) (lf 112161730035853)) (node (lf 65424633258023) (lf 6420223625954293252120) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 8560181037701221892104) (lf 64327135158293) (lf 64327135158293)) (node (lf 139654890217658) (lf 1098986069003108374) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 2080579607) (lf 878301994170105896) (lf 2080579607) (lf 2080579607)) (node (lf 12685107373) (lf 9298113868637915480104) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1062926485121548300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3408153) (lf 127550328455204) (lf 3408153) (lf 3408153))) (node (node (lf 104464343359642) (lf 927840490224205876) (lf 104464343359642) (lf 104464343359642)) (node (lf 1468229558850879559) (lf 135247849332758) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1117024664621220008) (lf 78070828908558) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211591) (lf 108857154650150) (lf 3211591) (lf 3211591))) (node (node (lf 11142112670088899641358) (lf 954876381639639118) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130306155323595) (lf 7231790284410349322248) (lf 130306155323595) (lf 130306155323595)) (node (lf 13724918087124272185396) (lf 1125981278890770452) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3449251) (lf 1107996566926999602) (lf 3449251) (lf 3449251)))) (node (node (node (lf 113261375897743) (lf 774708756574732316) (lf 113261375897743) (lf 113261375897743)) (node (lf 8120639543) (lf 7896161310237346398232) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 639588115316588556) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975724) (lf 1108015258624950294) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 119309428007061) (lf 1134999476013858856) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9224434963340837355532) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 5503336484) (lf 3522847) (lf 3522847))) (node (node (lf 56628003282983) (lf 954863187500105782) (lf 56628003282983) (lf 56628003282983)) (node (lf 99135754527527676485877768) (lf 5503336481) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057627309) (lf 1125977980356149262) (lf 132507057627309) (lf 132507057627309)) (node (lf 3457359) (lf 1108019656671526950) (lf 3457359) (lf 3457359))) (node (node (lf 11879702697) (lf 1144030864524427348) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 1044909887320145928) (lf 43435743043599) (lf 43435743043599)) (node (lf 65428660084791) (lf 9076897043945958047764) (lf 65428660084791) (lf 65428660084791)) (node (lf 3408255) (lf 1126035154961088562) (lf 3408255) (lf 3408255)))) (node (node (node (lf 6493974569610265067656) (lf 1134996726765027356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622809) (lf 7896107269240841109532) (lf 16711622809) (lf 16711622809)) (node (lf 16510542022) (lf 1107962482066112524) (lf 16510542022) (lf 16510542022)) (node (lf 1056893) (lf 1125984577425555482) (lf 1056893) (lf 1056893))) (node (node (lf 120407194837147) (lf 963877534184423468) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 9298239990318203011150) (lf 516145) (lf 516145)) (node (lf 778273) (lf 1107963581577740302) (lf 778273) (lf 778273)) (node (lf 3195179) (lf 111056177938468) (lf 3195179) (lf 3195179))) (node (node (lf 89464347826477860678565896) (lf 963877535123947578) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 5460866824533992112136) (lf 128107132035209) (lf 128107132035209)) (node (lf 13577380161132188991536) (lf 9002704743684521541652) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3440993) (lf 1062958370958917674) (lf 3440993) (lf 3440993))) (node (node (lf 63225878470707) (lf 1135039058432458864) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436465229) (lf 1098953083654012936) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393833) (lf 135247849357334) (lf 66528440393833) (lf 66528440393833)) (node (lf 837759150552727568) (lf 1044943972181098566) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 40133852274697) (lf 927831143100301328) (lf 9076861042636729712710) (lf 40133852274697)) (node (lf 31339638579237) (lf 5756068777307456864272) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965261) (lf 891787497707978760) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554777) (lf 111055640772630) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 188437) (lf 810737553727979550) (lf 188437) (lf 188437)) (node (lf 34638576115755) (lf 8855364982673246896156) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401625) (lf 9224065668171392303116) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 84667898609690) (lf 2105593) (lf 2105593))) (node (node (lf 119859250954395) (lf 1135001675037114412) (lf 119859250954395) (lf 119859250954395)) (node (lf 1056825) (lf 666607520298729480) (lf 1056825) (lf 1056825)) (node (lf 942187) (lf 693632411296284686) (lf 942187) (lf 942187)) (node (lf 3457327) (lf 127550328815652) (lf 3457327) (lf 3457327))) (node (node (lf 127555161366664) (lf 1135009371618508858) (lf 127555161366664) (lf 127555161366664)) (node (lf 8560262142083443753096) (lf 630578717978099720) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175177937) (lf 891794094777729044) (lf 16175177937) (lf 16175177937)) (node (lf 3162467) (lf 1126010965704917034) (lf 3162467) (lf 3162467)))) (node (node (node (lf 42334217707533) (lf 878296495538143256) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366442524820) (lf 7822203192758487072784) (lf 103366442524820) (lf 103366442524820)) (node (lf 50033618231379) (lf 891787497708077064) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 111055640870934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 46731190542357) (lf 1116982328389730334) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 8855337962174994251806) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1107962482066243596) (lf 16711884953) (lf 16711884953)) (node (lf 3326221) (lf 891797394118197274) (lf 3326221) (lf 3326221))) (node (node (lf 846764701413179532) (lf 1116988376039227438) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1613893) (lf 1107966880112713748) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 1044913185855160334) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 5503336486) (lf 3440961) (lf 3440961))) (node (node (lf 130304007577741) (lf 927853684363739212) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 8559928836122088685576) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896947) (lf 1062930883167993876) (lf 7986896947) (lf 7986896947)) (node (lf 3482023) (lf 1126007667169984562) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43433863667727) (lf 963859940656201752) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855638) (lf 7822203197156533583896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 8707773004689676255240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732084829) (lf 1107994367903711254) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691241495) (lf 918826693899681832) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 16779010202) (lf 8707745985290935238668) (lf 16779010202) (lf 16779010202)) (node (lf 3375389) (lf 107756703268900) (lf 3375389) (lf 3375389))) (node (node (lf 270353) (lf 981883685752750132) (lf 270353) (lf 270353)) (node (lf 117661167575234) (lf 135247849357345) (lf 117661167575234) (lf 117661167575234)) (node (lf 7181262891) (lf 1125977980355887118) (lf 7181262891) (lf 7181262891)) (node (lf 3457353) (lf 1062960569982205990) (lf 3457353) (lf 3457353))) (node (node (lf 3288719405) (lf 1080977171206242382) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323589) (lf 9002677715489687502856) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104664330421) (lf 9002893894868871446548) (lf 139104664330421) (lf 139104664330421)) (node (lf 3219847) (lf 135247849734194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 82209907429036952849072140) (lf 837759151358033948) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9372062965723380514840) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 9002650696090946486284) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243728991) (lf 84665214205978) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 972878685320454280) (lf 819749701120606252) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325111) (lf 8855355999663247949896) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 8559955861018387841038) (lf 6376087583) (lf 6376087583)) (node (lf 3309861) (lf 137447141163044) (lf 3309861) (lf 3309861))) (node (node (lf 1384489) (lf 1080963977066709046) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 127552006717490) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371571884) (lf 693635708220522516) (lf 138554371571884) (lf 138554371571884)) (node (lf 3375445) (lf 5503336490) (lf 3375445) (lf 3375445))) (node (node (lf 16174686381) (lf 1080981571400237142) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 693629111956094984) (lf 14027448523) (lf 14027448523)) (node (lf 113038991888536552793096246) (lf 84667898478614) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 734170311808974864) (lf 909834882371895364) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 1188989886728962057) (lf 963877532305375248) (lf 9076843030437243453514) (lf 1188989886728962057)) (node (lf 29140480991253) (lf 7895891089861657165840) (lf 29140480991253) (lf 29140480991253)) (node (lf 7583965201) (lf 1062924286098194440) (lf 7583965201) (lf 7583965201)) (node (lf 136905775325369) (lf 135247849373718) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 221207) (lf 900809546275553310) (lf 221207) (lf 221207)) (node (lf 67623924883483) (lf 9298122869240100470812) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901705) (lf 891789696731217932) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 891797393312727066) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 837765199141748782) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 1044909887320236040) (lf 1564861) (lf 1564861)) (node (lf 7986815079) (lf 78067876003854) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 137447141425188) (lf 3391797) (lf 3391797))) (node (node (lf 1342130966965354539) (lf 927851485340483656) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1486246156383649867) (lf 8707493781512778776584) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16174948529) (lf 1098959680723779604) (lf 16174948529) (lf 16174948529)) (node (lf 3309923) (lf 1062977062656868394) (lf 3309923) (lf 3309923)))) (node (node (node (lf 95118293082253) (lf 878300893584719896) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 8855337954478412857360) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 1062924286098292744) (lf 7718232147) (lf 7718232147)) (node (lf 67627146502203) (lf 134148203626518) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 117108525703317) (lf 774711505823563816) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 7896017203845363302440) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 909804095509184524) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375377) (lf 1125984577425915930) (lf 3375377) (lf 3375377))) (node (node (lf 86441664234464075638292494) (lf 819754099167117364) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 178126521466949) (lf 107760797122582) (lf 178126521466949) (lf 178126521466949)) (node (lf 136905372803241) (lf 1044913185855193102) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 891820483057057830) (lf 3547567) (lf 3547567))) (node (node (lf 129754184654988) (lf 963882483530252364) (lf 129754184654988) (lf 129754184654988)) (node (lf 44535388872717) (lf 9224011622776840503304) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 891794094777843732) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 1062958370958917682) (lf 3277173) (lf 3277173)))) (node (node (node (lf 96217938927759) (lf 1116982327987077144) (lf 96217938927759) (lf 96217938927759)) (node (lf 16510288055) (lf 7600959361861928157208) (lf 16510288055) (lf 16510288055)) (node (lf 134704738771093) (lf 1125974681821265928) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672658288700) (lf 1126010965704917014) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 954870334661230632) (lf 1253401) (lf 1253401)) (node (lf 9298010295745849426076) (lf 9150539918246993887276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 8707773006888699510796) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 127550328487972) (lf 3490077) (lf 3490077))) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 48933166964805) (lf 108860308766758) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 7453376396575170412558) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244363) (lf 127550328815654) (lf 3244363) (lf 3244363))) (node (node (lf 3288703017) (lf 963886879429279828) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697860) (lf 74769341005832) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 138554908508340) (lf 1062930883168321556) (lf 138554908508340) (lf 138554908508340)) (node (lf 3416479) (lf 1108013059601662002) (lf 3416479) (lf 3416479)))) (node (node (node (lf 97316511015053) (lf 954852741669879836) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 7822176177757792567324) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 666609713483513868) (lf 65427317907479) (lf 65427317907479)) (node (lf 14093889002893308837950) (lf 1062934181702828058) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50029859676187) (lf 900827139401121836) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 7896161336625625464904) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 78067741671438) (lf 8523604047) (lf 8523604047)) (node (lf 3227943) (lf 1098986069003108388) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 1098986069003108385) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114456239) (lf 882786895388655636) (lf 17114456239) (lf 17114456239)) (node (lf 3539285) (lf 891820483057057834) (lf 3539285) (lf 3539285))) (node (node (lf 8855234388183685070992) (lf 1144031964036055126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448463) (lf 74769609555976) (lf 14027448463) (lf 14027448463)) (node (lf 136905775308983) (lf 2818867222) (lf 136905775308983) (lf 136905775308983)) (node (lf 756694357259911184) (lf 8707908145663846449220) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 92369178460297) (lf 1134996725959720976) (lf 1108013059601662034) (lf 92369178460297)) (node (lf 64325524299813) (lf 7379409277394614468624) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448465) (lf 74770146476040) (lf 14027448465) (lf 14027448465)) (node (lf 136904835801273) (lf 111055640805398) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 679963) (lf 927831144039825438) (lf 679963) (lf 679963)) (node (lf 94905178124558541550600218) (lf 6715425577628246376478) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 1098955282677268492) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 1098962979258777626) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736230924) (lf 954858789453594670) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 76974471397388) (lf 1548473) (lf 1548473)) (node (lf 7986798631) (lf 891790796242845710) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 1126029657402867748) (lf 3424567) (lf 3424567))) (node (node (lf 26941055131661) (lf 963880284506996808) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263389532354) (lf 639585916293333000) (lf 113263389532354) (lf 113263389532354)) (node (lf 132506789224625) (lf 81369363693588) (lf 132506789224625) (lf 132506789224625)) (node (lf 3309929) (lf 1108019656671526954) (lf 3309929) (lf 3309929)))) (node (node (node (lf 94568470151309) (lf 878304192119652376) (lf 94568470151309) (lf 94568470151309)) (node (lf 34638307680279) (lf 7822122132363240767512) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995625029) (lf 882780299258789896) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067032763) (lf 909834881834975254) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 116558702772373) (lf 810740302842593320) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107757) (lf 9298059825442386935848) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 891789696731332620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490065) (lf 107756703236132) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031887) (lf 900827139937992756) (lf 105014032031887) (lf 105014032031887)) (node (lf 116561924366530) (lf 8657715222) (lf 116561924366530) (lf 116561924366530)) (node (lf 136355549880488) (lf 882783596854001678) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293509) (lf 1098986069003108390) (lf 3293509) (lf 3293509))) (node (node (lf 26941189349391) (lf 1135019267223158860) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 666607514191822856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727329169461) (lf 1062930883168059412) (lf 68727329169461) (lf 68727329169461)) (node (lf 3375481) (lf 111056177938482) (lf 3375481) (lf 3375481)))) (node (node (node (lf 95668115996815) (lf 734173611149213724) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825655861) (lf 9298059816646293913624) (lf 3825655861) (lf 3825655861)) (node (lf 134154915848340) (lf 9076861008551869251592) (lf 134154915848340) (lf 134154915848340)) (node (lf 139105067245757) (lf 135247849734166) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107194376) (lf 981891932425502760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 7600959373956556062766) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 9076842996352382992396) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 137447141097508) (lf 3440927) (lf 3440927))) (node (node (lf 160532187643941) (lf 900827140072210486) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535120437257) (lf 127550328455201) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845393964) (lf 8707773007988211138574) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457357) (lf 1062977062656868390) (lf 3457357) (lf 3457357))) (node (node (lf 7583703081) (lf 1080980469741125716) (lf 7583703081) (lf 7583703081)) (node (lf 1062963875027648652) (lf 891787497707847688) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69827109511223) (lf 9003056024455457079316) (lf 69827109511223) (lf 69827109511223)) (node (lf 3539325) (lf 1126029657402867762) (lf 3539325) (lf 3539325)))) (node (node (node (lf 97316510998665) (lf 981891931620196380) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622837) (lf 8043591149838238384156) (lf 16711622837) (lf 16711622837)) (node (lf 14497276102) (lf 9076464693983683182604) (lf 14497276102) (lf 14497276102)) (node (lf 17114783935) (lf 909811792090546202) (lf 17114783935) (lf 17114783935))) (node (node (lf 50031738740763) (lf 954857689941966892) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 9298239987019668127816) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 891790796242731022) (lf 778329) (lf 778329)) (node (lf 3424553) (lf 1062958370958917668) (lf 3424553) (lf 3424553))) (node (node (lf 57727112224777) (lf 927843788759089210) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 134148203888673) (lf 128107668906181) (lf 128107668906181)) (node (lf 17047339182) (lf 1107966880112623636) (lf 17047339182) (lf 17047339182)) (node (lf 3318163) (lf 1126007667169984554) (lf 3318163) (lf 3318163))) (node (node (lf 3959857203) (lf 1135026963804553306) (lf 3959857203) (lf 3959857203)) (node (lf 13893165199) (lf 909801896485879816) (lf 13893165199) (lf 13893165199)) (node (lf 136356019486902) (lf 127550328438806) (lf 136356019486902) (lf 136356019486902)) (node (lf 878297594512916496) (lf 909835981883523142) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 900812294652559497) (lf 878288798956634136) (lf 1126035154961088594) (lf 900812294652559497)) (node (lf 93091568025198314593337364) (lf 7895963147455695224848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948553) (lf 74772293959688) (lf 16174948553) (lf 16174948553)) (node (lf 9445854497302006923448) (lf 135247849406486) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5704458261) (lf 963877533244899358) (lf 5704458261) (lf 5704458261)) (node (lf 137451705696443) (lf 7379517371482252951582) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711885013) (lf 882782497342275596) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 882790194863439898) (lf 3293449) (lf 3293449))) (node (node (lf 103914386137229) (lf 981880387217866798) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445588753034933305504) (lf 81372517908500) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66527500754985) (lf 1107963581577854990) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 3355787302) (lf 3522875) (lf 3522875))) (node (node (lf 59926403964965) (lf 1117002669690388552) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388921925) (lf 7231763262812585050120) (lf 44535388921925) (lf 44535388921925)) (node (lf 7852679251) (lf 1125981278890672148) (lf 7852679251) (lf 7852679251)) (node (lf 3375473) (lf 1044942872669356082) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1171471) (lf 918841536568459288) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 7600815246673852039192) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327403610181) (lf 8707754990291166740488) (lf 64327403610181) (lf 64327403610181)) (node (lf 138555311210682) (lf 1107993268392067094) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 5838675991) (lf 837761900606865448) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 8855401018067335692328) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357895706) (lf 1098955282677383180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3424537) (lf 129749620146212) (lf 3424537) (lf 3424537))) (node (node (lf 104464343359630) (lf 954862087988478004) (lf 104464343359630) (lf 104464343359630)) (node (lf 1468229559387750471) (lf 88521021112346) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7315742795) (lf 1044913185855258638) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 1044943972181000230) (lf 3260743) (lf 3260743))) (node (node (lf 11879702671) (lf 954876383787122766) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082829) (lf 7305577260705321746440) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724936101522781667380) (lf 7305793440084505690132) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3473785) (lf 1126010965704917042) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1187857) (lf 783715955829489692) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 8855392002071987912728) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587207) (lf 639588115450806284) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606975676) (lf 1126029657402867734) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 119309428007049) (lf 1144006675268616232) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523341879) (lf 7896026217641687826484) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 666610811652964366) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 127550328553508) (lf 3178789) (lf 3178789))) (node (node (lf 56628540153895) (lf 954870335600754742) (lf 56628540153895) (lf 56628540153895)) (node (lf 99135754527527676485861384) (lf 10805198898) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127393965) (lf 8707908115977032499214) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490127) (lf 1126035154961088550) (lf 3490127) (lf 3490127))) (node (node (lf 11879702673) (lf 1144030866671910996) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 1062924286098063368) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826975162455) (lf 9224470996535902896148) (lf 69826975162455) (lf 69826975162455)) (node (lf 3441023) (lf 7453376426261984362564) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7674566190327676371080) (lf 1144003926019784732) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9150418326558640242840) (lf 8855337961075482624028) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 693631310845132812) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 84665751126042) (lf 1056889) (lf 1056889))) (node (node (lf 120409073885339) (lf 981879287706239020) (lf 120409073885339) (lf 120409073885339)) (node (lf 499769) (lf 8855401042256591503444) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 1125977980355657742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 1044946171204288548) (lf 3244331) (lf 3244331))) (node (node (lf 128104984289417) (lf 981886984287633466) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 630578716099051528) (lf 128107668906121) (lf 128107668906121)) (node (lf 13577380161132188794928) (lf 81366410887188) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3473761) (lf 1098987168514752554) (lf 3473761) (lf 3473761))) (node (node (lf 7717969971) (lf 1144046257687216240) (lf 7717969971) (lf 7717969971)) (node (lf 5436465225) (lf 1107960283042971656) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 137447141048342) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 900809545336029200) (lf 1107994367903809606) (lf 900809545336029200) (lf 900809545336029200)))))))
set_option maxRecDepth 524288 in
private def p38036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41441c947318e761f143985173a1ea0cf28b8d0f3065545be21c832c82a708440a9516d845e11748ae5081a1020592356c7770d59457628c915c8bcf17f42f3516b82e6058a3dac79d0f6945a68189072a2cf0d0439e86fca2cb067c0c7516382b241ae284906b0dbd40e681c8164a2c3437c197478d8f1a1422830d06102c5457e1ec8392a2bb41b40b2515ba0c205923c8c7910a1145663c48508a10f11741a04ae98a8e421a573c35106552b365748acd0a9a2b9a3a4c143014e099406b46c581ae0d743a486c48b07001c0e880232221140e34081d70a4a160a093c503058a049a8abc1e50101455606c80b8870b108c0f6808287070e0c2808384a2a70b3433050bb882242ea8a8c4190a0916063408580a29f1084040514d839a15fa8a5c5c70cbd452634282770b8618728a3c14b024d451615c8650a2871b4c35d514184de44ca89fc4970826141289ec52d0a5e006a3e8c329080a0ee23bcc4ff0ef204d236ec131097a1f4436e513b890e030c069513982860ad40118116a26f19f426b85b70ca544d610882191b5d1ad6134849309fe1ad4069513389360392898c5190dea058a897c6890d0e0d9429a417d84ce05f235cc6b90e931cbc3a4512d814e13643d8512b8f521ade3c186b6a25307642078066a24f0514134849301a6442c301512589be0ae4329811322471f54367c7830d9d1a6634c86dca243148c133911fa0ee160a88ec28f031d44660a19118a237122c0a18269014e446606b86c902251cc6398832ea22f0ae426f864f21d617fa3d8c1450f61445618680d50e4e1afe3de86bea2271c9c18650d5a1aa0c32888c14501ae01ac3b6c6bf0f7a1aca34bc6970ed91c563ed8714a21f42d408a510d84d217fc06b910b8f821b0e3c186c2a1df16cc87747798da61de2884c06d07f11ad635f87bd0ef91a5634a86b48fa31a643ba46d38fb61b4a3b5c7d10ed50cde19083368f63035c36481168e231f1c3d8431d8e22087a18ac31d062a092a883c5350309441602f800ca20702cc2e45101a1c60caa87fc37b066543f619790e3a1c6055a81dd03b0a1143ee11a9078a05b1424816838ea1f30cac87181548d931b243e786bc8f4b1a543d250f78f7e1d1e3d387468df31a6437c50f5865a43ce823873aa1e307642078582a1df0acc32950ed8572137c301865321d71ee43e6c7cf0f9943a6818818ea1cf0cbc39c86e902b143963818162a1c71b9c39bc7770e6d25be341896d12de1432388c7110fa31ef43e850e18d321b1286fc5090e6241ae3e2878694470e9c0ce806114451a6e00686eb0f8a1a6a37ac6f520d60cfa86ec6830a09436e0f18182a1b3121433f825d05b6176486bc30d0c024356349872686930c8c1a450d3a16a045a857c4ff215e1122868c67b099a18b4866c4ff219a19aa867c4ff20fa43368518778a197052c28250bd84c619fc85e47d98fb21f6c3e550bd854e18b485e50c982960afc173831ea18f0bbc12550c58636430e18881c2a183127422b4ad78642104c56b8505072a127419b45998d12107c2cc4c9d847e091464e433186620f4285fc6890b3142ee1ca83f88e4b1c94186502f8a1240bc0c64ad7882642ec2824aa1872a0f4a549caa1008a010c5494aa19542010456b433586420cd285ec66b214f429c18650bb86c60fe285cc323000142de11d8d9c94cf19ec33f8a66958b1a643c247bb8cf619fc56246938d261eea85ac4ff0d921f3c3bd50b1899a42c2848d091021d42c627090b084370b4c10d50b3829600d409250b18902109c27f8445215f1dec3b4c7cf0ed11e0634b878109fd42b677d84691e1942ae12b85e121530c3483e90a78e46428e3ed87d89e1f0e542624f059e1e12dc782421b854e095c0f8830d2146086a387c7cf0e1d429618690a38e1e1f3c39250a18946187a84fc28d1ec142760f1909b858606aa84cc7bd0e21425e1618228a12b0b0c0f1831e81c305340704139829204e2849c41906620e1a848c6cf061a1a5c395508f8cea15da846c2e70539422605a90890175422e13c908989424212843c38f20af415c0c740e7829a12940735085829a039a841c14905d604e282fc50920be0582840c04d0d571bbc3d986aa87370c941cd507f8ce217e238cc7db0e3119be33d84ef0cdd41f633d866ea0f71f3c36450798d02160483bc30d0f4a1e9c39445538cfa1a042a947c98f661f2283ac4ff0ee21f6c3bc50698f3e1d663ed87588f331f143cc5039a0d20cf23a0c7770e811a363469038a0e706ec0c8507182ae1c0e82e86ea8d231a44381506f8d221bd2836c6f5068241ae34887428d531f1c35450698e821ddc379505ba0b614223a7c7b30e9d1ba634886e8a0cf0c941e18336a0cb0564831d05d0df51d963bb87648ec71e743b150618a12417e37687c70f1141763e286de8d1f1a3c1c8502da05a1d3a82dc78f20b31d441c95049a0920caa82bc7010ea31ddc3a8468f8ea21424347878ea0ab0e4c829c34120a31cf43a6504f874a41361c8904b865e41263a590478f8a1cc2822c06d00b51a2e37e868b0dda0582821c24502c541061d2832ea07f40ac0c8503d8a120d0481dc7890e7b1f1c39e50398dfe063a81bc509205e064281ac7b30dfd40ce3c58508a0631424817c6ff205b1ecc3c5502b8dfa40a63e386ec967302640488b38a04f102c0eb85250b01) (ReplayFast.packedGroup 6 0x45028cad12f22b21cf41a5833f232944be28a9194a2430e948164b498cca17a42f2825d05aa188c0ac8155054e07c40e48465852a2d242324b4b866a1254282414ba35a052c3764b3f89321872574c75112df44841c744658e361c920a5c465068a0f640cf814b12de2ba41d2846092df067c0a5862308c2067c1d2914f071e412437187350e9605640aa832f0f320a9c21c84370aaa155c2f1cb650c9e1f343d04465833e052c1a5904908c30264790414b86ca44bc1a28347012e0f641f58335066612541ce850515d2052c0a48b3f0502040a18ad1ad08ce11842328315232a11741a3834906960d941ec850920662ce44b787370ea240d43c7905d033e0e4c1c7915b031e06342a9815902aa12b41d08b4b054e0b540e4825f0e590c562358467235a178c2ef8315232b02647915049874a0cac8a7873492df412475b43158dda11741a483d9232a067c22e8347031e0c5470182891bc10c560cf818f05020db41b483230a1a25bc18a90cb235e14128d8c641020e052c86e496f92de25b486590dd235f052408151ad8a92188c36f9126a35740cc0dd9035031946a60b6905ea34f0e948d2c32f08520e423c4c78909560e428d1c1bb03194686896866c8f13063c2ab82810f1146768cd919ca3270d241ec9192a0a70f74829838ea33f1e942c0519b8532466a8cec6410c7e19d432b831ea3370a6c18f5199894e02e28cbc2cd228d1ee63dc87cd0c9d46563808751232710b41c95191833e46228c7c09922f14636233846b1be5462e1ec85e90cca15da8c4c17702a9461e04c915f812638aa8adc3a5065e109c1c851578d4a1c028a9c34506960caa8a7d0350e9e1e3c3c3c18d071e15540d98786a29b0b2c331514b892a11e28a2c34b07b20d12831d06302a945060c68555036615e42ba513b84ea0c7a824c3a520920e3a89bc7350f1e155a899c3210a19449e04c9126a25b1e043f151278126380a892c1a3075a155a890c39d0665446e08c8106a22f1904886c5770956457a877c3dd068143b608c80baa1a715fc868c7a50ef942ae16f90aa8d8b124436246dd82821b7285ec1d7224142560a190d2a123050c848503985b243423edc2d92179160e20685828fa319f488b46b5828a1ad23e7c67d21d91f1e33f910c8f8b09b486347bd891a44b23d9c4d922351ebe0a191248f4f146481c4749891a1d223cec68122991e6e33f91268f2b051489d478389aa1f423bbc67d22891d7e33f90ee8e5f09cc84a46038cfe180a300c67f0c0104560a181148227050c089410f8286043a088c1430221045e0a181168cd719ec335466d8cf619b2334c67b0cd1018e0a3806280cb051c03245ff8cfe17fa326c67d0c9901ae0a3806a80cf051c033457d8d0215f22bdc6810af5035e0a280d681a7051406940d5828a0352327c67d0c9d194e33e86528c9719f432546518cfa19422bfc6810afd1c7e397871e8da31cbc36847218f061d7a36dc7830db51c2e390870a8d4f1c8435346a18e421a82352c7770d491a7e3bb869e8ebb1e9c3ae47578f4e1d5a383c7a70e0d1d163de87448e2f1ef438b47738f9e1dca3aac7cf0ea91c6e3e7871a8ee31f6c3b847938f3a1eba3c7c7b30f351a8e3d986a28f0b1f1c3ca469d8f8e1a723bfc7c50f2514263c7850889ff1e1427f477d8efe13fa3bdc77d09fd1cae3bd84fe861b1cac18647298e520c32344c6890d0615c2097c141025d04c60a0813082670504099412d828204b2034c14700d104d60a081348a07102c28150a18a320592342c68522951a1e34390a0a2531a148a950ff829e455a878c14f229d05360a69132a1670acc89b502f828e44a2813c68121e13c1e13990da866310641984085829e021203fc14f00fd01f60a7807c8107053c04141238296048a199c321066502060a780808243052c0904125829604921cbc325072d04fe0a4813e827b052409e4ebb8a8e0e425b2c681204d0d1e1918346868b0c8c1a240e9829a03a2071c14d01c503960a680e487330c941cc46638d0a198a310c6870c41187e343861e8c3b1a1c30e461b8d0e186a30cc6870c3104ee0a4813a8cf31a0c33c46618d0a198232fc6850cbd1976342865c870b053c1c24ac5864243fa3c5c14d22811c9e16490b28def05ec18687270f7a1bda3c4c6430c7d1e1e2bc83d90ae91cb618684ff158a1cb237fcebb0ddb026475a46df9e0e1b7c7e58ee102de145c28487890f8e1bb40b182451c591b7e28b86df1f823b740b7819f16c51b7e28b86df0dfe067c81746ff8a2e2d0c5a285090f161ecc37f818d032206640d08787048608cc8c347878a2e456a36fc51722f2067c28487890f161e1c3e387b30f8a1bb437f86df031e2d945b3c15b02a92d960cf81b9036a45f40b18b6516ce05ac0ac82a7230f025c391c30d052a1c643915179812637c2809c72306193c1e28b823d1e0e02648bc9012a2f70c34397872c9e0f3c1c04c917aa30b0fdc1a4518380da00ea783c517230202647835181833e14243c587870f661f1437f86df22ff063c0fb8158a2fb05bc0b1517b847a145c8bcc5090f1202443e386ed02c605bc6fa5177a2ee45e47ee85ad203d45e62d485ab1f8d41562a1851508ce12d482a51778b4a169c2d18fc8a2eb0e9419547058fb61c12835c73d0dc12d8e835815496731e1c2844b2d96722d8c0498b2ca0a3)) (q (ReplayFast.packedGroup 6 0x5b489851d187860e5a8e7c00722214736172866ca21f050c15a8029221d472e3f1907ca39308f48ae51c782de05828e2c21902ad1b7e2a386dea387151c81b46df8dbe0e3a8e0c39d0655179e2cd85e6a37f167c21c8432a0c7418c0c751bd8f9a1caa8ddd027225640ba86fd0df0659416682c8700a3630e5426151af8c4a1f428c9d0e502a9462e8ac87850a551f863d287e0a3030d4487c517f878a0e5a5b1c19d16c545d61a89171a2e20cf28a9c1470efa1dec34a86bf00d20c1406b514f8242049416280b8a28b0afc092512585ea04e288bc34b0a714346137824ca0eb077c04250698f9a1c92824c2eb05393d3e1228cf4998b0aec14e4c37a17e0c643314b558586076c18f47218e420c325a9c6970c792d461f190690b012d3e20d90be969b10e46cd4b4b875a0e9464f4b4189420392378c7b50de125be85f85748f3341d425e47898af214a23c3c3dd071d1dd61a98bea8ea7119c19f471f882a0d12388d0a70cd91bfe2ba86fb83da016a37bc1a300551b7e8c587528dbb0fac1b04697858e198a346c2710c39179634b803886d30fac1b2c36906890d5e1a5816721f10c567d5825381223902127c68d0dc5052e1298311049d03e61b28357062a03e40a58ef30a2e1424890873722b217941228df48bcb179419d91748d4712ac1ce8eba8bcb40a428b85e521411a5e16481ac86cb03e40a58ee901f20d5c18a814b1de60d9428b90330e9e45641a590290a2e0ccc76e839d047a0e3c850833b0bcb06cc5a043658a2e14243a0814b067e11c46fa431586ae0d9428b83a506290d9607c836506ad178e27386dc86cb052c77485170a92188c819874f0bc60e3c1ec834506ca1b7a2f1c39d235e152431186de86af03e437f4315a24214241ec873722a503e60a58623033e0c541d285e30a2a145c28780f9169e2d348a790490dc61cd40ac8155065e12241ab87010df61d443cc838f072215541ff84e3099a43445b243578912097c1d2819f031e063415382d5232607243a586f7071e0e441ab84e3099a1cb207cc623033e0e942f286e70dc61cdc3a890350f1e0cac197838f0722063c0c6855507fe138c26681cd0b021e7c3b880f9097917960cf83a502b205542f287010df61cdc3a8879906560cbc1c885570aaa122405184cd0b6e2d9422386970f5117960cf818d031e0e945a8919320921d2c2f245e3874a40cc2848b390e9e1e3c39b905d0722155c2aa832b065e05640aa84cd056616dc2f145e5a28a0e3a1d0c23d17a50d0e70480911e4d0c560a5831507420d0a2a9c5390a6a09ec30e43a18a36067c38f90330a122ce435190350e9e1e3c3a0905d031e06342a981b305aa1c443ba8f3316d63f848a081b50f0e30dc2f283a90742331482283d907260d0419e848309c20d7c3a3877c8e231c7c59c905d0e211c7e28a85171e791c460cf87110a2e450481990350e9e1e3c3c3839d158a46046154711833e3cf47938515206640d48bf45e5833e0eb4016802b224a05541c7855502860ae4201816f02d641e21b3c5150a1e3cfa1a1c14b0a92188c1a186df1e650d0e0a585490c461b7c8dd9033206a2ce482e878f0e9e2d4c5aa896f0f120e74199837506f2141218ac3150e3e052c1a185e5206a0d9c81945e5833e063c0c6828103660d9c819915916721d3c3c7871120ba445c3c38665073a17942fd8b4b22823d3c1a291918ad214d27a7c36506e230da5a5d1af1e650d9e28b8f3316a62d541b2834507d62d2a1a1c31506860d140a585490c4646ec59c905d0dbe3ccc1b3896f9e9e4644605434382960d0c81a91bb20650d0e1fb834307b225ba6a4c245047a33d24b7c19f031a052c3ba91bb20661d3c4b74315833e052c1a491b1062a35228d8c3470692052c8dd90330e9e067c81a818d031e0fdc1ec83930956104c0a585490eea0d8c14086230dbe3c9c8d882891cf11c7e0cf814b08ba1c7c18a83491a93352481a90330a2e3cca6a4c18d07ee1dd679981bb1a911c7e22e814b237640cc3a7871f071e0f641a4471f8752067c0a5845d237640cc81a818f031a0b5459c905d0e9e188c1a483d90726138407c8159097a0a9c0fb87750e3e0a528ddc5170a1e3d3a8d2d0330a121d3c39b91a480df01bc01b51b98446173289dc1192236041405b80bb05320a6c0a4913aa36f024c711437b86f60cd28dac0931c4946ce04991aca35f0d9419951ad813238928cac2a70e59464e16a905d208e1e640ac815506561554153825f0392102c83c518b8d2206328adc2690e590d861b08344a28305b40aa4789833e1e22897c0991c051a0e36d830c829746b40a58683231d2d9e11e8df096831cf4388918b06812cc634987de8d1306ec0b24233848608cc39646838a2e067c8ac850920662ce438887370ea240d43c7905d031e063414086830366145c34491168ddb023463846898cca2d9c2f4468388ba119c235915b0d0638d422e91928d07067c3c3839d06660c540cf818f06ee0dcc34186890dd92ba63ae877c8ddb0c5459885048d070a041ec8393095612dc320868306e60ddc8d88b410a090c561b283468297052c18a8ae90dd92d2681d833e95d3067c574912f22b240cc59c873d0e2240d43c7905d012e063c0c68553036645041ec8b490aed450689083411e5d2ba68ca819f225e142481990350f1e2ba419983d9073a) (q (ReplayFast.packedGroup 6 0x29da53aca7515c203bc54c530d857e048a917c13f245d4c2e93d831e95bf140422d4a9b8ce218ea54bc2f50aed292e19d8cf694932b7c54b80c3149128e651c8a9b0182292a51cc0cd018a28e2984c039059200ea983c2f5027d4c160ef808299cb3394674820f1a854c0e20b8574a6031a643e152ff8352069c1514ce58422086467252fd9a76151c69452fb811a339297cc09119f54bde33885f4a5070fc49418396a5e7114c25080b48bcf05bc2f34cf1a5e633c297ac49f0c314bce0488d208de3151c1c945e78a2e09140b186f10bcd4bc61a892e2961f0f9c1df839686e30dc41a3442988521a3a3c9c469161d1b963c986e4a5df0e948b052ed8516063a975c16f06a2438a832c19f20ca4592974c60b0be534ce1088d32a5cf024c67a52e5813233d28adc14522b51a0e0a28682a15719ec85552bd891a4af288ac1452229447e0a3911ea1a7051c86950d7828a435a936c14724d92c3e2888b0ea19b0504866510f89ba443a890c53f22411b160a286c4a17b19fc85e503989ca40e23edc4e50fb54b1e16992c68493096412452bf828e4afa948c3ff2521495e0a39256a4470a9c91140f98a7e03e22c1c4910b051ad633f86b48f8f05143e352cf88224b3a958c1d92561486e26e921aa44b09849125221856e4882915c53f2455471e28991c68bcf143c2f347538a2a1d4a3d7c67d0f5d4b0624992c0a4d3137c934418988a20cd20c3c1890636061a929c49324a50e3e2a3838ea5c7146419f43678a2e0d9a3bbc4df0eed4b86178813ca51b0b24946528b893e4a2a96fc2f90cf14b7617c813ea41709f4905468d89321a32908c4232421483e13e920ea48b0bb492252db864a143296cc35906594b5e13c80e4a5ab105c04052d385961982968c5850a6d4b3e2098332a59b0c4c18d824aa563103c033912b25614b2e24785210c014b260ed81c2a58f0a9c12b8728a58b0774961c2ef03851c5618d8319044d09261718487018a17840ad80d504921c5435d52c184d2180295fc2a903a245ea95ec0a72577035c22487690d794456249826922294ae620792b0a56f137c329511f83b2103c88f4a7781da29da95ac6710c814ace2c28572a3971b6c8e552b183b215fa957d1230229434e0ec840f21a5456e249915aa55b0f141cc52ab8d9a01aa954c4d10c5212fa936c26524d94a9e3028534a54b181429b52a3896a1a3a950c2610f7946060b79180a53f06ec36f50d784d2124c86b51cd89e647323dcc7b90c0549b600281d524da035a94ec02100d54a6e8098715048d4a6634a87288d07030412d868302694a5e28c8162a52b2d5c6c7843b1ddd2d5e21c843d1b092cce0ce815496532ccc04c809316512cce599809116b92c3e1a88b4881d309d405884a101d12c265ab8b0f02de2c225abc16d02ee2d5a949c0fd02494a4624184e909fd4a3e00e8082a51b00d48a3528b84ee1714310528983ca0212943c4a108a5112e225831ea50b0f041cc51658a824592941c349227e0d12940c34708260d228fdc50723f549fe1618226a4fb0b2c0ed81aaa4f70e64208839aa313195431f452986b205dc8c485290f0a1b8293cc1af11e149de2e482770b9d49d61b18334829f19c42b84149829e05241f98058a4e71c0c0aa50f986a605b487c52718c0a172a82bcebb0a8e415a937c0d324db1afc889526b89e60b9409952698572193a933c6050a7549961a991e283630dc41a241af835e0c640d85263803a005c24b8421063d49860ec840f0b01497e3b68068a4bb125c23a525b80820b8409a525986460c9420983f8a4af102426a877aa4ab0e7c1d1877aa4a709a42ff5251893a12541a34685858e1a12927c3f3072d1c7e2cc871f217d493632a863ca4970fd41cb524985f204e2923c5b31c5d491631c8678a4870bcc33c52418ae215dc91fc1e1217d48f61d3832a9f5b09bc1254f9f9f5a0d4c7cf523b858a00f291cc01101d148de2fa85f909321882350c6a10e7144fe24b913ea46b0bc409f523385d604fa918c1e3057a0a8a917c29f02051e5e28883510a520cf43a08796a45b19c42f9522b874a0e3a914c2eb020204f2346c5ef0d1948762a6921ca44f126430f5225814a121c069522385a6095c392522189be00a42a881152246194290fc2630b6617fa90ec1d30afd486e0128110a4330bcc2f88678a42f15040c6521587820e5a909c2cb0abe1982908c1ed0109483e25380e4a41b047c05a51578d92034a37bc1a30dee455c0c6520b894e1882904c3770a75481e2c285350b86158a902c5852402480e17b8570a40316142ba51ff807a00e40f28082a3fb02ec05b8275210946762c2856496ab38a421c8e22965b2cb45aa513b965a44ea8cdcb2d23394546596919aa27f2cb48a850cb965a44fa56bcb2d15ad432659690ca8e5f2cb43974505965a432218fcb2d0a090a8e596831e85430a2c1478d78845b0a8418782a2845708b418b822aa3f7093c0ac50e3a1c60cb28fcc3d9067947de46e88d90a9a22ba866c4f305ca43328fac04300821b7a8f9c63b020218f28f8c06d003147be08a902f0d9b1a5436651ed84d2124c30091eb8b0247a63d287bea3cf0a3c0c851e58b0244ac03451e388e2091489851e18a3205828efc5a30a1147760cf83a521f1476e2fa84788d731ae41ae51d9874e40b28ebc6930ef5475608c803ca3a7) (ReplayFast.packedGroup 6 0x76485451458bee19e287fc275015a0392875c6350cf1400631a92de9ff7095c0f8821e8fb313ac313866b0fb2193a7fbc33308a93a9e057814c8d73123c00485270d7201a2752cea71d4a3fec7fb4ea7a1d6400425d8ea6a1d712dc25a8ea89fd30e2c267872b0ee612fa1aec33b06b93f9e19d83e28fc31f843364f5583ba005a7a6c0fb22893d1e7a2882b90563d1c000417b82f61be637c87c29e8f20940c588289057209c0c5882a9e8b20d441b80009e6f0b240d54f0583c606aa77ec2ef25b13a8e20e83d096ef07940d5425185ce094244dc89b11320002448c88f11220002446c88b111a00025bac2c9005e04925b8c2bf05392dbe01790fe96d743ac3014b25883a00c41e94b238846500a590cb2116d62c8c2218b7696432c94590843d16dd2c9621c843b16492cee5b88b3b08d22dd23bfc2c5044d1d0e16482a303c6079400b471384de4c5a295c26f2109028e0b7851306a245d43cb8ea3067a45cc203873b0e8641743bf906f02ae14ac0b18161055e09742da81f30146087c38987a50f393a8e8ba854f0f2d29a61358a68949313148c4469f8d3e1cdc007832d019e10d405c4a399472292274ec3730a711c0e0b681570e064782058c0b101c935566858d5509763572736ce6d1d3a12dc25c8fe89d3b3fb425d8fe69cdb3a8c74f84b51d3939ae77e8e731cda12d47354efd9e0a12ec25c8efc9cfb46342348efa99433d1c79883b3194139de73b8f551cf212ec7a24e779cfa12e425a8e769cfb3d3473e4b4d969a3ccc79b843d1b252d36a058b4d1b2d502e221843b1ea1502623e8479092e0d12a03c13d00ad50162ec8dfca80707b4040540185de078415153ff8b9e172425182770c3d4ff624a930aa7f7427429c53f98b920b1c11353f7936e49e42a689b2a7eb46642e653f3874e0e429f8c53b27df14d40f58182a7db0bc41264631896a150c31853eba4f643729f4c5cb0b9217dc162826b0166089a9f3c22d27cb0a7c1758104a7c7046408253e184da060a9efc27304ee14ea9eec935127a0cec4a153db866a1b9624a831e8b771b942dd4e019e3e024470053d987860cca9ebc92311c21534494537d88724df28c9c51323254f168a18132a3a70d4c8e9468385ba1a0a855c4eb21554dae9b593c4a2eb14448ba52bd89b24af2869c68121a5447e340911e8def150437b50cd8cf643328b5c51322d544762a2911ca03b16b480e51e78a8a479a9eac06d00354f4e1398182a7a3046408153cf84ea08a29e6c541261d3d0e1458f42a7970af414e53c98caa18ea8c9c16f23250fc61f88348a78f04ac44453c586d20c7a1f9c12b114505261f98148a78709ac9c652eb841e4baa9e0c6550acd4efe2c28534a22f146439e9029067a445c8f0433f86a243d419f53bd8e320a5a898c35102de44c29ddc4950bed4ee630285c8a76f12dc7c34ffb89723fea9dac6550ac14ece2108386a763161429c511782ce445a9d7c26d04994eb600e801903d206129d5c6550b9d4ea60d99200a74f11542e753a5851a3e529d1c27921093d3625b8f4ca743169c2d68f52a73f079498e45558aaa05529ced0d50bfd4e2611f9388a73708ec11f8f52a73311549274149868a05241a45341840a4d02600c28b18014e5e2998686a72b1a643f2524f8c0a17320a4c149227e493a9c9c6050be54b4e96985caa72311542e6538f851639f29c6c2f304954e2e13b9226a71337a411d8e7aa3830d2c8e0538785120a3476b53859f8e166c7e24ef984263be2827c53f209d4e0e1228dbaa1ef180487b835ca7030f2c18f537f833e06329bec4431b491dbe368876ea6f70fb418f517d8a2645f29bcc1b30ae94dde18981aca6eb06ec8e3537389820e629b8c5a501f14dbe0368038a6db0a347c0536b86da11cc1a35369898a19029b3c1ed03d6006a9b2c2eb027941461ee905121dd29de2808a76a6c71d5c3be47058e0a06f29b0d2c12216035219fc51106a20cfa9afc69325814d1e2889346a3f347e482250f38a2243ca843c3d9210d45f68be816f26871bac82e9342a6bb05bc599527382de49cc8e3535b84323f4a9a3d34716714d660f492d4a1e3005c878801ca69710ec9a55357887610e46ed5355887610e46eb535383ce42fa9a8d0e10fad31d61078c74a69f2d943d5c17b0df21eaa9a6c211041e36a29a5c4391b514d2624e84a123e14d1e8238ae6a03b16842d5901ca68b13041cd5343841e055a9a0c643261d40661078bc29f4f3f042d590189eef3ddc75182891f4d45f611d917ca67f01b400b533d80da00da99dc2ab0f794ce60b79296a66f0d445fd53359dbe05cc75a50e386a60cf22aad0e30aa94cce69e85ab1ab94cc62d485ad1a8d43f621d820f21f94b5e96b801aa65f4cac00b52d983be0a8a350cdcd188610ec0bb80d106b24b64350800ea65b0bd409e50f388760d4419690f3067f11a419f532b81c20394252801aa653125422a5327873a4582992c119016d4c8e0f381ed00754c861768576a63f131c1cd531d858606b298dc229058a02da98cc275262f126c8424a75858a0b0c53a8319058a0b0c0418036a62b125422d53138d3e1b9a988c2bb04514c3e0ac855721c71e3c371506586a6438a570c28920c92a7607f930c95330bdc2fa4a77879e00f253ac03d083a00da534c2e7054503ce53a8a7714d203cc54e4a7781ee)))) (q (q (ReplayFast.packedGroup 6 0xca495e54e190d221cc19d886ca9bf02a4052886e9b5f372404c8daea9bb1854a6b54db8c2a09ec13e801729b30074a6bc421063d535601081ab228e2094014881aa9a7014c86254d18ace4902a67ce051c1e119c704446188c23ccaa66c82102b620a26c9ceb71b26083c790533b905a4cec49954cb91ce00bc43254c98132360aa62c28709e65312a5ac26d2969531e0f5849b04f20c7c2c58184a98b0a241458131272a19aaa61c4ed09e627baa60c5b504c617faa5fc0ad044d52f60cf86dea93f52f4a4f8091297b38c4a5dc0931f8d52e611682e9285552de0ab81f922b14d0e9a181629b57308c76a8f6d1b56083c700814b1c3e08ec068892f285e20c2a5ac2f3049952ce1d3898ca963258419d8954a95f08ec70f54ad83ba070aa55c6330ac13e2e7c58f6ca9530d14a53c3eb063d3e2e04c8f8aa94b527c71854a3811635daa50c0991c61527e04c8e56a93b000c0038005126a22dc2998186a163102426d80670ca21f343584b6d884e2db4858549b882200eaa4cc55d006606baa4bc0ab0152206aa4aca0113b616d44a753f9845609d49fc54938832106c29a549181b602da9f7c187094a09e49f7548f9afe36145da8d8b06b205cc461540593b2273c421895d018a5012a46c383291252345f98bf506a2522aa46d48902e63adc1ac948b933e148c4ce548991b2236c29088c2a90f006498e81ad016a0c5c1658183102e26842e5894f11ba00245fe548593920cec4cf540385820a7a770c2131dc14e1e6c681a318d54a56a018ee69dd34a547748f0b08863622773cee7270e39ca7b8c1af057a3dc2a41d1230225520610c8c70a8ff15240d283ad24f14d2e25d934aa6fb02347e2534b851e25fa7b8c03903ca06b26d1d37d1ee210f46d14f75a6963dd26becd7d041e3a5aa3ec1e328f70af40d5547984f200f401c81e328ef00440c154758aba06ba7e6d475041e08647e654759bae08446da4b6b8152035a3afc2630ebe16cc5b5535b8596156c9abc1e7035937166e293571b9d376e6ed820f26b5376e6db82111bb536f66de82111bbd51ce1fe838b07c151c64a780ab13b551be7d1843b1f8951b615e8106a8d74b0c48f5469842224caa33c1bb27ad51962c48574a76f4edc7c654639d0a12d47435461a24649a2a2fc2bb27cd51767d083a71f753e566558cc30512321a655c28f0516320a646cc8d033e32ac1d28cae991b32341d28c909daf32f41448cb2993725d44dc86271e2e326c0d281a31dad3c5e66e8f951e2d516e4dc8893122649ac01f80410102200aa2cc60508f1515e0b787b8a8ab19c430e5453861a3fd636781129937326c0cf8cb49ee73fd47b9828b1f41337666e8cbd051632caa28c04110bd5086a108e86a89f261c4c285b112f15136437832910d5512ea2581a5033a3a22a25cc85033e3202a24c8f7005226a2a23c9a9014e20f2a22c023004a23c2a21c52518a151060d7856103ce06aaa1fc00301a950e614f8f44a73f05b445f4fe989c60ff47f44f8580724e7c01e4f019dda06747c283a71ee53bb677683a71e013e560ce8f94a86f21f42a8886aa4eb334404c8cbc998b0bac66245299aea366c11d8db88a3f494447b851f0932125c24d8473120a0d14476882502960fdc473943724c600640f48185062209cc09f915511ca173444185b5015203046ba451fa4a249d447d834709460dbc2528905030e2094457943b287e17dc47394390bb20314291851f1c7e2f8c2948dfca87f0d1c251826b287b052c12582f30be550ee0c388af104a241447b88e50b9a02e42da80a917fa363c0bb8dd6a873129441284a3120a23ec2fb88e70bb2031472d5437830e22bc293800b286b303462a823d185950ce13385230c0150c60ec8068a85f09d4070542d833a0562a15c105057e0a7aa14c2cd02452ff6a138bf117fa084c5da5427a84e30c410c8bbaa84f08441078bc698a7314c5fd821118595096199841127b5508e04c8e7ea8433abc1458e92905720ac7a2879b130920aea10882b03161e6c482542190521e6c493473ba7fa0e6401880b6871b167c877873b0e7e1cf4823876322b20cbc1c691bea83f146483691e09dfb104c20f814e931b262c4c6850c961f2c3c18f4b2b96563bf29edcb2b27b5503e595940ea8032caca0053fd96564ff29f5cb2b27d54c2e595930a8dcb2cac3724a69965629a23a1cb2b0e854dae595936aa7032cac9c0537b96564dea941cb2b25054bfe59592fe88972cac22552639656498a89fcb2b227d48c65959230965b2cac596519b9656466a8a8cb2b22a1432e59590ca95af2cac56b50dd96564372397cb2b0e5d0c7e595831e85472cac151541d87760ccaa0dc6270fa1506625a8390849f06741278b32a0cb0e9c75d4b5f814a2942555d143025928f60b681568deb428428c86f494332aac50c800714791aae5af907282c30f04199404b80961aac0b04ae588724192552c19d041e239254fcaa515ca030c54f4aa5818a030455254178a8e06325afd02b0d112cd6082829c96572cd404c809316552cd659a809116bd416682c818ca82b060c29c5413837649ca8b8c3530a3245c2506c00b141950460dd91e0a81f113418f414d84f205328ccc49f233102c625080b0a81b0cdc1c0540b83d20212a01c28f262f0a2c73452d986220c3c1135173858e197a854c4ef0cf6) (ReplayFast.packedGroup 6 0x24a818ede9d7f09ec13e8331104209dc416807d10821f9c2018653107a09c441894db0c12184c30a85c101723afc8cad51328853afe00485991071362e6bf81731b15194e13e87e704f6208413b882d04e220c4a6d86130b5e095418b831b06220e7432985c10172210ca6a8ebf104a00ec0a89147292e31aa75fc1ad26b6152432a884d053e3d140f882d3054e510c88f81772669194e3f381d5028e095418b831b10a219f415984db1b2620940d681ab0a92008432987d30fae1a548bd806705b600fc86288289b270e740c98151004e154401d856719290cc603e94db0c12184c30a85af04f609dc138827d062e0c6c6c98331117622dc46587ef08063afc0d588af055e16644638027274e170446e91950aa2329465e823d19b54e9e45b80b9119a451c24680a909aa216458990949d7f09ec19888cb00fa1fbc2018d930c2a3afc2cc88c69d7f008413d87ef04ee22dc13888bb028a536c30986150b5e095418b831b06220e7401d81ad232a170432a935b119a0a7c46c848d09aa22fc34081d91d7d46562a4839d0ac2545c46e4331a74e364c03e94db0c2618542d7827704e2095418b831b062200143fd87f9100e0cc40108599100600ec1fe81ad0a9246542e088170ac2545e15984db083e194c1c387d3064e1d5c1dc51958ff205142e788090caa4d6c24684d5053e204c3fe868103ae3afe16991948b33106418f43318ff206ac3f98151266a07c43fe829d053e4d142cc880308320cc49d583d28b331fcc1ce93c10b32204c2a78f1102e63afa9d3cd9300fa536c30486130c2a09dc13e8361017211441c3838328124a0264dc8f1193626da954c16f17ed4a761c592a886c3536c30486130c2a09ec13b827104aa0c5c1b085c1253a22ec45b88cd2a2602a45dd529da8864a74a8993a712ba02a45e1816f17694a76a21892f0ff224f4a77893f080607546098bb7091a08fc05380d510c61b048a3869525390d862e78361117622dca89809d1775544e9d3823d17922ffa9d3cbed041e2eda1b0c45528860d84a888c13180e2fb45db8c0b08ea083c233894286c30d8418f4d9380fa536c304861304f609dc1388d93066a1144a89895511862f649d394352a2205bc5f85513aa26002ca8ac0070fdd544e9d39511177602346155511a9de54445e4820f117605bc5e15511976a02345fc54ef925e22dca1a823d02de2ffa9d3cc0301162eda6c9c34500fa536c304861304f609dc1388d93274e5444a7788bb0fde001c5fa94352a26083c5e48bb6aa2730941a88c269793083c11e8bc8aa2324bc45b8bd92a13543c5fa94ff2a123032a7fc16f180a0d4460354ef97b2543c5fa820f17864cde0b78bb697eb2fd499b8bf2a74f536c309827b04ee09c44aa88c3126a2f649d3897103e2510ea7f8bf0a74f09dc49a827b1186536c3098615062e0c6c188829f274e170432a8991035a53ba6c9c07d29b61824309861504f609dc138827d04aa0c5c18d8311063e292605a809b068a16bc1fd84751b2606b40d5917f02320a7409e84c5149253aca738bcb17b2408646588c3067623425ecc00500161ffa5e5cbe517b22f449a58bca9b270d146c99443126a4f748105443868a4ecc4aa88ed132a1ffc0a880c5000a2f329d9c4910016035c35e870f204253c40a882af044140860058bf5180e05bc3624d93868a510a03ed4db0c12184c30a827b04ee09c413e831706360c446c980b9016a11442e093b3068a408418f8423083a11d42b081ad00fa510e45b88c329ea53b4a74407d868a15840d695012a2201f44ac895511ce259ca6e854f288554461a2893511ca24e49ee894b0016153c61f407d868a544431f829d23aa03ec03e5511872e0d1426291d501fa01f603e94eb29ce00fca7688ed1342223c15781cf0cfa1a0a810c0b5106220b441083451072543c81081f1010a3d1408c829caa1f3b7c7cf94fea0432144211841d109a20f42b0854b0a4a40847e5823d1ead3fee1538ffaaa1b0ac4087550b891a12444c8533b916e24d4431893f00164ceaa80c29f2a0224bc45b8933126a002c60094ff2a0e05bca84c23d18a9541e700828b18295406a8088bb118622fc0f895059f3e3094613835118593e7e7cf835506b23e6276fcbf11db20d5476f5501aa0223ac4a9897102a2002c5f8950397fe08f45f65501aa02537400581f111da054499a55019802054447381f129ff300c0b78c2c98032fbc6008bf0a9fb03b46f254fb916605444704d938c2a364ca7cc41d063d538e11d823d1aed537645d800b12a9364ea6d86090c2618542d7827b04ee09c413e8255062e537419983451fee11d4a718831105a20e441e8843108e2104194833b1b2638d411d8f98a9c70d1419994e329e653de5d88934a9e753a4a7a800b180e309c5df8bf522fa30f2a71c34506664f745d894e329c2451c01794ed29e253cca7ac8bb018a2342a79c00b02a22fe4a478bf321e62feaa78c8f5067623ea5d8c955118626544c880c5299e02a45d8948ea9df23b40548151291d53b6a77833b119653b447a54ef91a223eca76c00b02a22f32a73c47d29d653a4a7354eba9d62584060889ca9d7030c0628888a9d338d4721835917ad539e23e8a9f11862654a678df302da2f5a5d8c16d176153960f88d6ca9c7539419d88cb134e538c4de54e591a2273c4d694e38016)) (q (ReplayFast.packedGroup 6 0x21047a2883d053a040480080fb1942212a794c665072e3afc3fe88031e520a7480080fb19430e2c2b08039194153ce210827d04e209ec1d593350a0201f418b83110c320cc477e81f1053e1ff40028f44a9b309f4138827b07564cd4280807d062e0c44a6d8619066207c4a6c54db8b1614e2a6cd4d900162f644b88423029e0a7aa6cc8391e8a002414f87e70846053aa1cc27d04e209ec1d593350a0201f418b8311276615d42bb86190662108c20f867103e22f64a1c54d59082002c4c753359062537400284210ff51c7e13e82710e3e01f471d827717fa02e428083ab062e0c4499a861918a6510c27e85f90ce205bc11d829f1802254a99ac50100fa09ec2c58e9d08a51c7e38f850100fa17ac99a8618a967259c8dd87faa767162c2ba4e3b9c76300a94dd4431c7608ec27e471f80fa0eac18b831b17c2314ca218e3b02de15c42c384230836107c38f81ad072e0ccc01d8bf717ea2fcca598b809c7730441088bec97c3162c2b843ab80fa09ec13e929b17c2186471d83ab17c20c7a71dcbe1253609ec03e93b3063d2f8671d827704f622dc03e827104fa1264251801d17c14ece2808413082a14e430c529b9c7609dc13d88b704fa208403e8255062e0c6c307929b063e105c209841508220fec00b87ef118623641108bfd092207640d5809b0042444294dc60f04f609f494d94d92536183c71d827704f622dc03e827104fa2f842f5831f274f108c2b8529b84f6183c71d8277116e01f4138827d002e2ff405c8be10bd615c418f841b083e0ccc22950198fde005c46588211176220402c80c100862e4a5f0c82129ea2f365e68bd304222f8271dc27b04fa20840a28277116e09c445d8255062e0c4471d90191616232c9d385d10c1a4ecc2108419083e1fbc46388d903b21a042b885eb11a253d424394d5117e07c416982a72535535614e829f0c7203ac3118fe911a94ece4108b0b1196051445d83451186124400387ef0846107446c88c706661a047cf81f1117e0a7414f80eb0c463fa446a863908ee17e29d3c27b04fa208480c8b0b1c7601f430c83ab87564cd61b4847a8757146c46583fb1042051446884e9090e162c2ba88d90aa643143408421083200fc3f788c703b249843cf87a90eb21adc3c083e10756019a8cac23d212738942338e28a0330c7c71dc00304f609f4410827704e21264251849f0c2e4664a7a88c3068e0cd4a7983df86a60d5471d41759c6237f41088e6080fb09ec13e861500fa05d441083df063e2c2e20b84130c271fbc304c00711850f7e13d827d02ea208403e8615063e0fec20b83df0826124446143df82ea09ec3f78277116e09f4410807d29b6095418b831b082a104446c81d9044206b40d585610042170488880a91199088646388d90fde00ec4578565004e153c5c7417580fa536c30486130c2a16bc13b827104fa095418883df063e0fec20b8413082a08845ec8175161613f25ffcbd928861fec4aa896703aa12442928bfb02a2083c4739111004206aa585d4430ca611ec4aa8967067214943628a49841e2fea0bac41708262f64a21841106661054940836109fa083c10494eb027e01543298961090e05d2329c23f0476304a27ec4fd17b913ee27d943509fb2f340b78bce89f70cc41c38ded08a305dc705438782da0e1a1efc92f105a0c7c20b8413082a2f6449a894b0a4a50d21b0cbff17da2fd411e8954844301f4208841707f609f4329883c82eb2f6406b86bd0d821c3c3d2822102ea25545b2896682eb2f64a1a94ff02de1ffc4888b0b05b649b203ec60904f609dc188807d02ea232c27784e909c6237c46888d50cf218cc8a585ce82eb185403e831f09fa13ec27a86090b5e09dc1388255062205d4497893d09de13a427189511286251c33c92450c66188c499894f05a60ab432784750fae0d148bd842103aa1fe20bac31104aa09f4138827704f616bc309860929b601f40ba8615063e0c5c84983df09de0d821efd44312b607c48ca8977016a0a7407f80fb138a139c44b43618c26536c138827b0c1201f430a831f0622095413e82770b5e05d4849944309f213dc18b831b09c6114421084191e520d841cb81d50136444406b80210d8206ac34a8069007e0f7c02290c529f62fda228c07d09d209c413d86130c12185418f831104aa09f413b85af29b605d4849831706360d1480c9335232a02e42288a48a66b11d44b05019868a184ca6d827104f6182403e8615063e0c4412a827d04ee16bc0ba90932886108c20e8333266a46544aa896717ea149480c53358c2a01f418f841d08460d14188825504fa09c413b827b0b5e184c30494db02ea13e418b831b013602e42e0856108ea06b49d98994a127002c00283311d7e13bc2718f29084253744d1899903e249144b84f298ff6206440881f1248a1ff275fc98f0842201a1c3c173047a3c4a198d33502da05dc794417589fa13ec27a8831105a208442084ef09c6214c4258679248a18cc3118f4510a207c416982a72886193c99a87d702ea45ea03ed4db0c12184c30a827b04ee09c413e8317063601f41988831105a20843f388410806194c41e8ebf104a06b40d58035079a0f2c05a8387232a3b7e00488389d7f09f4198807d10821f9c2018653107a09ec4108277105a09c441894db0c12184c30a81511d7e173c84983451072) (q (ReplayFast.packedGroup 6 0x4eea8dcc3cd1589462e187831903850cf61ee833c8c2b185422791b8a187494419a45fd80a64c122cdc1dd2186060a287c50f0b3617f48c55549833a505a99cc26b049a0c3c114516b847a45aa989c5a70b42406a0f9c099012237d404c809103e63822838d313001907ce04c80912abe3904aae953702de558472c8e192a9207cc0ff81f920e24ce2aa4c5410a8e394c72593732a920f0471c556181320244aae85ab03e6151470c555f8132024470c80910132557c704955d1bea05bc0f990e583fe07e487241f382de058e8ac8b39205241740f98162aabf151c9418e4aaabb026404885131c11556e19983350822503aa5bc6e1296d1dd61a8877483e707cc0ab5559803a005c2108380a6374c6c05c5557812a379e0488de6a1cb43940ab5555876606949875553820a48cc0835551833a4bb2aa7c5132009553618c831b045144061a9816d2201093e145824eaa970d640bb9100aa934d149b983d9073a45d2625cbf90422312aaa3c0992a8b0244725554380e200e2aa0c091013238e2a9fc39d23a954f68a780b6aa77126c05b55398a22414aa9bc091012a54d604c8de6aa6702446b9553180e60162a97d28121b954b617c813c9cdf13ac737543189d650c2955c79505ae13b406186bb0da604c28abc0a709b2455c0895139a272008c955552b8ce215ca98bc0fb21053f9e1ff8fe6a5e716d4a8f527d80a24b720bdc52302f650ca3d5c503001214943d54ead84f2060a5a8c40116a12cc627282df0bae19ac5988600822b137c15c81149d43029c26c81109d3f0b7427881349ce7001c12d849101a932aea7190311ad5321e17b8678990332046558c869ce3158493e85649afb125c18f4d7b8642026c22c8d7b1d3e3a8421e894104263a326bdc09b1af60c8422c8d7d088625041098e689cd70b041514d7d9ce235ee190809b08b235ec7358ead087635f44a04e6b8432110c4a04d7b864211646bd8e9f1d42086421e89409ccf0c8497980ba914716a42d68e9a90ef040c1928e6b1302228c43b80ed1ce64c5c7335529864a130a8a9c40d0922001c13080a5222144ae01280a516f9141e3b287510866141c1c8430ba4c244ac6564307a2a60c1c185925fa4be035aa93c27b05452a7e95c87a90d86034c06b8007153d4ade15c92b6aa4b050c26f91bd0eed42be2448329215d548e2968686aa430ddc19a551f84c6180a84ac02521293f96305831e9edf3e647f2828b1edd54763f1866caa370b5c099544b87ea0f4a737c5d50cd50dee2ac8b4f06f60f5a63fd44b18fe399c0d18e6eaa3301040e58068aa2f030412d80d4a983122ca6055038282100c02194fb89e21de2a79c27d094e4212a6cd183059200e2a66c4a704fa1872a18c5e10cd5101e203857e9fcf13a47f350eb828a124c3c04f7d8bd62cfa77bc2ed21d532b62079430991f323c6668f7d034a32b2647cef7191e068c7644ccd833e06746664b6b84c22daaa1cc5631541502e24d831e95431044550533581524a6a951c0c301a94a6e2068261239d485615d82e9054547962d492a2a05716a425a905a9c77026404b8e909c1b16142b84bcda42a4a1456b81608ea714542d2903b0ea505960b2902b282d28e620b940a8c33533c6f68e031c1a08444a14387870e0e8471d8a39179d0e1e418892f29d62f3203ec61904f609c413e838710622ffca6e807c97ff128c1d5c413063d01f613b8271070e24bc13e88310c320eac03e827b04aa0c5c18d801d17fa466418f83fb082e105429c8bfe870f18641d5807d04f609dc13e8387063e0fec20b8413082a05c429c861725361fe44a591e50a4a24d28f2c1d5181a0da485bc15b12153b7e416884d10721494629461797b23b7c3f34387875601f413d827704e209f430784a3093e185c8cc801d066a13ec5d88331070e0344818c23f216d2ec632994428c3309f40af827b0c3208dc00e4619976218641d58f29a886024427e43a1968a0e845f14ee383ae073c4814ca19806194c5e74bb182be185c18f4b458ca609146194b4392b6056c48a471fa99a20c230cc15f063e186400183ab00fa09ec13b827104fa183c24c84a3093e185c8cc8349066a0e1c0058bb0870f0cc44188843070e2d3230cc15f075609dc13e882d001624d411bc4a3063d057e1d5827704fa08dc0af882d293a002c3fc8421126908de13e827b02e214041d5807d04ee1c7c5a28935046e108c20e894b0a720ccc49c852518720ca4229893e846f09f413b827b02e21c7c4168b45126a124449e8271125e14041fd83ab00fa09543fc8b4303aa431401f94db00d21864a2186af0d661adc2e890a30d7e1ea406a8b65046e252c337856b12a12d1613e827704f605c438f882d04e224bc28083fb075601f4210841f0ff2252c0ea8b4306d215c428d86190bd6250c06284fc96871fe449e890b00b6056c0228b9886d3431401f91e482e3005c210801c82bf0fec1d5807d04f609c413e8255062e0c4499a943903664314a6c834b0842106420f8059072e15c4a79851b0c1a0da41b98ca102da05c40af8b43168a3c0c11e8eda968b07cc7728ec51dc6151c2cd9036968707c416982a716862d1483c821b013a2132650c3971c0232840f88f2b1e5a3ad47928f230b3605442a394170a2a40c2650c3971942001475f87fd10063ca414e81011e4a0e2c4084ca1872e) (ReplayFast.packedGroup 6 0x24c406294ff17b9202e15085c3019e466425184a7093e1264190861b186e09ec1388559003a202c49b8945128220bc49d893111720ca4062956717a9202e00e832106462ff44058f9f09ea20cc0f8883690170c844c98ccf118913d619083231f3e002c46081f111790a862e180cf2332128c253849f0932181c30784f505420b3440542a189ea30dc150880b8ce2197a150c325061e196426182a089eb30dc2ac832509ea197c261830f059a0a8227cc01d10e2264c42289ab1282233c405800b22550a860838321064604f443b84f901e63f3442a82a11b464d344e88f6308d23d9a42ac83f2a6e35b241fc20f043238ba150c32106460a8410782191f8a3ec48798fa285430c8c6d78dbd195e0a84234897c89f335ec6bc80911acd13d61928641098a03ac31192370ba211fc1918659280215dcab68589007e0a8c16882f109f213d240fc589054513e60a08145103d13d641f84f513e213b445644f589f213d486684eb113d20fe41f889510aa274444d89df1dee211244ac9971122269477b883a90ab13541908405065222544f888ad10aa030c5978778912b19ec867483f935e20fc44a89bb1def030ca309395025d033e06785c3858e170a067c0cf23320c7a6e2c559079d1e5e0a08aa8819f143403e8b2726b61e5c067831f0932127c25384a3105a20944108347066a20e400e8998819f0c7c03e8b2726b6126424f84a3019e22dc4668dc50152181c77b814b117e53d4a7288ba819f033c251801d093e0cd424c83470ca6264447b893f1333054475b4653819e128c00e849f066a12641a389990296194c00594f68ca7052c7c4944309fa02a4329892e9333033c251801d093e0cd42f68607199e4cd45a684fd125e08eca2147978a1a01f459387971332033c937831f093e128c3038347066a00746e2933517fa24fc49a8ee929fe30e49aa8c48a66b0cd400595671321371619a935b115e22dc46688c31dd2368c054819f16ae37142ac88c6a5eb2f647c4526f89320c7a80cc0a5014e24fa7acc0cf0c2640624ccd20f0a1a01f43cb935b133248dc5a3c607063d266642985d10bde26642758846964f07ac0c2499980fa483c12592cd105a214c41282d105de0bc40c2867b055e20a440e8821038e050483e825f214d1e5e9ad807d1d9a3d64913861f0c36548c23f85af029626641ec856d1fbe1e5c423882d1062214c41288290bc20abc0e390ab168e2da41078b268f2f052c19a935b028a1e5c4ae88f7139e24fc4ee8917055e071c8554797828a052c1a3935b0f2e27bc47d89611286246c157825b0152071c54a8cab2132087a3cbc14502964d6c2bc8797018a239c486892f12da0abc0e382e304c202a433d84eb061a2aa4361895916d615645a781eb29b91e5e0a2814b299e1e5c473890d125e25b415781c705c60984054867b24dd1e5e88980a912a2242c2f0815b1c7e396c3cb8e46a227538c6b64fdf8296268c4c8893512aa20e44ca80a9018a17846bb4999829649042ac8655072e130c7ef8999131a26444aa898f107226541c58427018a392a7efd2410ab20e5c1a383352226210c423884b107a21041c5832906763f7a889c14b068e4d6c32d865522260c4c0f681eb003e5402889c14b068e06141518577003a0bd4a7394eb29da4f72857c3ff0cf613bc5564eb796be2fd41ac83531de92dae2468b6a96bf2fcc77581731d6d28d60a88bb516be29ec0548a3496bf02ac5af4f8997864cdc5da4f758652135495d4aaf97022e340b78b829553101426a90ae952b19ec1719112948b009c26a8405266a1e0c52287550cf613ac3954a439552290c5578a95143d1c4633d8710948312242488a409eb3170497a4ecd894e09f430f4ad584f6061210ac4050912135485782150e592ab626a84890efa1d5c3c14a95804e4cd2506ca95141a28aa54ac009000a2942523cbcf0126302a513c01f15b22ab45238ad5152a289c00480c117ae2f741a88bd49d8f05b40b78c2098233b0460881771eb138de7668ed308723b1a6e8ce3701223e6a6d1cda31eea3e226e0cdb31b7210e46d64b57865236b46e38dc104222d5a6c4cbbd06aa36fa667cee91f9a05bc5a64caf9b1237441088db298eb325c63a8cbe992332bc667819f19212db6202832901522db2ac9c00b01ad4d8e2028b210f0613549b155918cf613ac2f090ce8b8709dc2e18228a8c30b9433541fda8c204520fac1f503fa47eaac7d13f07924f6aac6c49709324efaac5c50108ed562620d831eab0f14647004c1f8132307a60dcc1b064e2fbc7008c21030e0e0c0b7958586a2230a8efc51523bd560e08c80b4a5e32f440488c16a273074489c50f586a243d497855818cea18f295dc48d257555fe1888317053d55f6209842100b140aeaad83448df3150c1ee902a8bfb105c2fe417d8a4e123ca8f86f902f955ee5c885a7170d55e63028452aaef0b9c1788102aaeb485417a8102a84702646164ba5974a02645ce4f83897212ec7c14e87a8463a1aab9c3ad20a555c6049808d1acd55be04b8089011e35caab6c50107f151be107946eaad70a9c0f892232ad31c6c14a5567969a05b47745565894a1284280833507a1558e12d80c501a51dae327876b088d55860e884df2271557e174923094d30aec53446c9814a0ac491286c902255576208831ea777128c30e5305893e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc00d94f28ed7158420c83cb0822140413b876b115b2cb42ba476b84ee19cc45646fb8caa079c8a8958105451a864dd86550d4218f491493c88d4326ec32a85630b924eac13b85692a5a4b74350915103c21bea350c9bb2a5a03ac32a85c92782158c20d876b24de0c8419285af0c4618fc07e83d100421a844f681fd10e91a869d589bb0caa172496e93c10ac6106c3b5832506420f44a96863f01fa00dc18f84a7016e01b4303861106460e7410286a114892be6173824a95c717ac23a49bba75619542e482772782158c3b589bb0caa2b8c57c863d16123c3c2c491509613017402c81df24292be620d832506420f442b4863900b21314018810295c74f248c4856905760bb402e805903be0a8a53ac49908ed26ee32a85630b0a19542e493ab04ee2b8c32a85c92782158c20d876b06460c8456a8a7513752b8e32a8b270ac52b56251838094eb006c00e8b23094e4e024ddc76b06420c949e086550ac6106c2e493ab04ee0e144dd83d1098a29d44588226937719542b185c913764eaa547c46b048a2582545c0991c4d2a1604b8de48ed74f043b593c92756195431e82bb0ac6106c2e4827715091dae3b593c10caa158c20d839d0b924eac13b8205063e184425384a30932181c28685690cea162419a8349049a0614151801d058a089435088d112c2211c4ca89cf10e6543c27d80a720611a86545846908d639f47f186a120092a2e402881f08ce46345eb8e431c4a38d40bb90fc903f2f8c6fe8e5b2a9638fa3b5c6550ac617249d58277103e1dac9e086550ac6106c2e493ab04ee291431e82bb150b089c54280ff063e129c05b4a85853a3c3c1748576948b11749e086550ac6106c1ce85c9275609dc102831f0c22129c2518607164e007419a83470cea16241518225150a29142388c4d1e1a405caa58fea950b37d47048a839c8238e48808bda948b3eac7798ffd1b9245f479e4a439c8e39341ee8cfc94770ffca924a3589d20ffc33e952493bf02447d5476ba78219542b1841b0ed60c7a4d2c2bb044d1dae32a85c9275616bc311847f094e12644d282c50a1a273c3b58847014e21ca4d2d3ab0caa17244d28277044d26ee13b881fa792462417682bb103d26964d2847f27821954ac48562934b026c9e086550ac6106c2e485af0c460c7c24c89a49357136426b8a8e934b14343b5c9cf13d623ec15b84d70ed5266e005899396be30e40b78c0492e74b042498957a216034a49dc35325c524de62e81a31a350f061e08161093a0cda498cc750426084463548f98bda490a477c3370666104ca0740b184ea02c2474c0991c11238e8978e08919314949a748c18a2e410a45ec06d280d1a2e0dd868b234522e62fb8673049522c608c803682bf0cd41ea83d1275619542808411083617240af8563115b4fec30f489b8caa0f4a44ac6550ac5224665d809318f121de02c932d00b521c60b681771b31216e78582131db920166b888051aed215642a8d751c7a10ec72a4855906e35cc2218e38908b05dc7e6483b9bf637c41098d68906f10f421c8d6e9067014409f482f905e2b441578ae2905f0adc1598ac6904f103439548238676010c6a9480b867653a2402c4671ae520066e980991b751fc65b5935121651fa665780991b811ebe2db80ab0f5d156e2ad87e909ae136454247e98ab62a0c26f8af88ab7135426d84dd151513e60a08145164228ea150c2990c7909c6191832500a20fe2067c8330b86033c18f91990946129c24f849905420c941908dc50ab6007413881ed010a00f4a148a9d01f613e449b88ef118a264c41d8997133622440a880c3084e37d227cc0cf063e129c251801d093e0c941908dc50b86156c191883705420c7c13881ed0b86033c8cc855b064a0c846e284a709460074042803d285213e424f832309ea20bc42287e9041e36246e147e9864236145af80a9104513e616086070c1e454432f4271863e129c25180cf003a170c8cc849f05420c941908dc50ab600ec402919709f220043f482710c0e202c2a48c368fd30074190885509ea1fa42d788b911923ba41078b5684e309c430d85af0fd222e43f8882310b60984413480b8946127c25391990076465c40084f9100a007424c847f05820c84303860f0cbe2c8431a85f905ce0a8c3f481c51172232440588b090ab1fa445c87f1117a208c42d8257104f001c95e480b8fe2291452147e986420c8c75b87e929fe30e23f4c00900161fa2402c03b00360c8419180b9232e13e4400880b104e0ca45fa8009100920de40588271d6d200605c801b126e23bc4628801146a001441d42a185420c7a2adc1e70ab642fa413c80b104e05444a083291275209e47c832911e5202e4678329119113d619083232a090a8606785c30932127c25384a323320a8441b84f5132620ec4b980a9029620ec4cb885512ad13d641b880b0542170c06791990946129c24f849906420c94419801d029613d443b90bf0ab2156c32a8845098621c45848151104e23f44798b6d120121de27a81e703c22114438815111d2209c47188fd018a02a40ad8d6a90e3234c4608823117a02a442ac0c529c913d619083231d6e2fd427a8822908b0c8419188f91332233a41bc2a1105e20ce0f58ad4905f033c25385c3105e128c49b849906420c8c00e88b900162fd40a5882f1172002c4a283210646) (ReplayFast.packedGroup 6 0x227431188ab143a052c44482df28621f942f083af113219ec31e888d089253ac40e80b1110e0a9c12b81f116d23cb47b68ee522f607140ca8169110622049ad8ead002222940ec87ec945b4a0418f4449911a052c4448e311c3e07c414488871bd2171c11580b302050ebe455889d143a11241d788a1084e052c515c89d111217847e38f530476395a224c8ab113a2874311863d115228ac03e825111120b7c2f094310fba1f7c3e686bf089216bc2db9311110d112612888891152120421a84490b9e0aec934822710ae026c0569563103928ae4548435113a172445385b10baa11267ec8f5d0296398411d8888875f227424088ab0cf613ac50e86230c6e223416c8a2b114e175473787dd0fbe1f8c83d87690d261afca608887075e20740a594eb24a609a472b843d01a50ebe163843527f209d404d80ad0452215c2d7865502860aac26c8781022e11241fd8021075e0c9c1eb8892945722ac44e8a1d145617840a588889457170c4438637111a227450e8a2b111207c47188fc729d611a440e8fb306e33b341b894f29457052c50ec5f300fa17e486385f300fa17e450e830f049528a62408a099412265250fc4d909aa21aa50eca1f0be62874a958415019e18142c28662944f0ca41244a258abe00d40d74a1f8bf2287c510c2ef0aed287e2f9807d049617e250ec5f300fa17e457c863c943703fc5b845518a9e15444fe4a179bb636347708f14941b2834489499991b2267448189991295285620b801a942734cc6944a078b16281a506c8b3121623843fa8d93125128262448483139d281ea95814f038627b61f7831e9377136c26e887c8df70ecc6468aaf00121fca350c26b049519ce4db88f12ac221aa286c6810cfe27ea124ceb7049205dc0b68f348493069c61c401f8b5e188c2a486552756172413b86a105861bec00f855d03ce0a8c16883070ce60bb41758a6913761054286822703560cdc010831f17fe161425384990c0e061405b801d068e00bc12489551186265441c80c509f509265048a070fba27b44668a27139e25744218a0d0491282646f896d0c2e5422503c66d239a13ac44e49ed8f9a1d544f68783136d26ee350801f27560b0c32a85c904ee079c151867305da0c1c2bb476b956228740038a3e8e4f14340d588c71196233446188df004242ba339c6552b010c1e17b82e90c79069ea7f8bf482bf1034207840315d9007e32a85610b92007c30893ab0d42057c2cc853882bf184432a85612702427200fc6550ac24eac35082c30b9209dc2a485af0c4619cc30f8ecd27164ffc280847f034e1dac0af8a9f078a4d143938a17003e4274504401f8e4e059c00f8a13140e05140058a1b142a288450f84e907fe26ec1838a32943f2a1c50f8afc860f051427489bb15222b7426c80a7008a0c1a510ca8d1606287e3a493510eed28565188a8916022bfc57d840d0cfa285250dc00b0a4a2846a118c48940f059c00f8a07081a284451b8a5f14c2297452c8681142b13a4a924a11881a051c50a8a6514c6284452d4a1580121494624809717d5284e3938a15140e294452b8a5314aa293c0a38a12942f079404082a305f2017250ac1450e4e2854a968a1715e228ac5778aeb15e62b64551868109be286a50bc4d9014e285c5178af515ee2bb456d8aa70cfa286e17080c32a05285e3408a1b144a28a450b840105c2011c516814509d2030c3bc4a1b83ae09940028a93081e497a50aca1514fe29e453e8a8114f6284e2078a1189d22cb2086cb8d021a2faa507cb99174e05bc5cb4a099422283c50d8ab715662ad455884df1411283e5098a0f081a19f495b95250fa61e9495c8abf09d22ae2509ca1f143a28d45104a1194da29ac5098a6f14e229cc27483ff028e26ea507cabd15822aec56184d91411282e2748a3a941313a48694a07941e281c5058a09146a28420afc6550ce64ffc9d585c91d9a09dc30f856102be18fc1ca8a9fa7561a8416186550b9209dc19a8b57006a02dc113415f834e19542e493ab04ee19cc30f847f27fe4e2c76685610df61a84161854905da1cbc97f82a303ca143400f822702be026c05b824d07ea4c5c54f8617165e2ec4a758830953f22ec3f788d91042096c54f4b2f8c2e13f20d3d3ab0caa172413b86a10ac219cc30f863d27fe069c597831327952cbe9d586550b9209dc35085610ce6187c9e493ff034e2cbc84d4b6b96d6024404795711d252daeab795351bc9069e9e486550c7a4eac35085c904ee13048a88335034e2d5a597c3c5098919ce32a93ab0d420b0c2e48277165e0a8c339863d242a54aa597c6a103b654aa438cf8910e2362a596c48113752a6e094845d29d6033441849ed89ae192a4ddc67d09ae27b237dd3ab0d420b0c32a85c904ee0c9419086fb13762cb459781e7034e15842628b571536187a5abc50107a12cbe13b82a305da13149e44b2d898a18fa584c67b148b13cc55449ed8e561f3432549bb8b0a26ea413c1470906209a4ddc6550b92184437d86a1275619542b082c327022ddc16181ab213a0c4c0ed85392402501c92c476b85ee2cb237dc6550b924eac13b86a105861bec2b0876b13da0c8419289bb06260bb417c81ab006a040a4f6c321064a195431e829b13774bfc1e8476b8caa17249d582770d420b0c37d8561083a0f2c20c876b0c7a4f2407f909d24fe)) (q (ReplayFast.packedGroup 6 0x4c444a185b70b66273c4f4849f08a62d0490594f3158a02bc082831f27960f1c1e48c7f11f506de2ef81b5113a031c176863913c203bc273863513d61344311848113d201f4125896129d60b74423864b12860acc12b81b68c970aeca5f8b348903177c0da889d018e0bb431c89e101de139c31a89eb09a2188c1b8896129d60b7412e88470c9606dc15282b30572250ca5f8872836f19f40a0864f0f961f5c369917b0266071401f81b70901192e33e814104ea09e44a188d10566193c3e587d70da645ec09981c9039e00fc48d92c911f5177e0da889d018e0bb431c89e101de18d44f584d10c4638042ef864b13d21c244b092cd049609b4534825504de23444a185cb108e0acc769849328ad1c26700822f047609142fb8f6c8c97380403e824b12c253ac11d88471cfe3dac253920f020a43fc05785ce8bbf38040da889d018e0bb431c89e101de18d44f585af097e2584a75823b048a211c73f8f6d053217dc03e84a729e6482c151831f0b2f0df40bf85970a7112fe0a592cd0bda29a4123c9e90b66250a0dac1b51c32026470941b5913a031c176863913c203bc31a89eb09a2188c1b885df12c216bc16e81b5048e178a077c0eb01de0a7415f8872848f0b7427384d10c4604c436a86d70f9a1dcc38b864f0c9612fc17f9371048d177e063889d06e225840da863513d618e41768e2f0bbe250c98882bb045601f414e89e9020a16c405989ce8bbf37c4717863513d6081441f85b31ada27a48cc807d28a90dc6338814a836b0b74117863913c218d4176862306e223a411881b50bbe250c33881748bbf4c44115807d04ea09cc04d85f713d2211c4688dfd02de25ca0dac4e713d613440da894305760a7407580990bc506d62d789eb0cfa050410282b30b96193c03e87cb0fae1b4c8bd8135038a06d401f84818546462c48d4371847a23a2063ca1d146e031c1b8814b12c208f411f88e886e328740a58370875f4ef48094371946e12041d78a1d14120dc44d544bd88ce11ac70a437186e2119c23584371c290dc670c847115360dc47bc4481818e28dc1d794c3143a052c50489ab14b629742f08709040a295c2d785df0c6e17044b2895d0902109c26684bd0ece111c04d80a9241e20c225ec6230ee2025425e45df829628244d58a5d0bc21c241028a570b5e0b94140807d2986188c31d85cf12d610dc24f8a3f0bbe039454e8a9b1062219493493512449177e2d782b30bc2177c17286230fba1f343b447dd829649a432688650a8202bc54d94cf0d5604d23b4c2e50c461f72384c5e105ca0a0450489ab00fa169ca618623125e080c98885c30b8a0aec38485af12d625741139035086e026c3b487dd8fba19b23b4c48109ae1f343b4864b088e45948c64a5d829628244d5896d047a08fc21b94ce94b728dc50e814b141226ac063863d0b86296c4b6898903e2254252dca37143a052c50489ab0c7a170c06385e112a607dc4974a59829625744978a9b106202e4054880494af01f40a594cd0c3a4eec54d9199093e0cd442a895c94ab26140c58926945b28b410782111b9528b677c8d868ef332bc42d820f195d031e51b80c7145a1de22eac9510baa2532528c3c70665293e8278f60945b119c2388e288ef3031c51b8a1d02961de41a3834914122ffc4d54a098baa17644b649ab940617844b447799c4a176e2358faa818f28dc50e80c713de052c4b085d70bb610dc4f445db9c4a09147914437868e128c51640c7875e27bc51b8a1d018e293c4f782e50cf6530c0a08623029625842eb89e900fa187c30e85af086e211c84280e5063a273c2ed894322920894a5f89eb135621cc934831f0faa0fec1be8a090f01176e00f809b0b5e081412b85cf0176195c2ed821f0e1e1c940e281ad11f607440e7880d002223422edc2a7055e25ec47d8637035e00d41cc431d813616bc2e085c5015e27ac4a1887304ae0acc18e9268886f27bc2eb89e90bb60b9433d94c3018238a421b85c10c76130454244379c0638a47098df10a2a05044e7801f091a38b40cf854111f645643c88753035e1cf4348834b27b20d048d18e2307fe10dc3bc4a4f829625842eb89e9093e129c25189cf108e265419a80c11c462d541a88e2f0c2238aa063c9ef146e0ebc50e80c708fe1454172867b0282052c4b085db0bae27a424f84a70946273c4238995066a03047118e271c2638a41948437069a151c82994fb2059031e51b8a1d14a2052c4b080c71e9e3482063c623075e27bc5288a4f239a1f8c36d8a370a2a0b94a6180c71c4e384c098854720a203ac25584490c81031e50e814b12c2031c1d74a4f943a0ebc48d8a4f008e01044e0880d14a7105c18f4a51875e287401f8a4f93de0b94a618623029625840638135147f1b6ca8e4a3b84e64c4251bca1d293d28d67d984691f8d28ce066823b12f60a247004a2b816608aa224c2e923160a721d7ca1d0c462274455814b11120b7c2f094310fbe1afc2248a33075e2074a75848704b6558c06a8e0f1bfa026c0b6820f1102221c13989a4875f287445583af11321124519889d0c46052c44482df28621f942f0867b094202c44438a35047628ac5168f40946b052c4448257167a383c6fe820922f6387c0da819502d22214441888104f2557a515c89d029611a45154a33913a052c4448a318bc228be0658e308893) (q (ReplayFast.packedGroup 6 0x114467d40c99112032407744518ff6010c4ad401381de031c22880130ed20d1c18f84a70bee2874525877311120324402ca1d0ee6255428b84a1066a129c8498a571bea390471c835306a22f6c72880db0a7620140b3934294af257423384271c6a259421c86330b923912525c4a70bee0d1ca528a3f947e024c7ff4a3f88d202447e34a378b9a036c9fc4a1da99e28747a084691ea5287623584711e791dce11e824521251da600985df894a0c7a21dd4cf232a5292009c0c7002610ec1a3836d2a5d10ee3b480c708a2004c27e851b01de12043b9853b0a6a07ac50e85df090a10ea2efca1d0ed2004c3b98535018e114427e80ef090228fc51b85df1c0928fe3b480130ee614d4063845101de12042ef8e24946f08f472385df8ad2521221dc1670bb209747188e1f1c1e37f47238601046a14643db86d30876207441c84ed067604d42ef804b8376012a21dc6010f821b0c3db897301aa083c001843b030609cc4434a1d88a21da4077877312aa004c29a80c7090228742b4895a943b0cec8d68e408ee71da40638451002613f428d80ef0902188c3b986330c720c7c23f849d2a420dfc50e883112d225744b5895304d20ab426b85b10f7128762e494cf0fae0e844748a1d13b250144ed85d902da16cc7238ae51c7d28763eb8b55087208f471f48e99c5e08f4730477381de114424080c7002613f4a6787690a361dcc9f5839b07321274a90837f0ade0e7447487d7074228dc213884b13ea247c12d85d902b638c450e8dfc946f2764a0288430bb209740b68e31143b25cc87e8e3e91d3533c444896512ba29642138205150637d23b9d4cf294a424c11e888912ca1dcc86e856f0ad20fe424e837f0a6e015c52c82730fbb07a40c147d79cae08f47144773a99e22244ad831f093a54841bf895d14b2109c1028df51c96390471c8bdb071644023b4c451002613f40778481063e1a1e03e84a3093e54843088347263620141158855127e20fc41d44fd9fca17da009c0ef08a21204009807d09fa0c7c303930509460cd498d93ad10aa061c18e88cc89fb01f424086870c3e0d1c24f94cf066a4eb40c3831d09fa230c7cf8bd289fb061c18e88bb1042230c1d0823d29ce0d4c71f401381de114424085f709fa004c0c388bb1102236c41082dd090a176412e8e311bfa10ec35d87b701a617fc04d820f0b5e08ac45b443b89da1b4c04a8130802711442fb80ef0902004c21d8347299d1c7604a8de0802711442fb80ef0902004ca5245df826a496c02188290ade2102009c00309fa11440778481018e1c743b39093047a22244188969117613b424382692546004c8a185de8ecf0dbca97471d88a213f438e80ef0902031c1a3801d003207a40c28273212608f4444883112d22554497820f04221e6c29089670ad615a4486805d12b6011c525471d800617dc0778481018e37f46f8823d111220c44b488bb09da121c13492a30d761b4c2ef8013068e46346fa45df91121fec92d890d05ee15bc0ee8059038513f622885f701de12040638167063a007421d84fd1bfa37c46f78df7047a25a429189670ad215ac486805d037633ba27ec16709020c7400e85f702de396c2ef836f09f9177ea9784fd9c86119c728443b81de031c21d952f299d10ee1b794ce863b13f421d831c89032a6ca75881c88a30dc4063443b82da114221bc885018620a218ec4fd1bda05cc6fb42478b9a0cd41238ee91d6e2642123c8710b9a0cd41238935108a2ff2123c5cd2a1e0924107893f129a110c21d8527202906de7638bef02e63b3a0dac53b083e14da07ac0f502e605dc68740f59a3205b469340ef818e19c4077897b029625840fd862301de06dc4f480c7036a18cc123897b13d60ab421b889d1c62384c7018e250a2e03d425582d70c46379414a84c10e3a389c36d854720a204b2123c97b13d60ab40a58961113a030442394cd094e483c2d7809b048e0c744e785cf09ae43fc32788730faa03b47fa4247913a052c4b080c1108e25ec11d823f03e228cc73d894321fe040a0dac14b12c225ec44e89e1021206d43b385de836f052c4b0824701de25ec44e80c7090206dc31989e1021206d43b3c0f7271106de2fd814b12c225ec4f587671286172c0f885b3036d1d9e4f5889d0296258406088470bf625ec0588717139e172408188730b6203b49c48e96890317ec12380ef12f6227406385df0c661d9c2408717020653f4439448193d617ec24089428ecf052c4b0897b113a07c44a18717020621cc07684be8e2f0b1411391030451177e0a5896112f622744f08109036a03dc25fcde1047a37a2123c89d01de25ec16b8141018e0c6c18b825500fa27a41238847097e250c135827312c253ac2fb88d10c96177c15582a9055a21cc47d89eb035600bc9ad80170a6e13ea325c1c903ae246c2b589e48bbf124c33f830d22f6445436187c30006034c27d809b0a3608ac2d78602897f031c1b88205048e211c03e89e901de25ec063896129d617dc0f881b50c6627ac240c5cb248d091e03e89e901de25ec063826f04ea25842fb894303e206d431989eb0b9616cc71781b79e5609147ec41b592f622744f0810901ee3a646f282451ce903be063863513d606d40db84bf29d6211c077807d04ea091a077c1b5018e18d44f581b7097e53ac42385af113a0bb431c89e101de) (ReplayFast.packedGroup 6 0x3bc96e47298a4e3d6a11cc1d902b6096411c45dd804e153c647836799b6119c6684243882e295c2ba4239801223220b9c2d3257d03be280861f01de004c17c824d25020fec01f83ef00ea061415182a510ae06cc2b5804f14da05cc4b089e911a22794406825d0c96148c5398147047105ce28683fb14ca29e44b489c913f6205412c84e903ae051c0b983670bba090c11cd079061608e41984243828e075c12c89c907f614944cf8419072e26d4537872905a608e41218e0123863c92537c6950eba1e9403383e1075a4ae20b9ca6f02e63cb404a8e7a82e7051c0eb825902de05cc7728cad14f708d494c4a7987f629f453d895b14f2271a53ec2670ff6204c2ec852303ae2de47ad90fb1f9d29ee1fd8a7b083229f44aa8a79133929f60ea833b0d7129ee1cb8a7b12b229e44d94a7b828e13a424283fb14e213144b289f314f31764539c52314df3d6c789816d0615299628683fb0c4622ec46d88cb11b21fbc24285d909d2051c5378419118e299446e8a710c662352538d473099e2ba2537c8c329120cec8024a6d807e140430f928114d629b421d88ba94db140418e8a6102e2006c0728419294a10ec08d94d912b2119c3fd8865004a31ea535c9e911a22794406831d0a46000c185485787de016c211857480eb0fbc03a40ef80260be49408501027a4b741f7934501de187c23282a300eb06fc03a805a88cb004c07582f9049a188c18c82a505320614143896112f627a4468870904ba0b4c33f864b10ae091411f846490af208c7a08f2d1e964e847ad85110a8e149c5a4482384763b940b78fce850f28742378f8b215a28d411d896912a622ec33f848504ce0a1c0b781690c022cec86a446f951e11c43b98ef31ffa05bc45d40ef87de00fc009813d049a4a0428086230a36162c9d9804f037e0a8c097861d0b5e466c32b80fd0ef62874077877308e211bc4b387fb12b607645a8477b93ca20344f5926110e61e843e69268825f162c29b853506fa060a077d281143a0a948a8858b0a3603ac28080130c4618742d7919b0cae03f4063841906fa158401c94f3035e0b3c2e2855b01de193c3e587d30e321e94097896724c21fea097c0c50476090414a883481df25ac0628850818f16bc152851b0a72060c0018019241e026c11280c7019227f41858816819349a426f9482818f219c431886529c207c47d94013818e03bc0098501019204bc03e877b0296187c30e94a5090253cc907800310460df429c801102fe215c17b856f14d5215e04d83fb0c4619d49d982a308220a9432b82250ac2173c0578039035e29b43f688a910ae55844414a6d828213b4066896712aa25644b5848314c929ae0ee81832a62070a532c4db0d02152c8de865094c7298c44280450fd9298e02380430fe929867028df302de390a52fc8c31016232a4a3cf5910411a6603e86989047108c03e817b227a2c9a34cc52f164d05ee211841f003504be0638671128e04bc06480132502140407780c7029612040bd8279210a000c00a80110d3203344aa87fb14be1054411895a94bf25544b4853512ce061429081dd1eb629666b08f910376243234cca591112229c447825d0d3214d4452852114c63d6a34cc3fb082a2c9c44b851b067643da0bdc14b036a1a64530800314be2224453825d090a2994442815b039205ec7ad88a50a4e107c4474a6584ba0bdc0e1856b038a2294291817b14c708ec7e74a5f800603344b4848514be298c48682f7038615bc2b581df12b6259c3fd852300860c2a531c0030366298c15286750546163c03d85750826006a531c1c905c2099c33f814107f61ca48bd86950f865464a1987fb0846259a52fc14106360c5c13a90c5125e297c4864a6182961a640da8501210a0c6c18b8275218a290c0a080cd121a25a44978a5f85c2297c47381511d86347c0dd8ed494bf0fec0d581ad0a920f2c2c3856112ce18d485e82a712a5290e44488851762056c4facec302ee3d6a4a3c12f0192004c940850101de031cabe84ff245a0fbc0df856b02963e2c02c8535090201cc20e8071210a061c1998e71062e06b434c89f5019a223c44b8947110527d64ad895511ce251e19d8ccd1d6d1a6645d80cd110104be0648013018e04bcabe84ff245a0fbc2b580590a6a01cc72d831d030e5222097c0c90026031c09782f7038648b42b781dd03be37f47078cfd036a396c0b788811196010c3f7412f825e03243bd814b1c621a6448681fb121d1dee33880c68d33387c70781bb19f913fe02b841700b904be077812f018e0324338842d1cad04be063863905da18d4064801307f603bc45089f513ee0504276867f090a290c4d884db09fe1dec34c8693243e251c15d829d01d60414098812f0e2e0b8416e803f04d643144864a43818e18e4009927b01924a04208841d138a01649168a4294bb00245574a5b89a6133c4354a59890a120c4cf47978cfa253449f8887126a16c43cb476989ae136c4d443bb8a02115496783bb072d114620884150ac103262e8814b00264a0407780c7143a1dcc44480c908a2119c25e876912b6296402c805d083a108c0388e71191e06bc4734a5999ee06ec021890d0ff60bdc52bc1df03851da60a5856f082e243402b81bb19ed114650e814b1c32390422889550676256c2b78417121a015c0dd8cfa88a32224abe84210826)))) (q (q (ReplayFast.packedGroup 6 0x198c2ee84db0efa13a447a89c7004e40ba3e5c317063627948178021004e06ac47d448b890a124c24589e5108e273c81784570042009401380af035621723d0d2dd00251d5e18487a90606051c063807d0a1a004c17c87c302e60c5c18d850107f6101c3ab88f1136626b40d681ab090a15242b08021200218cc95889b1007e138492487812236133422b89a88eaf1ea435b879f0eb201f41fd84110832524c2ba90c5007e1d5c1b3854b11a11d5e18b831b03aa019c0348021001206ac47644078f421f343d486b70f3e1d64181801305f21f0c0b980c700fa0c5c94083fb0c46074420384110832524c2ba90c5007e01a400181870eae1e764ca800911a11d5e0a5818708de152e4658fe71185134607d863e880f064c4d9803b0aca198c4db854d056e1ddc328886b09a24a4c4d843098606004c17c87c302e6031c18b831b0612279493092b90a4215244ca81ad0cc6106447d855113590c26181801305f21f0c0b980c7062e0c6c28084850612101c2a581ad035615249c092b91365152e48188f124c2106429088ec880f0c5c1fd81d1080e498495c921d0a42152433189b708322682203c07d07f626cc2088419292615d44e3899d218a0cec01f86b911b20d9e13c8019030d0c2618180c700fa143400982f90f8605cc18b831b07f6188c1ce8309080e064c0e8802706ce00ec2b287d30cc61a542a88067257232cc652803f0376070c4914407873a0c5c18d83b92572152c2a481ad0cc6241a1dcc3170636240c4f994ab03590d9e1ce8193004e00ec2b286630aa24ae46598c9513fa066c26d865086130e740a3928107f612ac27084cf24f61df43ab83090326009c01d8565191e198c1b38551064e0ee2184c3090a9206b433183b79206152c4834309899e14041fd92b9120606ac01083b9076e0c9c1c58453138e275c209832913390c0e063807d0a1a004c17c87c302e60c5c18d850107f6188c4068813102a12143e587f3035a06ac2a493810ac2200c319881109c2133c18187a9080e1e742bd83090fea1484862856f1d7e00fc538430380fa2054242850d07f61e0487583030fce09bc13c81b514fa1fba3e5c07d102a204c18b83fb0326074c3e588170cc615242b2857f082210643cf8575100e1ffc3ac90c5007e3f9a3e5c54d056e48743d087cd0c9a1ddc2d985b10fd61fe451588088f87108c5444173818e01f418b928102e6105420d841f0ad6161c9ab839700760ccc02d85810ba623ec4d689c11236009c0228c8d18c9174e1cb87c311da241447a88e129e201146a98d511a56174c6a747c386660e5c6478367131a0cec4d34367804e32341b34581901a1fcc40387ff06e70cec64741738b5e031c03e8255062e0c6c94083fb0f9619540d68173101a204c40a87f3090a074c10e85230fde09b413c87fb0fce0a4e062843a843b47ac3014173818e0c5c18d87cb0caa06b43198013200201f428685af04aa140431181730a3614dc29a826d04f209cc1b989c92722026c14989e512f623ec4b0821d12850a4e24286030f7e1f043d286c324c2259cab1884c82e7031c18b831b035a01f400982f92502188c149817304d609d4139817125ba00fc3bd41738c460c5c18d81ad0526051c03e850d04aa004c0a589c9090a1f540b989671306240c4a585d9054e0b4c0e8939c82e70a4c12a807d139212140a3850d07f6076453285d90bfe1efc3e187a50b024ae42908a7311ca05cc4994a7383b2051c53988eb054e0b4c8bd4a73843a153c4ba841912e1299603e850d12ca22ec13c8187027a00640758413083229947f48958939314344b489fb130a241410e894c8fab1f544b389831206252c0f885d902a23b923eac4850a461f5430145d38ba603e23ead1e924c10a4e0a3807d0a1a09541fd89e913ca25ec47d81d905521f544a1821d12c209b413788d102e2211c2918151000a2fea10ec2a903b2051c16981f1258e488c3d2870f0e364ae410e819f05251f5603e89e904aa09ac139896111a20b4c29190788f97031c03e80132502172c135827504e605c40da92dd007e065c3bd896114d62344423800517611dee23788db117620842ec80c5294911be50e831d08de208c4b48a7312cd065e40687fb0fde1f9c062831c818f004c063952c81df1d647f340c7802603bc09785af05f2162c544851b049a4a0431180eb032e104420c94930aea14e40ee8183054645448cd81c300320a9432b80fd007e1dec50e80c7241e1dcc04d8a7e832f004c077812f05f2162c54481970d9e0a8c32b82c90ac200e40d746cf83b6078c9d9841329b5065e00980ef025e065c07e919b00ea4b72180c959136625d44e48938832f004c077812f0b5e0be45418196825f162c280861d0aa614dc0978413052f07742ba4197807a162c2b280eb00262a2428d928107f6188c3bd85dd032e0a5c43587eb10ba50dc540429783fa49a4a2287d3233e204a0cbc0eb0b16146c2808623038a0bf418082a322a204bc1678a790c3a17142ad864f0f961f4c3ea87190f4a1b3c14b8a8d022a51140cb87f2951b21e493087ea9513105c1218a87809e15d2541d0010c66041a2eec56513fa205c4db85dd120d2a06647802706cd29fe43280c912d529e64c3897510ce48844754a6d929e24e4472922110c529964ad89c712ee24f44e4c68111930b4cab540ef8026) (q (ReplayFast.packedGroup 6 0x14642a09160906714dca4694ff2915153642688250a9a21423e9c051251d1f3ea4b94df10850dde03e922d06ed1ef65fe80d110e10dde0a583768aa317cc0a5437786ee01f413f8317063606b418880c700260c7c09e87bd268a15443e7849d003a021401e83cf089a112c11547cf8622004c09f8551009e04f43de837700fa09fc2fb80b70456172454185768aa3004c188813d0f7a4d141a4813f018e0c7c03e85f706ee0c5c18d81ad006e005c02d83d30faa154424e83370bee0e0c29b856b1571154618b831b035a031c9a2803707a61f541a4807d002614ec0b990bf24822a0c2a847bd8622004c09f803f018e0c7c1bb8317063606b403e862300a200dc00b87bd0c2a02dc331849d281e14ec1eb90bf0f9d1ef61bb8311002604fc0288017062e0c6c0d68037007e031c18f807d04fe188c11587bd159a172424e844b0ad214ec1eb87cf832e1f542a887d3118d1ef61bb807d0622004c09f8051002e0c5c18d81ad006e015409e80c7063e17dc54189ab0f7a0f5c3ea8ca718fa31dc5c880d10e3d1ef618d807d24121de685f857286ef0c4400987bd10660d2418b831b035a004c0638273016a1ef44b7803d073a09b403e85f702ce0c4418f813d027e11fc9a2806d079e061c28d952106ee112c29a86630af22b145748a170f9e02643bc47cf84da2b6457687cf1c023c9c9b88f2495db20fc6b647cf84da2a3c12287cf1ecd2b6641d8ad91d6a2a3c76e4ad990761de456c8a8f1afd2ba64a1892f15bb1dcc50e4ad990b620ec1098a8f1d812b166d58ac51dca02647864ac5958a285c2a0819f0aa92b161a488e527ba067c80347cf84e609b403e825512d2239c497886512d616cc0cf87ce92df0c6c04280810302013c028896e8f7b09cc05a826d00fa17dc18b831b035a0c440638013006e2b1409f944b0f792b1618b831b035a00dc18880c700262b141e9934502792b1618b831b035a00dc03e85f700261ef63ea87bd157326ac536ccc1012231f23dec6232a5a03ac5418a6d0b9624c463a94811915031e0098501018e2ae420a841b0846107c1998ac515b21ef418b807d159a4d5c331803b15761f5456e8273016a4e4256ec019250206d40b98adb8c2e2aba3decab90b1e105406380130f7a2b7432b8ada95bb2ae42c7841b082a0e5c0638ae88f7b2ae42c78423083e2b6400c8183158a106c20a8397018e2ba4211841f0032106c199841525024d6c331869700760a94166837302e602d43ea854f04ca2f643de8adf17fa24fa56ccab9158a106c21180c700262b6456e8aed26b6198c16687d50b16106c211803b083e10549408b27241605ec0b985f3141226ac66b8b9102ee3262576c0c700262bae31e92290c752b7656c8ab90b1e106c20a8397018e2b74574c63d0c7645442624add95b22ae42c780c70026195c20a8adb952e0a8a56ccac51572107c211841b082a031c940801306360c5c03e826f04f206b42f989ab036a00ec0b98acd0cc62aec3ea8c99194e05bc66b4acd862e0c4431e863b02020a72562c5871573031c55c801286e70dcc4204ac3956e50a2560c55f0c7a18ec175810127952afe91881e30c7a0b2c15149f3861e4dda3eac9f30faa23c255eca7d18dd2aee55b81250cae0afc31e4ab781fa03ec3204a9f882600642b2803b030e2a6c30b8ab7153d2ae62b9857107de4c1a55bcbfb171a51fc6284a9b8826105c00d8a9b10412ad601d8f911e26315466b900f1ac2288c7f84ab1a0d60552504c2f121a126ae50489ab13d12a9e10793dc954714d42f988db1042522450494f51cb5282650489ef0bae25824fdcaa313f614944cf4aa38a46149c4ce497384d225ca54fcc452552302254dc41116160882549c52323d90dce423883906e62092539c8db0fde208446388d5092629ca0c4c41903120f52548c6330c6a041a546c85d11ca02944124a89990a272476b88be8fab27cc3ea885c9503355c6a583a718c927ce540802313e52a063f5802710d529f69c3819d033e31ca53cc7fb03e21ff2539c1471fd129c646c88bb117e22dc34092c694cb0f2c97f803a944f0cdc40187ff144e2022515c337135a265451389ce842b22cc3f788d911a222ec45f88c3116e231c46688d505b6051c34084e10436095c10a49fd827a134607e84d093e71f54401455182ce006c29c89c9076e2b3452e8802876f15441db49c9994a32540b68b8e8fab511401487f2891706bc24589ca8fa7216446e88af288a0ae40e8855121611f2ea2291ee8ce719cc401477d8fe6001c412475783d251da2eec48306b9174e087811528e1153e42e94e1191d122e4f5890706e62682063c671018d0ee6476898d10d248844d0430398a2067c610417391a222bc46583731185031e00982f92502031c18b807d0f8605cc20a841b083e162c2b5858726ae0d9c02d803b02f616042e989e9135a265446888fb0f3a149c0138b8c82e7004c0b9803f25b905ce063807d02e627ec181831706360ee448281ad03561524203c02125610ee6063807d02e627ec181801305f21f0c18489b5080e1064a499261133e0d9c5b294888613009c2a792b082e7031c18183090f521adc3ab87a1007e1f2c009885707de0e743d2814700fa143417c87c302e60c5c18d92810a020fec24585dd004200ec8178193138e0ee42748a708bbb0e740a38e710356) (ReplayFast.packedGroup 6 0x2bfe227801e95fb22dc8fb8a1695f71f3c80c882c95df173457a4acd80262a5c09f4a098ba2129c50489aa82bf031c0af85df02be031c5668aef01be0c7a577c07d04f214ec1a38275063e128406e8246959b057c063831f04f2234413788bb00fa236c2ec8a4a95732a1c304c6170fde18244104aa390e2211441c8935014a21a2422c00b1d6e21144164a878a762ff44a688b7126a24cca21852718420a245f54a839f3e0cc4461480ba8860dde04c8c4882bf057c0098311027905f67008b4d12f223dc0c5891682bf05f4063815f06ee25bc00f437782be031c4b7880b04d601f42fb822b02be0ddc075817d0636031c0098623016e2adc07e84d102324b7418f92d1007e1d848c28ab914da0cdc1bc8559010a1d1c0cb884706ba2794002830a94db17dc55c831f08fe4b741c183d1002e013c93e8aee9417210c466800510111ece05c894d105a22dc472893f10c6559c15a87b290674064438480b80fa0ddc13f922d0295148e29b880b119a276448b89d70a463f3475e8ecf03763462405cee91b462d347e68ce502de1f460dd88b28d9320b4421881b0f5e21421b8c82111a222dc364885882bf20cc1b8815e8f3b0244a21477b8a76007441088b7118652243f7800718a5192e32a85ca82bf031c0098833063e11fc96e807d06ee14ec00e80eb02fa152418d86230bee09fc325822b0b5e1954268877b02be0da404280210f3a21640fe88dc8f3b01f412a8871063a2ec419880d1047e213c40d87d110a11dee0be837700fa09fc325822b0caa004c41992dd007e14ec00e8549062e0c6c3bd464b802620cc96e807d0bee0ddc13f80c7063e12a421a847f007e14ec00e817d0a920c5c18d8623281e02cc541864b0ef749f42b481970ac606ac01092b113ca1d1c46c464b8bee14ec00e834706d20cfc41088d11186232ca7a880a867f0c745d88331047e4e6c11d8f5b1e720cfc7a0436992d225544b0886512b625ac33f8a0a82bf01f42fb803f0a7600741a3805b032e15ac3bd815f11a2192c1ae89e50f3a0da2419c37702fa0c440638013159a2adc32a813f00fa17cc0a5827f045602dc4d5853b003a0d1ca078a8700a229b4551861710663152543c07d0be6052c13f822b135615dc027857114db4d6c2ac88b10faa29b21bbc17d00fa0c44009826d04e60ddc5668ab71356195405a8af521821164199813f0ab214d41b38051150d2bd62fb8af315ea213c4168843106216d43e7852895eb2bd44b4892f12ba16d40548ddc95eb0314707911302ea40644314af393d225844e789430b6a525c294437784da01f42fb827302fa031c00992dd063e46141bb849d003e02e43908ac313d225844e789430b6a02a42944ac3852625a4497895d0b6a02a46e58d7508e237723b0c3f526891c862fb8847109e20b44218831143a16d42ec9009203611a44744377802601f413685f725ba461401f827302fa095418b93bf030e0d9c8f88051009e2ddc1bb8847109e20e4412882d108220c4414867f0bb20cec7f382af05b6071c5b9872086ef0c5c03e801304da17dc0be93bf06ce4b740c391f116ee013c02880c7063e11fc8c2803f04e603ac12a8623028a0ddc50e8ac312d22554473890d125e256c33f833b1fce0abc0e3876122f606e47c584bd1ef12b0e00992dd230a2874063831f154e1dcc06286150fa7391c0ba93dc86ef0514001827304da01f412a89e912c2250c47d891b0cfe0abc16d81c7061a2324361897b01ae3d34052887282fb01f418b831b0622031c0098623035a0ddc0be90bf245a2b0c2b5856915e60c7c13682730a6211fc09e92dd01d603f407d84d1268a016c3318b250c2a2bd40a28af7154e1f4a57bc96912ca256433f8fe912b52a9e1a48a1d0ee603147238dfd1c622a9c8894af58692211c41c884110623d1c19d87091c292b0e18b80c700262b3456186630c2a0c7a579c0c700fa0c6c0be90bf0a7648b41bb83170026188c2b58569063e0d2423f849d241254b407580fd09a24d1433183cf0b9a09ac55c8aef95de2bc6423871f14392bbe1a4814515de1f4e4f489e113821f4c4d64aef828a28745a1829312d225944ac87d38cfe3fa20bec377062e004c0be8663159a1344a96417d86ee0c44009817d0fa62b1655b813c8fa701f413985cd062e031c00992dd063e185424e91470a6a47c40c3417d8b5e0ddc18b831b035a01f4063801302fa09ac11185f702462adc07d92dd063e461423f87d31573208445d88d129ea10ea3e9c07d0a1a0954771874713d2211c4b0897b11f60d74301814505520b4c86a4747a5ba00fc8c285f70a6e121493e801708de065a242c03f230a17dc29b8575009e005c3bd819686bb27a429189e482fb01f429b85af062e0c6c0d685cd0fa62ae400e8ac513f63b8c03e825515de12140be860313ca26744e3884d0f7e002c1ff874706b91216242848f13292bbe1a489e9133e213ca42800b187905f6577898f127a23d4a6a815102f92bbe12a840104392b1603e82551042232c45788db11b2522420081d30926087255cc0c712df127418f47d380fa173421a853706ee0c5c18d81ad018e004c18f844b08fe1854928849d228e00743e98021007626641ce896f104222bc45b948911861fbc0e9800725362fd41078c2c92df007429b861728864bc44198c39189230f46068c510b5a))) (q (ReplayFast.packedGroup 6 0x71414984a7094a1284a5f8347066a17343318549049604fc93e85f7007e015424287610ad205cc2b293ef2aca036c010817d06e60ebc5258961132a273c4f28b210a420a1a1d7cae915b209145478caf043251bc4ae4373818e0c7c253801305f2057c12585f7094a128419a834710aa273c4028a4a8527004c55b92dd018e0c7c1b9849d0946004c55b82f902be0da415181c501f603f406480eb0c46014402a824b0bee46142b484850a1a122c14985d3108d0a4e134840f052623ec4bd891b05520b4c0c583ae881f25844738953121a259c4b287fb12ba0aa416a84e1099a103c8ad45d38bee20c47a387090875164e42388310afb2c0c50e448b828e122a1b9c013156e0be40af83690546134407d80c9018e0c7c3d080510032153c25485c306e5153e24f85690a6a061c0b94373818e0c7c25480b9228e00848f8856900260be40af824b00a200fc15181c5018e0c7c0b981870a3613f430886630a9252cc1b991bb050e122e0a287e686e7279442680c50d0d0a1e340857d23761e943fc92c70ff905ce028805503dd03260af8013159a04dc06486ff054503260b980c7063e0a1c251849f066a004c566813702be4d1418c8369152203241b983cf035e00e402785750632057c56680c7063e0a1c25184a701924d14009813702e60da45488373035e47c40c1849f066a0f3c01c804f004202dc93f82a5049600fc1a480eb217e13f457885cf091640642e986c70eb2153c4b089eb139e250c2db85288a9f2a9c4ad8fe712a9122e4398aa710c90dce251849f066a129c97f8b570ac21a6400e8085059f15ac02d40c9818e0c7c143849f094e004c1b480b702e62a4414c80c9059e007c1154369859a1342064d345018e0c7c14384a3093e0cd41e78299054a05cc253834901d6188c54880b7007a0b3c24583730a9e08ac2d781fd0192029ca244173818e0c7c14384a3093e0cd42538013159a04dc0af824b268a2adc2fc91f30b860da418c82cb0cae0b0432c861b079e05cc297857082e70d2401e8373016e00740b9808504ca4cd43ea8bfd26750da6063831f0946127c19a815f05460ff40378b5706d219542b285930c350da61fe85c3093e128c25386630c224eb41b443fd83ca076c02d4369830e02dc1a4806f02e60dcc419854e850f004c566813702be092c9a280eb018e0c7c23f8623050e0da43358ab714be0a8c03791f30caa226c1fe89e910e627bc4e088fb14fe26b252fc657054119ae1b482870b5e004c566813702be092c1a480c7063e11fc31186ff22a20a8c8cd82a50cae03f42e585c90942127433581850306146c903853523e20dcc2a7848b0ad6137c24282690f7119ae063828700262b3409b815f049617dc37f82a30cae1724225831f093a12849a28349003a14ec232831d14be23421b4c28700262b3409b815f0dfe0a8c16582c30b950a1e0af8369050e15c425ed35b03ce454431e428780262b3409b815f04960da44d58ab7018e0c7c23f8623050e27a44b0887313de270447d867f04ba050c16f84ef056a19ac3ef87e50d2645ec30081c50a3612f49204287959a004c1b4815f026e0a1c37f84bda2a20a8c32c863c850f004c1b48ab7159a04dc0af824b0bee4d141a480eb018e0c7c31183fd079e0f4c037933d006e45441518183009e0a94904828709790ff61a485f7143a26ac23f803d16022bcc3ea804f07fa241443d802913690ff601e8349143a2bcc23f867f04ba2c2c47a885d11c223c448484ef02860b6c1fe84dd219d2c2e1a48c8f16165384252829310352c2e0a182b50052269c48989b909de0b6c0e38710960325a44ad896d10ca239c4ac8a7f8cfe13bc1fe910e86d3004c566813702be092c2fb9345069203ac06386231602134437f82a3054a0da4161822b14fe15d42b1804f006e0f4c3ea8ac3143a2c0c474896896071dcc579cc7d04763302561c87313d623ec91089ac94ff0da4115809b00262b3409b815f04961bfc15182c3054a454458084d1069203ac2b584850cfe29fc4b0887313d625ec48d88fb04ba050c26f82d3038e514a53fc34900262b3409b815f049617dc37f915106d20a8c161856b090a08ac58082a509a24d1407580c70c46287425e84650b0a23a42ec8a6b847628d2474c09b10ca25ac4738a7f244216c44ac895d281e0f3a25ec5f7069223a44a9890d11ce062c70f84bd1c3123a61a485f7143a12142ec8721a9421f5a242c5f713d225a44938985120a28740c587730e12387a1b4c15f159a004c09b824b0bee1bfc8a88349090a0da44f4894d12d2261450e81f10ee628d40ba4485959a004c09b815f0dfe2c0426880c7063e15d40278485094a128429a80bb030a4caa242cacd002604dc0af824b0bee15d402786ff05462c04268803f268a0d24063831f016a186424e8535030a11942428a6a8c3317dc30c43698026057c5668137049617dc58084d10dfe454415182cf0692031c18f856b06d242fc0d7904521b6422429d80e1093a1866474872086d3004c0af8acd026e092c2fb8b0109a21bfc8a882a3059e15ac02d9499268a0d24063831f0c46152490092ff164e1194908861906d202d438f801d093a23a65618af286d30d242fb861908fe129425080db06660da442a88e9127e16cc4ed46ff837e1bfa580ca91059a0a8c33181bf28c92b3600992dd1599) (q (ReplayFast.packedGroup 6 0x121429a86530e8615243a3861713f6510c5578c0d18422fec0b5819d0f421d8428187490f46213c4188693047a4b2a3b0c48512aa1d8447647a1890a259c4818761a86a19c456047498922140c3d486c30116035a3a3c0190a6a061c45d88c310421fbca4488d9000e409c6068c2d0f5208ec3618e728e87006429a8187035e1d0c4618821115e1fbca448859000e008c5c64743835e14d400c86171dc6510c55785d313f630346108c5103462414476890311ce102c11e91ec8ca7006429a818726e60ccc38481af0ca61f5456d88c32a2a0882384c0190a6a061c0098561276a159432c81ab2a9a02d43bd88710c32103c3724369a29e02e41b491468d0f2e14abd8b8f172203e45c446738b8e02da329c1af104a208441e854f0fcd186e37f813e8c331f3c57d88628b271f5433983b724e9153e0138c8d139112f60098497097a11e227eca73119507f642881fd1035138605780e2897b12f400944858026052c24284bd892e3bf418f448580264b840a585f1156e0bc4125826f04d602d413692630bde48d41b9831f077211da237c31d0c2e21c4a218b8d170645f45c0440f95be294433143b987da0d121b9c53b092a11cc2e680ab848e031c45b40138156004c09d952d26ca0dcc1fa936886e754b454b813c867f28b47d891351db10c061158847109e20b441c8851108216cc19d8a2d1f610a4e14e82bf057602d210ac26912ae494a0b9ca492885057e0c1818703d614d2064c0030016001c45b87dd0ff1031e0c3822b066a2ff45418a2d018e264442288cc818f3ba4ab38fcd06aa230a055c01302e62adc17c815f0526092c01f80ab05920a8c0f181e5038a13449ad8a2501f603ac063831f0c46461483f80c9094e128c24f85c30e86122c29c80b90602065c8a384090042019c34a8a711456185c50e9511288503260098173156e0be40af8293049641fc8c2803f01560b2415181e303ca07142688a2526e64d6c07d80fd019203ac063831f0c4614dc10a8655035e008408c927f265617343a1848b032e1274180840900ce1a545388747063a185c4b0835d168a303210ad35b05f20b2415181e30a6e092c0ed81e5038a289418f90970cc64bfc8a3809b11de0dcc00d833f09420ebc57483b9119a236c2da82148773006c515846f144d0cfe00d853701721dec21a8747067e25821b9c4a514d90a4e009817325ba2ada0b9c0ab018e0c7c0af8013052605cc251849d016e49fc2e68373245a4fb457a92dd13550dce063831f02e61274251815f01560a4c05b927f230a103a0b9c01301920d1c14980c7063e05cc24f84e100aa01440af837327da02ac1b88a910ad20ee42e5844f24fd0ee600c90db0a76425c05a877b0e8e0c7442387bd12850dc625e857282e7057c0558293016e49fc063831f09520d1c06480eb0026138409b80510496006486d83710bf213f43038173105a24fc32988b682e702dc3e7817310e253d441043718156057c14980c900260d1c27080510032436c063831f09520dc430d85390ad212f21b8c0ab02be0a4c0648013068e1384028801921b604dc125803f016e49fc063831f095203ac308801f0b9e065c0d78a91059600847ef82a3081a071403386b10d6641ec35f83710f9e21c4a86885886e320b449f8863116e52743a442938156031c18f815f094e12942508293212e49fc00f85c9292227cc5488373049626ac1d74293818e0c7c25283470942129c05d8373052505ce05b87cf17fa21c4505885909b20dc2055c17301d6031c18f815f07720d1c928836d06c60dbc25284a3016e061ca1e84650b9a02ac3d98af50f9e32bc438846b10aa23321dcc173018e0c7c0af83b9094a128c24e8485081e119611582270cae1722207c15f0026138409b824b0b9a18621dcc15f002605cc2708137049641fc207848502e6032400984e100a200dc063831f02be4fb41dc849f066a153c0838299044e11943ea876116ad119600c80370b2611943358ae90f9e32ac638454f818e0c7c064801302e6138402883b9093e0cd40af93ed081e0064242803709820f443ea859308ca153c64e866b90ca239c4aa895d0ff6103405384d9000e44e22a7cc7b013231e2270c0c9018e0fe41e9c4c12aa50ee600983b923e6057c9f689ab081e031c18f84a9090a05cc0648037003236ac1e9822708ca174c2708dfd1c622a946bb44e189c2153a2e9c81b104a008c3f3454f989a026461944e181a22002232c59318fa2e440688c7687a70a6452f8659020e116455083328773103c063831f0952004c0af93ed02e60324075862305f22a4496e927d006e00643b085690a9e060c2b185350546065c1e9846507721f545bf80070b2512160b980c901d6031c18f815f0026188c05a80b7093e113c1b9822926224fb418782a5058e041c09f863d0982014402a8569006e12142b1943911d22b0c3ea857c881f05cc06480eb018e0c7c0af80130c46129c250833506e64fb414980bb29224fbc29d83af14122a4496e927d0b9200dc3b0822916ae11944028ac2875f129c9f7853b149627a44b0899511a213ec29388231eb50dce0af88b90be50a4e063831f0942129c9fc85cd066a057c00993ed0156287452583af100a2822055c5cd13d2258443989cf128602ac143c5b50a5105ce06480c7063e057c0098ab701f613441b482f90546) (ReplayFast.packedGroup 6 0x12f400980a50046331426d822b2a7a125418f810d0c7e194e262941d08a5043600980a50046136c115953d092a0c7c25e80190ca6043424285c30d2e14ec2a485870e8e185c4fd92f1155e1b060ce8bfa89b702940118cc5097a0064329810d0326121430984db0b86171c3a1853b066a02dc38a8b4f217e1f5420a8abd15120e5c646944710d5136e009810d0326184c0528023198a12f400c8653090a18f431f9249059e136c2e486e5098a105420d839689b7126418f856b10ad0b3e29c87430bd64e2a011c10d097a121400980b509b6008c16786190cd6007c55e8a7d1b4e06946c0466b80320eec29a85030b8b061c13f43bb80fa12641dd42cf8046136c05a84bd003212140098495063e0b3c22d8333078e1d0c03e83bba82a1882167c013092a0c7c01184db016a04340c980a5097a006424286130e8601f42e081830a72489c2f5863b07761312011c0b5014a12f40098023092a0c7c20a841b072e0ccc262845b059e172c32b90492a5a1902167c013092a0c7c20d8415072e13142e0863f0c760b3c8414023816a04340c980130c32008c00f85cd157a1264ac487d48047008c0868193090a12f4335825b016a186442084db00321714187831105d60be40c1863d0cc615643ea893126751716052813c89b7029426d45038032057c29d81fd90e21dea086c0a5021a07f426dc313027908d605a831f0822114438493b51021043601180a5097a0064242801311ce23b43f9885d0efa096c248840d09b608d432988af03aa043404d953d222212543ea831f08361d0c29c928a821b22bc10288ed0456140c05388f70b8a14ec48285270219140e5d98bbb176a2ee45708bc4846b217405a8a8d11ca2f145db8bbb176a2ee458382b10a8208d40f8926d20c5136e00c861309b622bc32980b51009136e30985490fe623b4206849104b61df400981d509b608ac04d953d2222035c24a87d50d820c7c3d2841b0a06240a309c0130caa007c9e08563092a562226dc8ed0efa006405a8a8d11ca20144388bb717762ed43258605179107f601180a5097a006400981af03fa06aca3d80b5062e19640c1863d09b63df454386170c25136e009864b003e12642f586e529b6187a011c0a5097a006424584850c4620c441c87e71036008c41281af0a9207f441682570562136c0d5947b062e196441a818310a20b4c410867d0eee075483444db838a078c0ed81e710421c7c3d5884c83fb06bc16181ab062655340ed871503ce04e400f93b500b6113caae402390721f9c206881b0032122c01181fd0ca6208430b825909b5194e139815f0306553438a85c52a7907f63f3881b004607440c98839081a006424580b5105a194c30b882103fa060c188831700fa04e4824884f007e20d433f80670d2a4b1a0fec31903ba41247a3883503e232a2052c4bd0032121400980eb03fa01f424c831f0e9202d405288310fce206c416825705621e6c0c981d10046194c30b88210d32060c0c381dd109a0c6428d88290d020b6c848911f0c3215342e0840e8f37029425e81fd0e9202d40098499104a1e6c0d791f30caa2042052c4bd03fa1d2405a80130932006424280a50f3647cc3d088110b8218643d1481180fa0064310880526b6436c29c4805803223b4472877d17f91e8e32a8605035e061c97a88ae8f43004c24c84788f37004c24c84bd0b051d2600984990b8647cc2c1c5eb019352a423a40a589320c7c1fd807d0032122c0528935125e218c3fc80c904b6008c26dcb050f45029603e80eb0032136c052886900461ffa052c499063e064c3ea841108360abc13080b507f6122c2c18491014a001c01187cf0fba544c4368879046a08f42f590a910fd029615780eb0fd6204c40380a50d02210453c81011022134c27185d3a16a044a26dc2af04c202d400c85d30b06194c00580070fde1fac0c180a5038a136a329c7cf1702083c5be45d3855e09844aa88690ffe02940e884db962621046368235212107f607584bd0032121431186530e92136c0af818703d60c5c139851b035602d43cd81fd133e20e44aa88690ffe24d401180a5108220cc63641fd890a12f431180eb0ca61d2426d801902be09cc0c3851b03d60c5c0d5879b03fa213c40a887b0f4225340e8915283fb121425e80190c4603ac329874909b6057c12a8273030e146c0f5831703561e6c2c180b5091619fc2478805108a1f9c2e9882d03a2232441a810110962cc44298a9103fa16cc4284845800e1fac3fc80a5108220cc7008c6d033a35fa420cc711b0606746d04833847608f44b9458390621fec432892f014a160a402c7dd0f9e123c33f848b0f661f9c40d840d0f451f767008bed033a2e0a3e7cbf1182e06745c347b3847608f49b0479b816a0064473890511da2a3447288250efa2ed45db8bbb042208ec3cd44db8032122c46d88bb118620843f788590cfe09a4003840d0f4622bc26d81ae8f470ad40e8802300d62e0c53d8b8689b715249ad855d11ba231c26d82b90eee009495747498ca612f400c81670c2e14ec55787490f42149c43487ff004a008c4c6947511d91e8640a887b004a008c4da947512091d864b4852712a91d2625e801902ce14ec30b8aaf0ca612146108bfb033a1d243fd886511ce0094a3a89588e9312f400c81670a76185c606944304762cba329c4bd0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x451a11ac1af276a158416581ab2a9a078c0e28313004639c425e80570a92064c1fd850106e24f2c09286330ca61af43a18749046a1fb440987f902820b5c3408782846b008c53185490026051c11a82d70082217c4858923122a0ac412f90cb223e149448842358046004c31188a5110e225c34090cb046a232429588888e931dac0a38749114a2214443868105aa1e0e12f82a720ee15fa3b5c7ed01da1faa3a4c0ed28a11d0e44587fd0082243a35ec1af0ac20b2c0928313279612f435e874318ba344c688828910ce1ff401289748e8755343a186cf01e91d0e5ce8b9b17560a24a3446bd9a062e540b68d008ca722043f788b3118e236445b88bf10b2010415380ed09ba00948f746338026006c865857486e306bc2b082cb03560c6c738848506e1136e07a8ba6890b008c31a863302110a4e0d784bd0ac1008e011865300260a4c18f842109b50a4e3298293090a004c24c874282231af4361907b0f820444431887b25e621ba3a1d40925ba17d2059c6bd0f9a41ec0594653852604ec00980230526105c33990cb27b6194c26080fd24fa2bac983857326b6371401e4673863e126c339464d876e26a2059c10d0d9218642e480b701661934417810f10dd19367748da31d42066c431887d10f616d4326465385264b743294673810201fc0f492628ca70a4c91986408b8f563433145838476215449f81f112f1011638f80448527004c011829300a213f6338940889a336046d1934d127d02ce05988e4897b0b2c5bb42938046014402785768167209448387f111ed01167a38e008047121400984bd0046126c18f804501660ee497b847a8167011400980230936121496e91da808b004c011849b063e011409d83ef10ed029603291bb0d6226744eb89b30eaa1e0a022c013004612f424d858315d6170c9078ab70176170423b902b08a5008e25e80130046029416280b3008a01f424c87490b860c7c662863d05f2492403a82a281670b1405981230456171c2684045897a00640528361030e182401182c5040a121419a804506220c4c17c8229044e1c5c2fa801f1576190c4f9803b169e07bc45d9489286907bea2189fb0b2901160118ac5097a004c02281ef063e0ee409f41ef8ce211d2022c4bd066a00640528361030e1824102804503de17243218633052630bc6129443182e2fc40cf88c3119a1504194930e86c34f7c9f8429383de11fc2808023014a0b1410284bd0032122c2428623030e0a4c11382a30b2a194c3388569068a1bfc1cd836102720f3c075811915ee13f47008c05181e4e846048b4b180e15049a3465393f60da22cacc2117f630e462885412aaa2b845c6811917d50da60c388211176236ca44826906d10a4e00c818708fe140418d82550c2a42fc14988211176236ca4483698f663032149c87113f6023462441ef8046029434b89fc808b12f419a8023014a0b141028019090a152400f822b045209cc9ef81ef024a4a4c07584d1008a1d1c30b89fb1015011623f80190916004c22e86230ab219c42b4856b068a2bdc02d829306d2165430b8a190ed601143f74595868a00641b0943509fa164604c8c0a89fb08f40b78b1109f90da65418c25184e30ac6188c2d180610e487a429380320a4c1b48a8317390da611e80991a490a4e00c8d65175a356c6a68d531a3e185c572421598be318c11e8c6883df046409e4189a6b6156401d40a5804612f400c8485002602941668215156e0be40c480b906d20a4c2e686630a92164418f958d030e09fc15192ff0b1207bc3a3856f068a091a2c8c01914ca164413f840f8a6a0d9a149c4990b0506260118215156e0be405282cd097a121400986e50312198c207809b052601f47be42938a9200642c885350e8e185c4fd8c53052625322c8c5950b2217141514293803214d43a3861728863b7c6298c0d106624ba0c4c0130046085407e93fd014a1b9424a8ab705f203ec16684bd090a19542e08293228e06bc0c4845b082a136e1a2847688b7006429a8425030e2a6c4fd8a9e852703ac16680190916188c08c845b0076106ca49850d030e09fc15181c50526185c438944313f619c40b994ef1819116e00c848b26b606b40ed850d0a6a07140f182930c2e21c44fd8173181a0efe85b892e852722ec45b88c9117d085601180a5059a12f400994290526049405c86e5027a0be432084c507960efc32a89f300750486410821511b5029601184bd0032004c26880a5092a0c7c09085cb00fa0a4c31e92490bd601d430f818329b50a4e1758293261904860098495063e134409083cb0c7618fc17c829287971254329412180261254090845b2b1e0cca052c019002602e42e78123261a0c6418b863d03063df455c4023897a006424280130046008401c8037014a02d426d86730b9e0f2c0f3855d083606b45a7831f062e126486d853a8797186405a866b038a078c1e546738026125418f83c92651136e0528023006e00e401084bd090a004c9ad82cb0abe06b40e281e303b60f2c37284110ae90f2e29c80b50032186443888211176236446187ef1482096c20591ce814b008c01b8039097a029432185c30abe521c8a686730e29029600983cb0e9247cc0868495063e029496e4215892608521e5c013198a18f492480a5063e1b9424c810d816e172411540a5879610441fe931c8047) (ReplayFast.packedGroup 6 0x125422b424780261e2c00e84d90d1a14ec117845d066a091c45b88db104223345fe80a90b6a523c6cd8dcb23a6371a123c013048e1366a54847302950d6e19a801d0a761864438948f116e230c44088df0f76233442c94271f9a0d6c520814109e6473426c912c8f070c7c372849b26350f2e86083cb0dc91dae27981348e4f004caa6826b267229a411485f1058e18f236fc21928dd1b3e19987e88d8f23dc48b889912ba210c4ec89dd055e071c16e85d70cfe435a2a9c887125e24fc416850f81822152183c22b1272256414389b48083220c02087f283fb006c9318417281506a624a849b016e08ac30c849908ba498c29d837310e222ec0a9c50f0a51045e24c809f8bea5022019c013013e00cc076c49729ad00ce0fe809f005e00cc0f280130666054c03c80ed022e06a49d6801d062e09cc0d68307016a192c98a43078352054c00e80ed275a09b404f827304aa07f4017803300f2045c00181930026117405b85cd0c320c7c23f83070a524bdc287ccab1b7636d46c18d6d0bce3642183c02129962564418892f09ba0ac43d841e78bea11f20d4c1fd013e054c03c940b0025045e937801281db07f404f815300f2004c076926f0a6903b60fe809f02a601b40d4801300f24d6c18f84990a76060424d802f092a043430c85cd0066156ca48847f0a36000c01080232b1a27cc9ab8f71157e0a942b480ed127a221c49c894f09e21e5a076c333022e03b46c28dad0422371a08bc83910d24a844c840eda89a045c36386cb0da61a4c0f38899122e26f44bc804709e203b4a8d41e78652079a0d4c56d060d054e0a9818721b6029418b807d277e4d5a0a9c1fd013e054c2fe830700e2004c0d4926f0a7506a60fe809f02a617f4183807100660ccc01780130a1e216446188c703520c7c24a8499093602dc46683691042029c1948dc2835307f404f802f02a6143c42c81430bfa0c1c038803303ca004c28590bf0ad615240d486e50e4d143e04f85fd060e07040fe8071005e0794009850f26b642fc97f831f00fa1b9424d80b7021a1864438450f83fa027c038802f0066004c18f8495093602dc438861904564ed47c24153813e054c0fe809f005e00cc011801309fe017418f84950932126c05b82350a76143c4388619021a08ac7c2935b2769143e05b833310b2233441088c3118e029c1948dc3177a0d541fb8dbe83cf4bcc4da415383ca0e149818082814b061c86d807d0a69027e011809f0366015c0098153092e126c00c850127b6126424a82350a7618242a986cf06d24d6c0f390bf014a17242ae8577068a0e5c1b8867117362e845cf8b9717462eac5d6835102de151c28746cf984206ec5d345538026054c24d8497003208d430484990a76008c04f81b300ae30345cc837106d202960098153092e126424d8019046a14ec24a850103fa4d6c0f390bf0ad217242ae863b0c7a00e450d8a9d06224c6a04fc01302a6125c24d80190932008c04f82350ed614ec30480a518190da64fd9488813f004c0a984970936006424c8023046a1dac04f80a58aa61c244fd856d00b20c1a04fc76b0026054c24d8497003208d430484990a761b3c28093db092a11fc0fe80210326008c22e8c39013e0da401f805907ea0fdc2b68c45187a1b7ca0f839d073e0e940528a2686d3076c0098153092e126c00c82350c12126429d8c2d08fe0c1c961856d06d2024418e409f8c121fd44888917124e20a445981d5081a099c04f91108ed7004c0a984970932126c00c82350a76008c1ec8059060e22cc531870909b50c1e96483070cea4d6c2b847099222249c29388b28d9f125c24d80190a024f6c24c82350d9e14ec30483d918320d1460d46cf892e126c00c8499046a14ec3048c210aa63b1c5f74553919622cc2b69488846b125c24c818721b6563429a831726ad054e0fe81930046004c22e82350c864d6c16587090e92154c0d981db25920bdc0d6920505d219541ec90cb0c8252a429c853509562c3c0b385fb0d9e1daca0f87830b763d8c0a98f7e8f073fe40a98fa88ed738042dd8f4902a63c92367c6cf283e38042dd8eb88d9f3bc476485bb8a8e41622a9c0130aea15cca9590cb21ba154c20886cf276a06b20a9c5a1042216ec0a94709846a4d6c01180130e121d2496485752a56432c064474993da0162384c23526b6004c188867513e615cc2b8865505de432c31085f5019118ce8e68669114e175c44443599752357c1ac8d4a846b07f418f823508364c8c01c82c90b0e06b211ac31f03fa008c11a89f30c66104402c92c90ae91af631d8a1b0c7918ce0fe823500720b240d681db063e004c2ba952b097b0fac23d4235a70215820fec023035e08d42ae855f03fa12f418f845100b215d418392c8897b07f411a81af0abe1af42ae8013092a126424d801f097a0434aa68f36897b004c24d80190932125405c84bc83fb07945bb86331e6e0b0c0fe46bda27e004a329c473063d18fe9ed83d08c6753e411a44bd8c9614d40c3877b0c1221c4045944283fb06bc11a855d0026140424a84990936125c00f80bb0a6a186425e9289030e07f225ed3ad00320c5c5bb4235846a4d6c0f3947b1e6e18f431f84bd0ad20e5a25ec023020613121b8ca63112e201c0208914846b06bc2b082cb03560c6c25e93b5002608d418f86e50932126c24b87092636)) (q (ReplayFast.packedGroup 6 0x125c28093db005212641e38495030606148f8958d1d4612f457c85f5050d02ce2bb8013004600cc055804b14760f2c27e835b092e14049ed802909320f1c040803d01660c3c18881852b1a198c34b40b3806602ac009802300960d6c24b84fd079612641e3850114764f6c0148081007a00842b983850aee125423f80b305460614160958d0d2f18ec335c395079d02ce00180330c460c5c12a8181053a42fc07585490ab21b2405980d68053125c24c84950a0200dc00c880502be061c136958d0bea0f5c014828713510d6e18f8641098a0d6a320c3ef274e1d2227ec3cb009602ac0118013093609e422492390e92531c2b984c585d252b21e5c0ab009628ec0098307016a0f2c224c0ab056f008c00986750ce20adc18f43cb806602ac13c8757006e008c00983070e920f2c26284490c6e1b94a6384531dfa053ca1c83328893008c31d8105058242342248663256648da262c01322960f2e05b80bb04ea4c42183c4952a75012e009804b09b2126c1838495016d0c1e009804b09b2125c24d84990c8218f40118103015600cc1e583c709fa19a418384c500260e5408b466984da4ebc0c2830f0b8d13f600984970936126428080ab00664bdc3e284c504da15dc1fa8395030600f4339801889b302ac0118013063e13641878319062e06a45038184860f052c115803d050e13f44bc4287807a052c11583070052239c482828711c900a60a5822b108232ac4978865005224c227ec8f7127e25740f88840897b00f447b886f135200a455e404b804602ac0b380330026117433a8671275e0adc18f84950932126c24b8335016e08ac1e384bd0a6a19ac02f84fd07b215bc2f3850302fa200428b804b09a308ac2688da08bcf0fdc23e44fd89fa004a25ec0130ce212f2281cce719d6338c6748cdf0bce338227dc18509ef14d425ec56928110f1e115831b03d207ac28142b78a0206a40e9c58f03ba12f42ba41a98a0205ce0e780c8825f04bc0c240bd8cfa19fc50040ab8026008c055822b0e4e02f411482c7262218f4338817309360c3caa681cf078d05ce8a5931a817b02ac115809b0e4e553401180130622095403e827525ee498c0b981cf27be06a40e988bb106202f418e41d3828200cc16e8247118622bc46d8821091e19fc06080d30d86074c18682b70552237431a88be83a7074c0e388d90ad622ca123c31d17620304198884f107208fc11d8728835322040d48888839f432c24b80ed063e016420f81c30ae906a613a881d27be223c18e800b176105ce055801304ea498c011872700fa4bdc12a822b0136188c0b984f70352220445388ab111220742eb84ef05be19a444b87df21961afcac9888e835309d427884f3139a237c4b68853219603049ef84fa82e702ac009827524c6008c393807d25ee0954188822b013655340198623048e05cc0e7803f038615cc2bb8385219610549ed860927be0c7c85f849503521af40c48559229e03ac9b9945b07f2147c3ee871f074222ec4aa895d0652266a0e7c62301561c9c115809b04aa01f413a824702e6004c9318317062200cc36e80eb053a13645a9831f25a211fc24b81cf11be25b442980c10639073e0a082e5239a04d43ef86bf039e0304a6e80d6839f20844128835039e0aa438842478156004c13a926300461c9c03e92f704aa08ac04d80330c46220c44088a71156222440e81cf0bae0b7c0a284930e2241f415b87df11521a4c35f86972866034c96888a5048e290a36ec173026649ac16e896c82e71b5c36d86bf0fc64734501896d10a6030424980d2815700cc00980ab01da125c18f84190076107c2b290cb072e3bf492e86dd06d605cc47288b70ff2153c49c41738066004c05580ed092e0c7c20c90cb072e107c2b28efd24ba1b741b584530ef6008cabe8575218a2cfc097918b0cc606cc01d81730d1a1bdc3c191f702da30423c1ccd92022358c7f98a231f251dee01d88f7119a20242a789a88def38dc3468c971dde3c5468e806107661bda346c5b7292905ce01982212886026462540ab8046004c055817306361a343bd81ed00360c7c9ed849509364c6c3048bfd0aa51dee3468173063602ac0118013063e4f6c24a849b2636154c24c801d06364c6c5fe80130a724bdc1b4847d28120fdc7e685231dd2077c505468d82e60c6c0558501078d17c600d817b0a5701cc121435b8ae610542bb417381560d6c0b944d9806618f433185870ae210442b2435b8026126ca5483c700fa09fe97b847c82e702ac009827f02e64c6c24a83c682e702ac13f8023002605cc1ad833505460f1c24c81a9077613641a283f70ade15a4291855289b302ac13f8013078e126400e837308f90f1e00994a9063e11eca6d8671246d0eee16686bc84ff01f413f435b8f2e004a0b9c0ab002619d40b9879706b505ce00e8571077614dc1b485730bfa17d433586090ef605cca1a892e86b719d418880ab00260d6c2fa92370932162c18f435b8cea0c4418780230156004c3118b3f06b6048c14d82fb048f15b4a0440ab80261a3429d84d9048e0c4433a82ef0ae615dc20a87830dca1e2c00e80aa848f004c123852b0e260f1c05c452b9f5a00721e3c013092a091c29580b5078e114a22dc4170822105422d43c780261364199879b0be21af41668663078e4f6a3cdc4750025091e00982470f2f) (q (ReplayFast.packedGroup 6 0x4eb2025c345030e012c02e81b3247e14341b48061200631447ab87031e2101860c3834500c222bc47688f7104a092475b832900164f3460d4061868a018477a8bfb1d7a3b3c77581a103320d4c447898f10721bd4278868280c3067c7008f7b0e063082025c187070a03d41b48d2f1abe067c68c4041892e0d1428093db0936126402c801906c2061c304804106e203d45d48b9b033e2e5a020c49709320d840c382050a024f6c91f90c506d2089c6168595060d002601480330046004c22e80ab009600240208061072e4f0418f842302f6107c01d83450666162c0928c8f01d206a47808c9113920f7446541a9934e224c021880281d3323c1cb80e9034a068c7658ecf0a7e0eb4a9c4125910623d402187f281d30e5c6478c8d19220f744d34061ab120106004814f08f2004a004c04b008202ac014803300261174865831f0c26104419984150a72105c00d803b07b20fac1f38061115e23b43f9890311e2092400485250df63142030c539003600ec647806101d23804ac38ec71da23b2c644853f2ae5018629c801b0076230c3f78221283e01841aa8ca281d3323c19980e91316153c3ff40e984923adc1a98351033a2e32025c0ab005200cc009804b21960c7c3098417082a104401d801b0a720ccc1f583e707de06a2025c04b2b12012c009814f063e10641a284748097008c00980e90e9204940a7831f01da012a092c02301d21d24211831e81d302ac18f802900664f041cb802307f60adc0a785710aea19d4862918b14ae070c126803b038a03a40b9888311ea1fcc48188f111ce13c4537821505ba1b643ea813301d604920b9c173126d0ade1cb817b083e108c2c58345066600ec0d4c0e9035203d40b9c12f033e319207ac8af11da136c07a81a6808302ac0148033004606cc02082b700ba15dc2ba831f0c2619c40bd841f0846106c2c58345066600ec1cb8172856f01040d980ab063e004c86584110666105429c8417003600cc01d802309fe00a430983eb07ce54ac0b9c0e9035205cc5408359131905ce0748033033e05cc4578ba302da348a0d4cd15126e345c5cb835311d905ce0748033033e51fc4578c5f02da1a1a074cd111a5a34c4a3f8c60808306cc05580290066008c009845d007e0c7c309817307b2432c1f58417082a10441f3801b29b600ec02085732a560ccc647866501d23804ac383410e7e1ed40d481e7983630620d4c333003618245418ecd06d22ad411e85a70bd103a601180330082006c0d980290376062c3ee87430c1218d476685c901d2172a0b9c57508460dc2097c19d034a34c207cc35306a20c2a064c5a701f102ae0118013056e02ac18f8641082a15cc0ee90c5030a432c014801329524a9c23d40ab856e008c18f85710aee19045f090c5164d012e1dc847a8053004c0558029009619c4064831b025d03260148023002619d43388172809702ac0f380298052026c1158013092a126c01181a90006012c33880ab0cea4ebc24b83350192154a143c8e5104a02a447b41cf8282051440e41a98026012c33880ab092e126427b81868193004c24d804b0ce202ac014809b092a125c24c850100662ff400c81e9013608ac30c940908fa15a41fb85350102061401883170aca198c50b854d076e02a44d4404b8052026c1158013092a126c30c8497066a126423f80330046188c0e7914709f2012c06481170aa611f41fb81a90622095486286bd0ae6198c0c483852b1a000c28f82af050e0eec17182e511090eee33d86330fbe1f9435f917b038e2214486951710510a1e42980a913b906a60098023092a00a404d822b093618640e781230192045c8a38497093202ac0af93ad003201dc29a82a322a215b417d40c9809602ac009826d275e094418986690c79012e014809b0456004c24a849b0c32073c24c80ab25ee4b341368505030a171c31e40298156004c014804b039e0324143849903524bdc33192cd04da0a76ac68184850f012c05581e78046079a064c0290096073c05580230192079e1ad84d8839f0c3c1dd40c98026125c24d804b015606a4331958d030e03242b893ad0032054ea698572819302ac00981a90cc656340c38549092e125423f80c9009600a4011845d03d615640c2827322aa451c0108669066a054c444896912aa25b44ae895909e619fc9b141a98026126c24a804b005202ac31d863d153a28ec05c404b805202ac01980230026117433a8671296a032402581e706360c5c13c827303520c7c0e7849527b602e4091848509a2154ca04847d0ad215bc1fb85350ac605f42819467142d079e0098671019202ac097849b092e057c27b93ac83a71a34a4a85b1129904be18f81d3025d032603e8b3e809719d401482bf053a18d40558a3b0ce252d400980330046012c18d827903520c7c0e7849527b602e42a9940908fa15a49418563079e285c367864c809719c400980ab22a207740f481eb0aea432c0af801909360322014c0ab0046004c02583cb09fa00a433a86710c7211240828499092e0a741e3831709f502ce8c881848053012c05580b305d200a4136824a805302cc0098023006602ac0258a3b079613f41ad84970a024f6c01482e914ae014c08b40b38026008c055804b06b612642bb80b307ee0a1c13681e6850f15dc05983f50026008c01980ab009628ec1e584fd06b6) (ReplayFast.packedGroup 6 0xc7a3cbc42300b51e3e0d69309035d1e2e5d18c09037630723adc7450eb51dae3b58f6326da3a0a3b5c78b0ed60a3c7da478b9d1e0a2c754478380a200623bdcc4301a237323bbc41907011dae14682891f011c0e3818cd1033a3c22381c1a30e06324a345c19f0d151cfe19b913f06691cee3b781128e6b48042c28e708de3151c0dd81650d121aac84082a90de60b5c3a886f1071e139c26781310bc61b5404c95688d9f4b74011436da5020db41a3417793262d7c36781771e69147e2d6851e8e570264394c0931bc91c9e04a808f1c511c8e6f38e928e23024463d4703834a067c65846f79ca602447e143bd877a0c7a37acf770dea0a3c1458e8c8deb427c74042198432216a36ec6f52aae1b7237ac09901262a1236ece29011e3a4a367c16d16bd1b2e60b8b9d0376300a35ecc2b0d73024c5e9469b9c06023c73a412f82e631840978d1086db0db418f469781223962346c06d29b11a1e927934127711a0e00e8084822b1ddc89181148cd30674509449383c6549a0bcc4930d261afc960817901ad198e249811322321b2c0bc935e8caf119c87746519e7612d4799464f8a82067c831464d82de144c0dd905e8b7f31e40478c828b7b16742a28b388b7314fc82083a5226d0e7e1ee905485ff15148b442b38a8a08f414586aa84c719341cf92550e561a4c3e682b30c020bfc13186510b7d0ace2de85b905661942326c67d0cfe16e231cc51921c5138625084e08c670ba4735463189065642309c8b5116600022f4c32308ed179624880d2802300444168000890f12442438ab28b8f125c23b43c5878a492a2e2cedd012237d22d8d2df0b2b130c084458d8b1a165456785b715a516562da85b315a116365658ac90b622b1a2abc49b23e1153e2a78fc909763eda2a7c4b709723efa28fc59f0b523f6a014c23b0051140e14084fd89564ad227dc2eb00ad13e600490b889ef163429b44db9f2a3204654828d196913663f092b889a30c4caba438d88720e32156c2ad0fb112fe22793f4897b1164268445b8826116a256c41515351216122882288f34e2425f447589c64a72232c48d22ad0d8e1b190c28893150c8f2437b88360dea1e5c40d0d71074e21a81d2878f15049bf43bb890e4a8a1dcc5a90c610e56172876a86b310d4514430388363712167c4872ac50ade2d6931284ff0b7ca18425f893a1662126c6050b920b1c9274217835e078c2f241cf8d364782020c19f0dce1c040aa8159031e485c12f81c90422085c16a872280670e940cf904d208212b439a8739206a1e3c374818f242e155c0aa815905aa0724156864f04be41a2014c23f1e71008e2fc8a750be9004e11585c48013004c22e80290012125424c849b092e173402083d9004606cc019871525b211942b7856d038609cca6993df04d617d41b483f724c6182462a8c0d185a472461e40338046010401480130012126424a85c90c8617340198613092e14049ed849b0c2a0c1c12385fd02be18240e74247a75a07be2b68534839f08141b0815f247e0da42ca8c2c8097000c003800b0bfa057c3f74023808200a40098009093212542e486570b9a00cc30984970a024f6c24d847f004623844938829122209a40258913079e0f5c1ca8021039e089c04d873b0fea10340e891ce839f2444414827327be498c459870900160682025c0130012125c0118911093620a424a8917093200a42e6850127b60ca4025846504e64f7c931899b1165012e0098009092a008c48b84d5092e2444194849b105212644938269005216bc04d86152576000c005815f1165008e02080290026002424c84950b92195c011849b039e17340198613092e14049ed847f0b5e188c0258273044e057c04d8307000600649d681e90a3614d4151856905a2085410e81ef05ce091c4788893136a26e44ba81c7239a19fc13f4247848e268c501824d13b9091e33d8247111e23b44cf8971239a071c13fc2690552429a123c247114e2264126c2691ee9091e33d84f3239a2aa43ef89d90d2609a4301421d839e207441c884314ce214c522883c842b00c41eb41ef80c2035c35d86c321461f0431986031405018612d826912d1012e0098009092e1264019853b0096147c0e3806083430c0c5fd40e982962074123883080c30184004801308e6052c24d92630082126401484950b9a08142e480330c26125c28093db08fe16bc011928307ee15cc1e784850c6a01140cc80e9007a19cc16740e98c8603a4a14419986d2230c46d88d904d2102c10e40e9829614ec0f7800b29ba02ae123888e80c300240098473029600cc24c84970a76147c24d9263005212542e682050b92190c309850127b642fc94181ed0e2a0f3c304830700761f3c3ee859507421d8445d404b8026002424c84970a7600a401986130a02012c85f92cd04fd012e009952b08f9010601480130012126424a85c90cae190c2e680330c26126c0118041009600fc03080ab24c60e142ba40ab80c2004c0118033001200a43098499092a17342e486430cae010413981e9211e0a8a030c0130012008c01980290c26126424a85cd0b92190c32b8041009600fc8628a57165619d408b404b8026008c01980090052184c24c84950b9a172432186570082125c280849b009614d429d93df03d60a8c33a85772802045a025c20527b61174025926304e6)))) (q (q (ReplayFast.packedGroup 6 0x23ac0b98cf289633d142e884db0be626142b486771306092c0e6826b04da102c45f853712e20c74258915512f2173442a440b881614848f644db80fa127c30389792636215225cd3050bee01f45ff860b0c0e0cd49d6931b0456031e063855288f3002426384b701f204ec044822d029612ec40d897f12a625ec23c8a1d0fae08f425c8e64897753ac2408846896f0fc407943eb8a3241b494b43638c321f82079c80b0f7603e41b18413082e0064079859b0c1212dc8928089102a20041f5845d0fd112de004822d1c0230545f3934b18110fae40580f306c60fac209841703661eec07c83d9011200241168815100208ec4a9915d0ed50d8e079880b0ada15bc86287bb01f21fc425b912521960c7c1b188150932091c29a815f0bfa18241b4880107422e949e38bea896f1fc440580f30ade03e404483f906c604ec1a3814b17fe1fa4091c9ab294903ce3f88009045a202c26d80f30246022411d84bb0f76201440884b712c912ee4a984b786c6052a061c97b018622321b1c3f90ca617cc5ff834682471eec004822d1036243c4bf881d037633e467684bb19fd03ce3dd8009045a49243f880f310362234487897f1026204425b81bb106503ce40587bb09b64374ab692510fe215a41b18089001208b411d80f32432254c41e896481e703e440592490112002411683470fd20db45ff8767030e50f418b825504d602e42e681230a4603cc30c882d1266250c955888689b7202c3dd80f9011200242808417082604ec26d94a70dea23e44008ae30fd21fc2400c019001208b440d8bcb0eeb3d144b880070ff91bd607c880b082e104c00c84150f760224004822d08b6029430480911795136e40584150ae503e609d882301f2136c74340f981f2208c40580890ade0f9c2b6831f0936129425385350be6205423c89691356259c4aa85211d61136e07c882310161dd44008009045a243c3a181bb082e136c4bf831f1cf2126c25086f48eeb208c4058089001208b4686828b07ce136c18f897f0936128468586f592f6109c4bc40f99046002411687bb09b225fc07c8d091a1a12d46aa40f98dea03e4004822d09b2243c0dd87f08deb002411687bb09b220444bf44d98112024440d42d7851606ec68640f99046202c426885910961e9c004876b101615b42b787bb082e104c208877510060ccc4d88893137226344d986f510a20b5c27380f91dce3a2c75584d9033e47d23d3c08900124e3c700477580120e74405841306661bd41fd876b0ade06cc1ec80890eea1e9c11d881a8f4f22244b689650f4e050416b84e70cf618b4267834f23411dd6405841303660f6411782ef258a1e9c2f894db0ee921661f5884a90a302241458810909b208c409484b863e0fe424d84a5068d211600484c724f521068c590c5044d20060448009100120f640288109017202c26d839a901704ec4054833a69633e2411c095011120760048e171bc612ec710481b8112002440d8289051a388240dc0890012378c1458dea886f10dc48d4815a59a4b0a405c00909960224116880b12fe223440984b7097612e4aa244b7902a12dc6ae812b1cb120566ac812b1c9d204e004822d099625fc044881301323aba409cde7096a38ea408c0091022518c74548119f0600249db480b8012132c044880510160a347c38f8d1c4234d425b812b1141202e40287f10012132c04494211d16378c7428d05096a08ec4e288a112ca011c966946a900b0224004828910030264a1047f18012132c044822d1cee38044bf8289271d1fb696692c30aed1fa6a75823b090229323f0c87117862efcac28bbc8fb318245c947cfa962256a3e6c2870366062c7a387ab92f202a449947a58a6a00640c383690c1230b2394c3e7072d06960d28ca88d6b067c0ce8cbc8c57175c79644db8012131a259c913122e0ca448844b1882625ba044c009098e1eac004822d096225fc259828f0e5202241f887e113c23d9c2348e128967002411684b112fe1f34394839907361eac73f8e75096623fc90989f70c4e27e42b7891f07ea06ec68344b1801208b43d5872901120fc43f08399073a0e6c25884db0a8a25ec35a81b30ade26243158625130e484c47587a51d2639a473a8427033a067c28c916119063a541e68e8c8f4b151425c91e71e4e40d428c90328d6b136c39484b107361eac004822d121e1ad425c8f2703760fd469e46b589b60024116808912f61ca41f887e10f9e3a4a26dc72909620e641cd87ab00121f343168629051e39d425984db0ade0fd468381bb1252484c47044db801228149098908896700240ce819f09b64ab43d244b18f5639fc25c8f6681131ca404492830fc10226394930b093612641cd90cb24f64f6c22e83d90f56002411680891d2639fc73a88a30a8a146481e4089811225fc14787d8811312e425884b31f3a3d9c1478971130a3d141a6808f01121ad23f0c7ab001208b4747876b1f5612e44bf47dd92ee273431389ca8f9b002494a8ec48e531eac004822d0f761f34394934b0fb3025c7b347298e523a4a3e7c4691bc91f363d58009045a3a447b2828f0a9e25fa3ddc00909951ed619f89328f674f641e191d107322b5c1bc879a8f57002474d808f1c651e963d287ab274a3a223d5c28b05123aca3d2cf691fae0a3c74a47a3981631240b78bf88f43104c86e479b87d2) (q (ReplayFast.packedGroup 6 0x248c00d87f5053e247c42f8a5b04f248c415287ca826b0154029801909361d22099c3ef01f2002418f849b026a04f40a48133098608344888829121a0e84005800711661fd40f4957f030508360048055297104f623e8135863e125424d849927b603e432985f50ade244448681350ad214d4a7440f98012052c38985ef027a194c07c82e7053e082e18b824a827b0fa420a83ed0279050614081330282052c96685ef02f2075c07c83e9082a04f620b845b0a6a0294304813c81f3075c966814b0bde05e40049219063e11fc24a820b041a03e40f786090ada04f2106c14b0ba2012c48889271052015c3fa8269026e1034003824b21ee09b4384420b807e012c075800900a601440428911125a221448b810902060084018926b0986244c25986d50712101426a87550769075e966814b0bde05e42e88009243200fc02580eb0f06007400c87c504da061420b86e5124e20a449688850a36542c134926b260218020bcc49b0e2609bc18f8073082a441c00d4141828205ce24d89ec828327b414081330276126424a8135121a2554418805303de00643fd856d030e001c09ec369187904d609a805300a220a40608884827700247128e150516392209ac019026a18240c3836103de242c05c85cd067d04d6613823b17ad04ce025800902924dec1f686530986126c0a5810900aa01443c18911105224343fa8007074103e63e285f481ef00242b885350c1619e2076c42129b5012e26c804a819b0b1c162810c811310543cb404b80960024116813b019a02244c185692a5a0172044c009045a03dc07c804b019a215c18f930512f211fc4a9890f05b6174401f80890af207342ba83f50f7625fc3f8823b02b622fc07687fd00a207a444684e7026a05cc36b807d04e61a4c4c294c1126503b602580cd01ee04ec33b805f280d033609e8009045a04ec2b7897701da25ec27480f701f219dc8a28953009600fc44682dd019a04d436c875d1fce25c4251957d063d03b6004822d027615bc4bb856b1306100434080f701f2254c2e8804b007e17ac4c2825d027a223402c814109e20b7407689712596123c3db87c10eb21b4c3c083e102660e2425784c912fd04f6a96813b801208b402589890462243c0e0813d001208b44c48231121e03e407b85f50bf212644a982df0ba2012c01f8089111a1d24279805320fa25dc3f1931f0db61fc411d8e9e81f303dc2e8804b01120024116820b05fa0c1407c8985027648649708989111a08c4279890f20fa07043ef869304961f14137826b117e3d1449981790426494a07cc0f7001208b42f680f9131104ee10580f7001208b42fd85f3027615bc2b4890f039a260a09dc0f70bf617cc33b820b00960024116813b04960174136856b117e075c4c1420b801208b410689892a5a002411680f7041a262433b824b001208b444680f7041a26242f689850cfe48644bd85d1009600fc044825504de09ac1368f45018624cc45f820b05c2243c2b7856b12ee260c2008a92841713b40a081350dae1b4c35f901304161e52106c0f70ba2012c0448009045a19ec118890f038203e44c292e1111a050427982e520fa1f7c851869304960954137826b20263d14499820d24a503e60258009045a08c448781c101f108c633280f70ba2012c004822d03660b8c42b85770ae60fd43dd831f12fe139483e87df0d2608c424c807d17fe1a64253849f0c16181c4bd88bf003a3d144bc931b266a109c3d14231801208b402583f50f7625fc18f83f701ee17444c285f32196126c9ed89711e8a39b47528351258103de004822d01ee08c497089528463002411680f725be2624144857700960fd43dd897f09ca243c02887fd0396051c42b831f08fe0b8c2b9867b01120a3411e823102b641f445f87df0fca1a640f5869322f6261430085ff0a3608340c2827312650a3600480f725be0a242bb804b07ea1fc2144c0f7009601540278876837b1784a4f40f7801208b407b8989190e002411680f7131222340258089121e017402b84ff07ea15a486e87bb248619e44c1847f12fe254c1888313039a139c0b99389018228cc24d883482e700241168953121e0b84025803f011204d436b86d90d7e1c1c0de823102b622fc3ab8183287e3d1207bc009045a05cc07b8009045a199402585e10bae25ec4c284990c820c7a0b9c009045a223417284f3009600fc044907d0fc61b6c04883948277052ca9682f10be603e603e824a81ef052c4a940f389fe0c7a025c0f9001208b426c8f4501ee04ec446817312a6030440590cb12e203cc1f3831f09320a2448790c50ade091c02585f507422f3a144c009045a136407b880b01e60f9c18f849921964a0c07c8f4502e625c423e89850ba217d42b48983039a102a0b9c0f9001208b426c8f45101603dc8658971092204ec44680f3243220540a585ef1312243c2e8898505c613cc13483e720fa0c7c3ef84950d2625e42ff94c10b5e513c8b9893282bb16ac17f40f7896e03e409d80f310160f640448009045a2114263831f08f212e4117881502e610dc061876b051216b423489e1113a03dc3d383eb02ba0b5c1a08e8b0e7a18bc8ac428981120024a108289051a3e32061c0c31e8905ce40580f9027612dc0798845063e11e425c92cd102a00242638399045a206c48784b107864a1496a81af0e86) (ReplayFast.packedGroup 6 0x3ba436f80911b81075624a849908fe012c0758009020a18648d8855b046204440d0c06101ad05e60258009054648c415f8105236200f207cc04b02060bec0ea40d5815612642808089284a012c004831106360c5c109813f0cf20424081914701aa020c0c385350b0a08d4335803a81e7244441480070fe9035618b8009092a126413985cd0cbe012c1098103228e431418d8501003206045b780310ace1de2055c4950932140400881670112509422e83d90096002423985f50d9e15bc2b48535030e4eb400c8317042609cc33981030b9a02e401780310cbe05f42a98565067e285c1f583b70a9a224c28789a88023059c044942508ba0f6402580090a1608bc40a923502964b342f7814d04da042408185d103060614001851b0a6a105418f86530dca11fc24d90bb00324efc3398b6f22524c942e4871702fa0fac19f89350022253449c840504d243da044c04b001203540d9808902964b3490c85ef029a17440bc80ab04da060c125800316521e0c8f8830f01e60424081847f092a46c48a3809b263616bc10e87c71406229c4cf89d9161226d2055c089029617bc966817901aa06cc02580ab063e1254060826b04960c3c09b822700ae4c9434140c1892a007405c8372815714ec00e8415082e0da407c4089818207f405580890d3215a42fa41739e8e1f1c52a89048113030404483ef063e126424d85352759052611d94b28183030424c89ec825b255445d852512cd030605580890bea057c29d80c101a715a41b48a10818302240af853b02e602ac06a81b3284a1824144841700a2194c06980e91186220406083df29d103a6005831d0182223a069c53b1072213c38f88210a4e3cd41a98f3e8157022406a803f03ae0c7c23f8499093612540a4815f0a7609040d0828505120b6c05580e9104102ae0af82890a76012c07580610156233444080c1025a1b5c35f80d3013602a44d288b68157002c0554289a9ba20c2142c53b04ba3ca445d42418112075c18f84990292057c24d80d5007e0144304847d0672097445d81c9048109761d08ca0848325544b488bb07961fea0d0c14903ae0c7c24a849b0932022406a81b30096002402b8103034219e42b981ed2422075608e82a28343012c081815f0a760024187831305f602142b49325005e00c41b48227287601142b285cd041a19740d08afd01a20c720a4c1d7063e126c24c808901aa06cc9d687830a6a07540a4856905f50526187831f0932126c9d68535003a05fc28d91f10006125423f803f009603ac17681491476089c2d785c901360dec10e806101ae1aec36186d30f82180c501926b114d052618f84950936012c05c9147029107560eb831f0936007404493ad02fe1e0c02582a303aa0afc0a4c149020908c642181d3043907560eb831f09361e0c02581090293002423e81490985022606a81b304260224025800910ae0fd418f849b0f061652044c07d011217d40ea85690a6a061a044c07d02e602244278831042620d418880d50366002433c81d710a60c7c2eb8495108608c4139882d0b9a07c42da8fd8846314ec38f882113ea304a044c08903aa179a106c871117e22ec0f7813483af14041f6847a83ab01f429d81730426012c00485f50ad20fd41b484c30212014407cc609142102260b9821300fa0c5c06a81b30012061c139851b0a6a02242b4831f0bea11fc24a80b90b9a197c07c81d7074207bc0ea80d11c2608d43e641efa9c64e0c88941d7862e002403e85cd0cbe084c12a896912a624bc4b6895d12d60a9c2da862709ae1ee20eac0090f5607544978951129e08ec11e86271cc907560f880a912b903e607c813512a624cc4bc80a9195504d607c8e010012541c1458e1101a2367a07cce03180603446c840d5826a244406a80f902e620a40eb890d03aa061c0f7807d04e6084c49385351216243c2b481f1125a17d431541d59222184c0ea800b09320c7c20a89230a72149460641ef8012060c189831903d20a7c3fa890f000e541c60141d782964b342f793e103ab2444309853b0e12002c606414d84262be207cc135122200fc02580eb000603e43c18829110a124409e81d7121904f616e80c11556545a07cc003026a00fc02580eb093604f418f890f03ae10542088417121a248c48987f500361a040ec8cad028e05343588695013641ec963921b121602b442f40d581f211741ec941f02ce07f422e83d901f2507c0b3915d026a24440b9882901aa105c028831f110a1264060853b063903560058491028a096401f804b0012015c3fa8137081a075403486b30d6e1afc06a823b048230d460b8b0d061a0a94142829f121d04d607c845d07b215bc029813522ba507c1178167003605cc30b83a10bea126418f84150a72510c11d831c826b014c09a8173026618245234133830e07740f7807d030503e607c813302830fd400484c282670154025820d021103e60998911028203e4486817310520fdc7028c070182001c44280510fe905060998e010012050424d813d26f6243c7a18f22828304cc3c191f109fe03cc9ed81411e4602447024141892a00240a4863f098612cc48f86511e6104ce1fb8133028204d4487813d0f06007400c91f101e607a4a3d88e1191e084cac693ac84270024abf413d807e012c075800909360c7c07984150822105c09b810101f6))) (q (ReplayFast.packedGroup 6 0x97407987750032097424581f1054e04f43be818b1c023d9c7b68a8f1c2504f64d190ab132901ae245890d12aa20c44a987fb12ce103413082d5054e41e2003c04500220024188807d04da084c13985f70cf226ac09e856d00d600641b3851b025a001c12e8c3318b6254c1458c22800f03cc0a089551062001c3fd41418916050442387e7109e20d40e58152828317dc0a08007039626544cf897102a70a9c86c4141901a29e40628e30825b00644978935105a1fe4003825c80d70114096801100fa09b40048311042617dc33c89ab04e60c6c0258141030228e4041958300a236ac25d8d771c6239946fe820f00d5050609e801100fa084c022812d063e12a421a826d00120c442fb867913560c6c1a3804b030e42fc044813f07f22c8c25d816127a235dc71f8e5b1c8e383c71892eb1bf9022602580090f06022209ec01100fa01141368009062217dc33c853502a60d9a096c07d082a105c20741118cc2034e06a8c2f01222f7a035c28b12650116035814d0296011400e8011009604440968109026e092c03e853b01a617ca096c1410089044602580090c120144044c10907ea130a035c045007e00740088347009603ac035841700a212ec044831d104222ec4408487027a04442fc84b921b9044600888d111860d1c56e8e5b06aa391a044c011008a01ac02884bb00a6105c01f801d068e14ec06b8089051210ec074c8d1108e002c4ca408989762f5c5e780890e3d035e2fc860b21b902265e78bd1009603ac12e8be3117624344b0888908da09940dc93c5077501ae00e80110c1201ac29d8539082a01f42b4811080d71824022803f003a0044025819700d6015c09b80890bee17e403e856910ae0c7c9828607263608ac5fe892f116e24d4485823912950226304848b003a002412e92df117624344aa896d1062510c0e482650922103433d82e300d21acc35b86bf061a035c152809b053e254c60082831d8e04d2035c045003a00442b780550ada17e425d825d025a2f72022c01d00220114304806b0ade20542b685f90a7209740968a1080d70074022860900220d1c004806b082a0224074853b02f212ec5e98bd717a22f945e78b930a320a2c0ae417980fa4b74088c31f0bf2184424f825d263608ac5fe892e81d302240358415003a01143048011068e284408880e904ba22ec3b08955063e127c19a81a68223182400e8b2f17a22f3c3e88b92811301ac20a801d008a1824008834702960c7c2b485f300fa182c24f860714220cd498d822b17fa02243ce88b680d70074022860900220d1c29c80a5142201f403585010822187c199808901d217b42b940e98bf24b7425d40898c1200745978bd72b0a2f52035c01d008a182429c8a11014a00441a38009063e15cc96e88f909720974096404580220d1c00484170bfa020c1c28313259a0c7c09f8573097219e2008c04b00120224008806b063e126424d84950a76007408885fd0ce6020c1c2932506260c640f292cd0e2a0da409f829f008a173450881090cbe0a248d8856101d22bf2088c089002201ac18f849b003a126429d8609014a15b450887090d96307c36580ab8b221b2c0dd809117250296304801d0a761e941b4837680d7004404494250096002428084150822105c0bc853900360294304806b007202ac0d78451059606ac189922e80d7004420b94250112140420a841102f20294304801b0a720fec025811100420464984803b032605fc035845113e606b4964831b0e2a3fdc2e784b30c422ff43c5836912720e94628406b801201ac32f417f973e30e46028c1928262fca035c609003614e479485af0c120024461882111b2231c3f7849103b20ca403588cd0d661a142e08693116e0da4a8f88da8223004420b94250112140420a841102f20294304801b0a72012c00480ab1e6e0b24189811081573ca425640a5803614e40258009210a53cc98c80e306220c6c18b821306d204fc08193d109c206ac2e685650cbe035493a8c511abe40347c78f1114463fba008c089284a012c0048011014a126c13c831f082a02ac0bc80bd0a6a06141898319022304fc14f8594817b09e4842800308221054072804b017a43fc08d81191e0a09e43ab80090aca44a42e7920b0a3605fc15182d101aa49d40888f0128ba3bb448188e50fe60824103911e82f30c7c1f284768223256449c92791366200c12b82af223d03562b283b727ed02f6208841507f6026c13c875728f202ec2e1909d08a2164a055c49b063e012c0048ea72aa611dc1f284c2814b0224a12804b001202ac18f84150822105c00c8187014a14d401d807d03060c4c18c813f053e040c8a380bd2af2452a05ec53500fa516498d40ab8112012c2808499092a02ac99280b90ce609cc00c815e815702ac24a849908fe14040088089284a012c075800901aa057c00193ad0032091c28d85350ce600842b48179246604fc168830f044e173432f80bd2aa618648d8803d0ab64d5c088854903421b2205ec0bd0b9a2dbc018847d02fa0ce40ea828703ae368c48b89dd13b2210c4ae882f038e175c86b41d78f9a3d1c48b80a91215075625e81ef1e8e25544ac8061080a1b120bcc009093203540af93ad0a6a15a40448501003219cc010817f0a36091c00184950022509407c8179061e089c2e6865f03aa2dbc2a986c710aa) (q (ReplayFast.packedGroup 6 0x9e43ab834701ae25b44dc88191212009c2be40d7a8fa17e413c8757037a13ac33d8333009603ac4aa87fb12b2239c2418405028e009c8878865024603fc5568399191902c605880bd88220c7c059800700d609e43ab80450022002423f84a709424fbc06d89ab23624fe45258995101a27bc4f489cf1286278420681470cf6530426684e523ad02c6012800700d609e43ab8011068e012ca3c803b01f603fc08c955f00ae0e64ab680e4804b02cc003806b04f21d5c022801100960024058802528f24c2401d8119297e078c10b80e51682483c2e681850a9211fc4d5865f0a36292c4f589e912861da43af40b18166001c03582790eae0114008800908220c7c23f84a709424fbc06d89ab23620cd49fc8a4b13c217344ca880d13de25ec4e78b21081a40e2012c045002202cc2fc800700d609e43ab8347066602f401280b1027a03e43ff87fb0652178406b413d943a25b44d1877306523e9411d8e3e81f30d6409e80f912e104f60a383590812135433d84eb0f021f8c2fc8347143a03e44aa85e104fe28c414594ae81f313ac33d92570e8a10242fc832901f226ac06bc0d71f4903e6a798ecd0006146c1af40d7812238fa058c045002202cc1ac800700d609e43ab8009131a25644018975137210342f081472072292c4d8831f0e52130a012c0bd008a004405985f9000e00944ac8975135226e42f080b1127207c45174025817a001c03582790eae011402580eb004a1ffc40c87fd1012120c202867b09d602c45a080af0ff2026c3f582a7028613742e940258166001c0358279008a012c075814701f225b44ee8989094202c45a080af05a60c7c4a8809b10fe10540f88257054e009426e89ff162e035a07cc0bd008a004405985f9000e01ac13c800901f2137409185e11496039409e8867137621bc518868503e2218a09ec0ad015e25e449f81f11461048e4ae8865015e2d0207cc0bd09d619ec059800700d609e402580eb01f225544ae8827168202bc83d809b2436219207cc0bd0812051c0228011016617e4003806b0bc20b7c52580f90c6225c207cc27901ca28c40f880f9015a02bc49f40f984f2039404d90850006102407c80b1213a23dc89c886e81f313ac33d8409126a218c24182ab212902f60228011016617e4003806b04f21d5c02580eb101a25844f789ad12f6051c33d82df017a273c25080b116820c7c4a1809b015e105412b82a710e6279426e80d783b2514a05ec80d132a10344d68333009603ac1ac84d5065202f447d81e3042e42740d58f37059615244a188730f5e27aa05ec67b028e002401381d10552332464f8ccb0cce08ca059c06b008a00440a587c50be61a642b9406b808a001c0088089016609bc03540b3817a01140088007011202cca7940bd808a00442fc800701120d1c29d89ab017a038c18f955b082a0a141b48a830122396a05ec011000e011404480b394a6006a044c4a7094214ec2f98335029626ac1d78a4b01b623444f48995139e4fe429385cd12863c4c36f8dd8808b001c008804b008a014c187831106260bcc17c82ed020652fc04484a709420cd4004804b0212130c8d885010ade14ec2b483690b9a0fd432f8561035a02cc06d93d1010603545068f8f1eae06ec6af40b38b9a148c57e83bf02f902260088007008a014c188806b863e285484240538012014c7d6914480a7129ca7985f1063d01160038011001209e402290dd094e014c125914480a70c4c0594045808a001c13c81670012012c280841508220394029831305f2040c9e88f370aca44a406a86f724ea024c72f8e1b1c5a37e42a2824e80a71044199800704f214040728045001215bc008804b0496451442b83e7027e02f40578102808b001c13c875700120044025814d05da48c48a28569053e129c90782bf05820c7c458856308221f5406a9274800f0044022800700d6105c0f4818500a6022417680d681e726aca4f408980a6053400885f90502001c022806b03d2061420b8167063e022491984c5097604cc2b985851356397470f864f1bf90226029814d002217e4003804500d607a40c281830f0612ec099812280a7001c022806b03d206140c1841700220c7c07992e90296014c04480f882674ba40a584bb093e184419a931b045604ca07cc1e9027e4d640e180f880a70c3c079806b082e0c7c003804503d206140c18011068e012c004814b00a6091c29a84a905f604dc1fc8b230b0a1ecc330813d0b96113c113413d809608a4ac1845880a7052c18780f300d6105c18f8007008a07a40c280110d32127c3088335263608a42b98053260e12ec099c55310aa05d44e7895d0bc22772079c06b082e0c7c003804503d206140c18011068e012c004856f24fa042408191b10666035c18782f3097212ec2b485350112127c3088b6f263608a442a817d0aa6273c4ae877302e9035e004824b228a035c33c406b800e0114008804b001200640c381330306057c1898319259a0a7c03580d710ae0f9c09f859480d7001c022801903060c4c0048319053e4b340f581c5030e146c0af90db026600441a3804b0cf201ac09687152a9a170caad88b10b5e18442b1831f0822035464d80f304ba315c5ef8c3f08e22582079c347001203cc3ba8cdd1ee60ec409e89a3132a26844aa82db0bc20ab209ec77d06a6323a035c01900d6) (ReplayFast.packedGroup 6 0x24bc3e78dcd1f66083c77d41c9802a02a412581c70dca15420e3c009062e09ac2e6865e837b001c08b41b7894a05e41d741a78012500a090c04b0012041408482cd053d005600a831e817b08fc057c20f125d00560db8009061e19841898311000e012c00a917f0986069c0844015815e06dc0258015092a0024187865f089e0c4c18880a9000e451c081863305ce0bb402e9305097626ac040837119f900560db80af00120c3c32f85af06260c44054800700961734113809b264a005425480bd010200640c183610c12048417b921906e2283c4a3412186220c4c00c81830c12001c51085f5050902f60db800700d7070402e4015800e125c00a806b00ba0bbc17b85f9097626ac05e812080d7001c189808121e201ac17b82f306e212ec9728cfa80d717cc0a584bb135601ac09041b7800e0be454b41a18c120a12057c009061e197c18880a9015e0be418f849b094a05e40af8088815f0c4405481a1168206841898311000e012c0578103034f18cc99041a180120c3c32f8311000e012c2e693f9015a1344990810282f3128451b40a9846e02a20b0ce710ae902a6054815d894e0c7a067c04b00120bb42d840a982ba02a4308831e8177001c1a2825d0f9e2f5a054c1a10b8605742e080b9017605e48a380090cc201f430f93ad030e033c0b08197029604b4304825d12ba02a441841a1968e05720cbc031005e15920bcc15d168e05e20bfd205054505e62e1815d0b82186418f8161817201f400384990c224eb40c38871029623444108aa7117502ee0ae85c10b8601f402582cd058202ec081831f0946129c30386110c324fb49d6818710e20834410415d8b8601f4003804b0012197c32e830f06320b341608107063e128c253849f23320cd430c84c3072e45fc2ac80f7000e0d149d68187010a18243f04153971e30ec1d38c4682830b9c14f413d83a602fc49f413184da057a091c93f1266242c472818b1b45042ea15810881f30c4c18c829e81af002415d829e817f074ca4a85b313b101166d48f6b041e3b4a012c0091fb240941458f968023250c499893f121617544a8894f03a60b5426b82ac800f001c86584130022052c0a685d117fe0c7c2f984a5093a15bc17985690496143412a826d04d6009445f88db119a236441088b3116e07340a282d5054e4354a6040258022052c00390cb029a2ffc2f982f304960c5c0048413063e127413585cd0cbe129405c856904da14dc2b792cd004a18648a380450166075c0d680350ac102ce0db8e00808b127425286190b9a02e41bc8017005e01b40eb85231b4624fa012c0250022052c00390cb029a2ffc2f982f304960c5c0048413063e127413585cd0cbe129405c856904da14dc2b7847f0ba2012c438800306f2005c25e927d020610dc0619147031600bc2c68172804b00440a58007219605345ff85f305e6092c18b800908260c7c24e826b0b9a197c25280b90ad209b429b8255009603ac012831d06f2005c42a927d12f2226449f8843107620fc95589ce804b173405c88cd104222dc0e980a91ae9004600390cb00222ffc2fb40118022001c20990cb009600240128167008a02cc25284a3135619e42b492df06260bb429b84bb020604242d8831d021646c41f883f5002e287453090f116de1dcc23394cb0aca37d470c819f1ca501160038bff004a004400390cb008a02cc05e80b106da0dbc24289f504b902f67078dfd00d605bc1bf8e5a81670eac0034045800e104c022831f004a059c00384a506fe0dbc00b94a500222874012800721961204856805102de4c1c52c4045804a25a4133867f0022001c20990cb009603ac00480451062051418f849d12ba01ac24092df12da02cc4a982d9017a25948d880fd143e219405382ab0cc6514a05ec62d084e407a059c04b0012040407d945f016e2bba035ce0f1bfa05b45f14045800e104c2ef4025800e104c18f80072196009445d804500d626aca528011094a02fc418406b8826002486e80150cf1009600880070826432c004802525be0c7c03594a5094a031441080b106da0dbc0c340b194d62872035c9ab0bc2011446f40258022001c20990cb00122ffc18f84a5090252944d585d90cf2236c00ac31106260092008c0070826432c0048961002227bc2b790dd17fe246c25285f7228a211c2b492df06220c4ca75801511a200960c1837f030900560b3815b06ba14dc7054011800e432c332801117fe26aa008c0072196005446880110cca17e420980250bbe009a012c9e100960024083945f27ce250c15e82c111f627ac0a886251e3900560088007219619942fc8025008a26ac01384a5002a4e8a022c07d272d009e4f086650bf22584004802712f618b47ee8f5f04763992013c9e109ca258416f804b01d603ec25d889d239604c2012c4130096002408393e704260c640c1818506fe0c7a008c007219619942fc896108262ffc18f89ab094a127442389cf002202dc43980a71b76538c6ce40118cca17e402580ff01fa25ec25d889d1c3e53147184007809603ac0088007008a01ac13c875701660094058947d017a0ccc06b8995101a27bc4d688fb081219ec013810101fe227443994c3221e11fc1ad402784f21d5c40689ad004e19ec20481470732278464684e5099e2ab44e7908b168202bc001809b227221ca06bd47d0bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x34409a8c0127ba30f48be9442819b08ac0038349116e408419f40a5802a027c01a804b000e0d2425d85f7014a040c109924513560c7c7238d771c6237f424e820f134a4f72052c5f70976005404f80350096001c1a4800901fe0474052896f228a0c4411385cb017e04ec3da40bf800e1f3c9ee883b15da20fc65540a9800e0d243e940a58bee12ec0038349002a00244d5831f1c8e387c7328e31093a0a2c3ee8971067625ea01ac0090b9208ac0548035097617dc05280bf1356130c72b81751cc2419c41b893e817f012c07f822b000e00242d88c87072e419c02e80310aa60dc4672883a806b17241158007009600240a6814b259a040c2f9811d05e6130c151839720ce00d40188059218a0dc409180bf19ca3472054c04b015202b60a6814b020617cc8a382f3041502a60258009097617dc052914701fe0c3c16480ac814b17dc115804b02062bd492289aa813f00540258009013e046c08c80a5015203f406681210b9202e498d954d04d60c440d58d7d097617dc056c0ad0cf226aa090c96f019b012c04f80a901fa046400a8007019a007429d812100b218240938371218a1c5c05c85cb0dca20542fb8386824f00245cd8b7b173a2e5c5d78b99174e06740b785450516418a090c00700fe41d402e40cd8096027c05480fd014a046408d8015000e03340f48b770102017409086e50b9202e4139931a824300243e284bb0bee02b464389aa819b012c04f80a901fa029408c811b0136001c02c80190262166c0af818706e20c6c139851b035602e437284bb0bee33d46778cf31056084409640a9814a012c08480a905f204fc00480a90096029408482f9063e4b7c003839b013e046408d80150dfe0a8c0d580cd0bee4c1424b80b90c7e4f7c139856724c61a0c30490bf06d2035462840cd8096027c08c811b000e002405480a502120be437f81ab054600fc18f839b002a4864136826b069202e4a07849d07a2007429d86830c12159c85f858106d20c2c4cc40a98096029408480a9019a17cc2fa824b063e09b413584970181033602580a5021202a404f811902360054003814b027e02d41a489ab004e03341fe80ad038a0c6c0588717106225a44a9896d12ca24bc0a287da819b06ac51f80ac816b001ca0440ad8012399470f8e311bfa31f4145819d11d502a6025809f023200541888313026e0bc438b831f010217d405c849d0032057c0d040a58096027c08d8007001203ec07f829f29724c8204fc31f016e012c05a8205000e00241839251093a113c226809f267202a4188821327be09cc8a28107003a26ac26181d1072e02941ce881e81534ce4004822926220c3c8a289ab03a25294052d4bb000e08ec04987cf1ffd027e2f993c32609005600480a9002a027c18f8679014a02b406680b50d0a02da066c0a9002a027c18f80090cf2069c02580a5020602b408385d108fe001c0668685260a1b9424e813f259a092c01f831704aa09b4330865f25a200742d78149098621c40598397078a484c2ac808508de2a341b486090d8103360548015013e0c7c0048679034e012c0528103015a041c0908327000e04fc37f8127062e071c330865f228a56342e684970ca6130c0668397078a498c2ac808502ed049e00486790546092c16391450b9a125c0e440ad89363eb42fb40a5863e02a400482cd0cbe029425081790b9a02b4a1740a58152005404f831f001219e4166865f0b5e44a4090832708fe069c00380a5260a1b94928849d089e4efc8cb917f024e0a8c9d685890262065c0bbc3690c12312404687e0824f012c00484c30212174412a826d027e007401f8149024e0c720a4c0071196236c46188d10bfe3f9c3ae87be824f007443880b31e521824068804f005e3d1a052c0a9002a027c18f80090cf20b3432f91290242069c003804b0b9a05dc90c84972b1a0294151861504e6049c931917f0986042409f803f029200c40cc81890639066646688c30652231a0c4c08710e105260108549031218243d2874706d22cbc0a48c0c814b02a4003804b06361c5437f8589275a4c940c3807f014905de35085f68243002404f8015063e069c0548007009604840cc8107059a44a432f85af03a61a140bb861b054505de00486790ba211fc003825504e609d413592d1228a1cfc24b926302ee232c46d8821119a230c46a83ff0cfe17fc0a284cd09c6475a0e9c009002a069c0258199020e0b3432f91290152027c18f86790242001c2e684bf093a112c8cb813f0dca4c1492884a1277e47c4098817720423dbc45f41998012130c0548015013e0c7c004867903320c6418b82c7049645149828497093617340e4c0c1053a19720ccc009002a4a0c003839701520c7c09086610782156409f80070012005404f85750cc2152432f80a9063e19e409086ff009e0a8c0cc85cd260a25bc25087c5277e0064304836918710666139827504d614dc00b838302ee1d1a090c1a7000e012c004812102060b34894865f098645fc0cc91470dfe12fc11182a283330024166865f0b5e44a423f8007072e45fc9418bcd0ab2451c2ba84bf0386295c05681c503ba13dc00b838302ee0664410409f815207240e98007013d03360668273044d0756a518e3083a702a40e485f501e5009e01389ee83a3001c1a480091c0228747968f5f051625ea0e6c0070692) (ReplayFast.packedGroup 6 0x4c4498d80c6808b01ac00e804b00120ba4a5c80d701fe0112035c01d0096002407d810128be0112030c011063e1264013807d04a2127c01a801d000e0d140259233097602ec30480e9051201fc0418a1d264a077c38f8715154d00d611b8010804f004401a8027063e012c084807d000e002425193ad003a182c34c92df0ae1009e008807d004e1a640c181dd000e15d2013c31f009600d40848107000e0e6c009801100fa005400484a3093e0cd4013931b264a046c303861107a24b7ca2094d0804f01f43bf84a3093e0cd40038345093200242e780cd004e4b7c0a58fdf00c20cfc5fe87cf017e0d4c0148fa280c3052c19a8007068a24fc4168ae927ba1dec42a40278932182c0138870806b012c01a80fd00220c7c9378013002a0182022c0b70b9e186402280cd1b3605b46c74061893e02dc2518335000e0d2400480610aee15d496f86990c0e182c00e822b019a2a8c1b14061893e02dc251833500fa001c17a9307009e092c37f801903061824022822b0c0e184412e87e1106225740538864808b02dc2e78619178d00d6008926f00fa00d412584bb0026001c004831f0946130c02283970cf215dc2b881330d3207845a793ad063a45fc0428946806b001c0358313002249bc003803505e60bdc18f84bb094615d434c928f003a0dc43ec40458946127c19a80090c0e136c7318e1d051638ba01ac313002249bc003802f05de15c4008869900fa17e425d9523251e007430480ba805f001c2bb40138022004c24f831e8027004c2d7801100fa005402580eb00124c6c1158035129e20b449f848d00c237546cb8da51b661914324828b1b9e24cc022808110c60534017825b04761192040c22b0096002407d82bf0282154a022c22b129e24fc26b804b01d60c9c02284450e76218a030c5af045624fc21c8099010100d6008807d0b5e4c6c0098015006a02740308d84813b0844040cdad00c308dc19a40358b5e0024657851f000e0c9c21c84bd137a210c4ed94c9042236f42a28647006a1e348b090df0ec60e741cb80611b6212d44e940618cfa09840a285af195e12ac04985e5237e438494840359b22144c28b85191f9a36ec9b5833e802716bc008809b0456004c01a8843013a24fa022c07d066a0cdc251928d0c4214b42b14035802216bc04d80130456110c21e821900220c7c00384a309320d1419a93dd1fc100be497896b0b6e2572009c49f08ad004600a8007013e00d400882f1029a052c12585d1062e09b413585cb246a0c7c23f802f027a125424e92510a760074066830110e20c7406887bd129a24d42938012805f11fc2e585d1000e01140178495093a494429d801d019a0c0418e80d10f7a4f746204045801236e46d48d9b1bbe363c1458985106a22fc0b687c6805f18648a3933f004e125c1b940278116001c1a48e2f1f623f14618846901a2211a009c00727ba24f44a6893504d20ffc87b4011806a027c00a804b002203f418f80130b960114009803500220c7c02580fd2452027c00a800925be009c37286190149009e2e58007069226ac57a849d060202a40e680c512f627a44f589430b660092009c03500220c7c23f804b01fa48a404f8015001208ac08685af0dca494498292df13560744009872103a20024058823b12f627ac4f786271fb9004e418896912d625b44a9886500c2506a008c035013e00540258009002208ac2e4831f092a1274928930525be26ac0ea801328be041a009c9ab004e1c5c058827327be25a44aa801d051222ec2938c54802300d400882f5002a172c003809f0096002418f9307009e004c96f80b5005e0d244d580fb004e0204a52849d016228d485680af0149004e00385f50bee125c2b580c1003203dc009815e802300542e58035013e004418f802f008b4c1409e8619017900be23f85cb000e002496f80b5069226ac57a90c10602020403089e913d627bc439894313c216cc8d74011806a012c07d80150b96027c003831f08fe00442e885f50bee4c1432992dd08ba04f439f805b005e01140be8dcb1b5214a46c78dc723a605ca017c2c9005e2dda008c04b01f6001c00492df016a0d244d580270102529424e8a35215a004410780a48103001c1a485cb06022a9c0e64035800e012c0048035020a0424a5c82bf26420a7a022c22b0246075c0224035813e005401a86e50b9208ac39f8d7d063e04f405680c30c32001c004814b259a03043e281310986017400c839700620202061c22f000e0d1422e80091b9636a46cd8ddf1b1e36e46e391310a3215141458dd70d5614ec67487c500b902b601a86e5002a027c2e4822b027a02b405ecd75012236e2056c015013e00d43728d7d063e06f42e4873f045604f4003804b0012186407f80bd015a03042618553072e011494681d703ba0bdc2b581c30ac6085402c40ad84560094056937d018608ac11e828b008a24ba061ce0105163caa05ec7ab106902b60048fdb1cc602f478d40a58bea17241158009014a07bc4b4896b12a625b449785b30c4e377a052c5c9001238046cd8d911b3e0a2ca274035813e00d405284bb0bee02b44d581d4815b17dc0258009248a040c8a2830f228d0296056804a806b005404f80350096001c1a48009014a05340a592cd020617cc9f4811d05e625bc1158301054609b429d801d019a0c7443880c30f7a)) (q (ReplayFast.packedGroup 6 0xd1420d80130006012c0758009007e016c02c81dd05ea061415185710a36524c152811b190e2b8c30280530cba1a0418587ff100e205c3f5880d09be050c08786d125210096003804b00120e5c012802f004e152401886ff0f1e00ec06a866122520b042618106806300bc0138549000e00942ba857105ee00248c592c90cc200ec06a402f800e00942ba857105ee00142958010804f001c01285750ae20bdc0028011001210941b5802703b61e3c73892ff00fa00bcac59144805f0014008826f0f8a05c2013c025002600ec2b29274804b0014008858b004d004e00880350026162c0124013800a004401a837d0062146c001850107f6001c20d841d2926004c01f857115c6014c18587ff100e00bc4064053800a00441be851b00060fec003899d138e2794017cfe70eb61772009c0110836001401a8013000e00bc022c0070022106c2ba4035800a00440038027004a106420e8019003609e414b8184804b00d40108005002a00440038025122639c4022807b00e600ba022c02124f206bc003804b00121f5489489b7008a016407d80fd12ea26c43148f16808b49e400a8913000e4c1c0d4812e806b0084003839d006a05840d74035873a00940038397004200140018011009603ac0048565006a10943ea837522523c0448388f50fe6240c022803f00b232b407d80fd0d5e23ac47f877108e9011600a88e1000e0e741cb8a81260e049201ac39d0aca00940038397000a0054008842100f601cc1998f0111c200be90181c2804b00840028011009600242a481af01aa198489482c1061e1f540818073027d00160088007000a107c20d8397066600940178035075a0ecc6e84035805e009400880050846106c2c785870f1e162c0c388c711e2068c059402f80220014211841b0b1e161c3c7803b0b16061c20f802f1006231c52e898c805f009400880050846106c2c785870f1e00ec2c58187083e0ccc0038397068a323447688af0df60922012c011000a108c20d858f0b0e1e3c01d8007072e162c0c3841f06660d1401a4005800e00242ba8571190e00140c387c503ba060c03e80310022562c2fb4005800e15c42ba82f7002200143e18421083a090c0768345072e0ccc03880251ce200bc06a8035808a230c46388af02a63c046478353198d00be02580092252069c0814005800a00bca7980110a02421412a821304ea09bc071809b000e15d4862803f006a011618e80910662510a01ac50d00220fec02580eb11b21fbc45d88bf11b622dc0a381d905a60a9c0f8922311924b1c10d90790e1e1c6c34a851d1ff60a440338b3320ba16f2002c0070ae215d417b8011000a4c1c40a92c9008a00d44108f5908320882022c04b000e15d400893070ae20bdc004918b053e04243048419072e130a01ac0070ae215d417b80052592462c0088009008a106401d8565022100160088007006a00141cb84190c120112002c035000e004403a80090aea15c464382f70096014c304841900ba4a9429b8e9d00fa0a8c9848735035e197400280d513921f54780811b058a285c49c405d863a02441984053806a004402284191e52004403a8009000e15d42b88c8705ee4a9429b807d05464c2439a81af0cba034a022c5391e5100d60088075007e001c2b885750a020fec46c87ef03b200d418580690d5e1adc3ac87a90afe15240228419068a0da42a58ae311a101163c78220806b1fbc46c80110c1210644638309000a1e3c2a484071ce1005600881b310ae06cc008800727660052018c011000e0d92017c0110a024214a798279036900560d98007002a15d4013c011083e108c0bd801904f22c9a00ac1b3004e061c0088501000e15d42c3858f0aee107c211841b25ba18241998371210a017400a83170355009e0d98011000e15d420f841b000e0d1436583330156079a012c011083a0a4a002c8250fe600144574015800e0d1409780f48027165c008c0250026001c0308349004e00440258009006a483c2fb8045005e4b7418f8679094212940bc8015061e0bb406793f9066a2ba40818397067e451c94680310f9e05f41b88d48805f0114017401580c200940088035241e17dc00a84a1094a06dc9fc813d015207347ae823b1fb101160308025002200d490785f7004e005400490c5108203945a085cb094a04f46438089066a26ac26281d1039a160c7ec40358026004406d831e804b009c00387ed006a0042009c0610022004ca7980448027004400984a1063d004e00380610692009c0088015009600240a594f30b92004c84280e701c20ebc9f783351356014c29d92df190e0c3c18982ed27a208a404181ab027a2ba41b880f518ce19a468e4013802a0044a7985c902960184188821304ea09e4009813d1356316478c8025273e3d72030d40b0021009e008940b004d0176025908501c6084c9e84027802205740088027008b17dc2f9803584de4e32013c0070096009c01a813700b900d601382ef05ee03ca013c013029603ca009c0090cf1004600a8007002201f40098027006a1a640228183030a14cc0d8806123e251ec18f85630932127c30895210c164c4498d83d704a2035450b8ae9204501860088035004e001c34c84c50ae9011600480f8806b009c009801100fa00540038035068a007418f8499093e0cd4035804500ba053403086070c16) (q (ReplayFast.packedGroup 6 0x26412940a78122394204ec51907ba02443788547037607fc0fd9036811b00cc040c099016101860ce83a720ca0564016832f065613341088209022612243b78446806702046948013006601840408d3b1a8214fc69f851302de067c0aa90630dce1b8c82e82810ea240d459c92170366020c05f8d3c810719c488692b4810300cc0308013014a00c40408083011a3d9c04e8fc2811b144c0b780bd0376151ca0980a7013a417c0c986b50ea202342188db72a7e3aea05ec51302de3da405e8671018206cca9585770af210549a990bf03da033429f808d074a36842aa88b10349030629f851302de417c2158431000a293a05ecf6d0b4a030c83780d481073eec04e8f64810300cc0608fc080c302ec0308033014a00c40408fc102de02f43388005018a3d9c0dd85472826471c0c986f30dd61bbc3a8905d206a064414092b509563aec0418fc5073a4714063d1d51b6502f67b381bb0a8e504c32691c703261bcc3778751206a0644140938523121a8c9e0408180c2029401880bd018219c400280c5015a06ec2a39413010219348e381930b3e0234215842f08621bcc65f8db92a7e141a062c4f90caa18f414080c50376151c06b40c59ec2034c7b140c18066457a05ec0610066457c05681bb0a8e504c32691c70326033c215842f08621bcc9e0839d0a0d01860198013014a00c469d80611f6d027e0438db080c33ee40b780c11eca1bcc375941301021cdc82e8193197202340ab8db1040a4754876839d079a10d41978f9a808b00248da4033808a039c052809f00c234a46a08d3d16362c6428c8623000a00cc69b40618a32188c1ee80bd1f863d9c0dd8060817b0f7405e80c501c20332062c53f07ba14641d29121085e414a05ec51907ba024c3118f6903761bc411780bd1faa19c4068800520fe3f4c7d0845d071902f62a3851901d1027e04f80091a71027e042804501ce00247d78f630a7e027c00287011f321cdc3a891a680ff4bec69e4061813e067ca5e86fd02ca16ec1d4873d0d5243bc02680cb00fd01160738013008a018469e8f67004b0f742c281bb0a8e445c37e874d0049018628c85850a92146c31180bd0ba219c402d80052a56053c0308d2916b23d840d983d91ed610e488b859f071a1ccc3d6845f08c60cbc1d18262817b14642c280bd1a8a02fc97e80c70ea645641a590290189031e00f8655000a10d42b093271a6d02f62c283dd017a031c37e874d01da06ec2a38025831a00941c740ed8a323db47b58467071a03360028f60817b0f7428c801f0caa001444a84350ac2064c1ce929f1eda3d843988656808b011405dd2e71a790116022808580123eaa022c0a50062039c2c28045000219c4002952b029e00247cc81b323160f647b180611f6210e4042839d233a064c05e85bb053613f2042d04b071d018632a9393254e44fc2b0404581ce00247d980851ec6145c0dd8547235202ec8d5850920be03340c9873702ce01147cc403380c200ca074c6570b4a40ea073c01301cb036c7db40e388220fe205ed2c9017a496490040e18376146400883c7085e459a06dc0931c4d035e81f91c681ab3db44608e1281a705bc1ee851906a2028c558833c81a318149c9916d0be9033e2d2859f1fb1033665b8f63184e3ecc8dc93711f5d031619c93b1277e059c13d861d018a4782063c3dd0a321cf4063834b0679031e19c93b1277e161413d861d222e0316ab693a8818714fc3c840c19f724dd47b240a783761bcc38080a6817f16942d68d44817b4ec424993be8177151c0ce91aa816b02445ed40b3811654ca058c0911c3102be04c808d012635b2056c0931c2502ae21a801f1c6d02a61bf80db23e1029e8e383c71f9500460cf8010814b025c393409f83760f1a04ec51302de150434540898a2e553a042c5a50b5a3eca041cfc1197634f47b38081833a504a03fc2dd0bc501d6451807480fb40a439e8671252e478411781b320fe421c2bb407b896a142439b876522de416c19d91be80eb3abc2d58e9280e710ac196406b833e014a030c53f0872167c977405d86a22b9c8ba873307b21e143c4814e80b7151c33885851c1a4acc1ec81b3222e1bf43a681910a060e4a017c3a5005e1cdc3a89041065648ac75d843f08820ffc271879880a70e9429f8687086a16e48738643040a49c2002c0052265012e2a1851508ce477c3b2875308660ca42244045a76247048ce4041840a1a7a01ac20302a24182019c519074a14fc019842b085100c63958722804b0e74012402f8a7e0102013c16d23b900960c9919c802b0c5c8444013800a4b6a008c5412355002600290b8800f4b5c00c400180020016003801107f614040028003004a106420d841d068a006400d82790012004c01f805b004e07740c28571277e146c5718053061615ec3ff8807101a03bc3cf4013800a00440128419083a006c20d8007052e00440128013005e001420c841d0032006c13c800702fe0612009c02f0012001400880250832107400c8501003609e40728013009649d445881e3035900260028011004a106420e801b083600540048549004e00bc330803103ba078c9eb40318a920024013802f0cc2001400880250832107400c801b04f2106c00a8007054606b490193d6805f00948c58044804f001400880250832107400c8501003609e4072809b000e) (ReplayFast.packedGroup 6 0xc2022c519008a0674448404581d62ce482e90330f9240d428486a502aa05640c690e902d605a40dc82a7008a026c10f8b290e1a1c3c84c87190e4a2a5414a867d16c20ee45ad4045804e03a4050804480d714648199035001a43a488e8f9500563efa012c0130049017e8c38fa6804b0124056800d00a6009402f8074804b003407080a507ba01ac0cf80a3021a0094059406b801a038405283dd037645dca09806b0b76043421880251f4d017e056800d00a601ec19380f10326067c0868001019a04648ea88b1267a0e7402f80db01ca45c40b683530b0a0f649bc81ce81e30034066811901e2036c261933d22360af408d40f182da0d4c8a090f90dc20e7434e91050071039600680db0706061c27a816d118901ae1d2806b026a460469f407b809202b4029801300f50296998933280eb029403a407b801a038409183a7033a460403d80b39f4e16a47e8407ba2ee01ac302810d277e0d5c9684049802603940668053015a0124059800d00f6025e00084cb045a00c404b854f1f920a3c4c0407b8a32003459c905d0a1200b40788119008203cc69e8d4700f6350a079c51916724174819903502624cf40c9815502b6505a078cc2b186a01ec61840b381ca026c28c800d009a00ac6618cbf00f632ea026c51922b240a481990350a121d443568741037646ac1ee80f3067a1e1c8398689282255240cd8195009a133c273834f069a0b4c12c8b17162a1cb2034c0a100550126056800d0165010608c8519206640d428486ad037646ac8398193050200dc9e8805f009100b60b68353008228f2015c5191672417481990350a121d44352819d16c647641d3802b005a4fcc04f914102b205a41ed806901e2134c15886cd022504d60dd83dd297902860ce83a7005a02840ac4133917a411406b83ef079d014e0028052826314648ac90610e7a40a40b390a127aa06cc1a591f8825f145c28c8fb2825b150ca0c412985de2a62093c0251f850496467895f02b62462086c10d1f85048e66185a91975048633b85b0823704649f2911a8223181c2e6410f801a02c2073c3c92a85038607085ad01cd04362d485ad1fad03fe28c831481f314648d940af813202ba03dc54300f5023e2d6808e81ef004c261407b8b5201ea07ac5190df103ce1ee905a818b0f7406240ef8b5a16ac66a40ed8a2a14447f840e98dda32ea073c5ab2015029e2d680a681c33edc2d48fbe8167147c05940db985616a461a40d5833a32e2069c0931f6d03462a29550819f4c949e790ec819711dc2fb40c981321a5a063d0ed0942560a061c22524190306111864a817f196415040bd8a8e1d4a00ac29f0576005205ac06d265d02be0498e32813b02bc04e80ca816740747e4859d1f89012e25a804a8163463c2e240ada2f23b72054c79b077a0e5a024c1290091029e2d58c4e813f06740c7409d81220272047c5a1203a3d440068f0a811b4e6c3eb8e0880cf019c05f40899e063bfc76d916b17ed021e0488fbe810b024438e40839e4a0244703407d841e365202ec05d1c55012e2d2804a80e7145c15940678b5a033a030c5190111016e20b8270805f00bc048808b1ad500be70180871b210036030805b005e0034053406183e6016a02ec0871b69016e017805b000a3e7202dc02f00b600347e080131f6e3d9c0308cbb02de019c28c835123c63f1c02e807d073a1b840aa808f010e064c063803080cf00bc04240618a8e05bc9ae819d0dce464c93990630ea209140d9828101063f1a02dce29005f02640174045843e2c7c58e90a4805f024c017403391624cba017c0051c4600cc0b7802f01aa14641a88e130a8e1d4c022807d1c610116399807322b100ce0068e2a805f004c7134027813e389a007d0e502c50036002802f0166009c022954102da026c36e80eb006600fc0099547013202c42a3800904a614641a98061296e1cf434e90290c7224ec007800d252e47841ed82cf03961db40334045813202d2013c053016600bc0098045010a30ac7b38fb700b6009c7e1405b82da016c7e392651c51011636e86b9011a011428c8353015a151c3a980c3073a0e941d380a901a632f2054c16d0232475401c819300be41c48a0408d8026036a017c02f015202f404640a9813202360178053a36e3e72017c0d100661b740598001013603ac00986230102038407380e900c2024404680a900da22c40c98b29166e394c0178e5500a6032472b40a98e060304668408d815231ea030c519011a0182074c0e701c2002412940e781320382060c3a5018102a6054938101ad038604080d100661b740598001001203ac31180e11f562d845ae80e9197602a403680d711624e040c98fc3005e3f14714847700a6039c7e340e980123eac0008013004206741d380c100b63f1c714847d01cf052c238824512c5038606880810a8e02cc36e80330126035428c80c3073a0e9c63c80d782324dba06ac0091c49034e02d8cc0810302040568f6681a3004caa380e4816702bc05980cd815e032e6d980871c5103168ac905b0e7a10b41a040c3a34a10ac218904c804f0d4c01340c187aa06bc47940bf856e4e1204ec1f31ca102360ce820103f247ea030c5470f22142435386e90e6e1d440304033811a00cc97c809900650236046801300660274aa340bd812238e204ec033014a188c04e80330012)))) (q (q (ReplayFast.packedGroup 6 0x3c7c0208f26804f13bc16f866f0cda0f841f1823f1e42012c7934019803214c400b402585ee070c03b8f54803f007c0168cf1000e0c8c23e8a1d25ba270c44f80470086247440782f700ee070a00fc02d19e2001c19185770ae2462c0f092c303860ba417a801f27a200c4471847d143a04ac44f401f85d20c4467880b106460c94113847d143a270c4b1897d128a07c403e83dd1e45001e016802706460c94034800700a600b419180210006007c01f8057026e009401b824b00e60c8c23e8a1d101e258c0e5806305b61c143574037864201249a48454804b014c00f8057026e22c401292ff01b2013cac14025803e014c02b813706420c94099401f86460c9400f811901c600e200fc053064a007c01282ed0cea0482012c323064a01742b9401f86460c94ab680530642007c18d8317004a06b401b845500aa104c3d092b32819015600d8279003100de208855d21ba15ca012c323064a01ea00fc323064a55b400f92ff270200ea00fc323064a0fe42088413004a006a003c323064a015402d801f2236001c02a801f020e047402981092236016c3fb802d0642008401f83ef026e0c7c9a48919169a00dc01d80490546078c9974049809e02140438048806f0c8419283cf0a924ac449283030b1249dc151401f80b603ac0298321064a008400f83ef00ae130c07e862310c200dc01c83cf0a92157c08a892a803f016c029802d06420c8c192956d2176496401c801b023211542618025003e246202dc323064a01a202ac323064a01a4029805506460c9402b956d00b600ec03a857305da1e8400d801904f248c203ac323064a017620a83f880b70c8c192805701c501560758323064a008402d82eb020203ec3fb80370072248443082bd0822134c14f83f9007e01542b989250c6a47bc15c892a80ab0c841928569060618ea029c321064a015402e807507de06fc36e811901ae4f449f183cf01ee014caae8aff1ccd01d602a805d014a070c03b8074814b00b417493d1004d01d619183252ada070c96481dd00ea00dc00d837d21910156191832505ea016c02a92c900f7526c1fc405d86460c9402e806980f2442202ec323064a0174003d56d24b2001a02ec6dd0ade00b419283ef037e07043a4805d098601ec151804f00d101ee05f807a80d34d240428069014901769a4802d0212042c029805d22a20214052c5f5009101ae19284cb1cee01aa050ce77014101f603e8f2480930c8419185cd0091028e1908b4d08b22752050ccf111c604e41f9409d8642115204bc321064a49c49cc865b059a29da049c5cd058e172203ac321064601dc0ed801b0eee00ea016c02d062201d4043810f012e48d4a94810f0125025e04685f70bd2037c9829263030209cc05c809c8127042c36e408d86420c8c13d827d0c1e1834aac40878646021403485f708ee171c2ab408584f609f499f4075864611f40a5949f010a527c28b814b00ea37d4714800d0b4e39640158e1880eb0c8c23e91b308ce02344b1800d16cd00b6022832300ea043c8bb802d010e52940498fff1f8e08ec098408780ea043c0a5832308fa021404391b3011b0c84192846712c608f47138e23009638ca043c045005a01d40879177064639043eb8130810b0c8c122896308e211ac4ef402d80ea043c0a5832308fa021c4b1802d010a023423885da811b0c8c1928cf51c4e025c714402d811a024404c8cfb1cb200b470c408d81220c8c1928e4719fa399472b80f51c99021e0438323064a04bc04682451a921f5c71380979c4a0e7c719408d86460c947e38fb31fba351437c8fbc810f02640464085864628d4718407b86420c941e7868c80eb01d40584073804619c4a94807280eb1b7403a8323001a01ec036904500ae04dc1259529004601ce03983ef0ad254a419083250546046c05a822703c643748c19349079e158c088865e80f7003436e832500f6092c17382f10b2901ee00686dd06461b3c03d9529021501fe192811d0986041203dc3230d9e003436e83250b2a0bb401140758162003436e803380ea01ec0e192c900ee0774019407b86460bbc33b812914ea17e203ac325037e070426182a300e70474a36933c80d7252446b81511201017602e806984de09b499f405d85ce141415182bd2679014e03682bb009e485427d82a2809f09d4139933e809b013c9834045808a238c048804501263c9a022c05d00a602c4022800d015e0132029c05d00a6004c058800d010d017602980910a86004c06940538026014c2a18a8b1c95014e058800d0026393c0228e32809b02c40068fc8803f10d400f8b4c809311f45a68a1d13a101160878543012237fc00680c8806b00147f6402b8a8a00ac3c8823d05161a44385803525d901067908f2d1e4a0d4405e402d80e600ae2a28010804f021434d4025842e00ea008c009002246cc7d5801180a602b402480250b5e004c0168011001a025a008c02b0022010405d40118a32009c03f864d00220314093805c80571464022809b005646ac02680d4805734ec0158c62808b146459c905d0a121a9401380e9009a01a2016c00d008a025c0358193005a01b445880cc805b146459c905d0a121d4400680cd23aa00b41ce8c2b185204b461a406b8a322ce482e9033206a45040aa818d02b604c435e4045807e01145b5809b00d606742df406b80d6) (q (ReplayFast.packedGroup 5 0xc9e88015050200fc1028193016200340ac80170dc5006e01f8119003600cc18f80e700e2114c01c82230822106c456401b8086004c0148003007e3c1c16182050012064c08c80210136140423f8307006e4bfc57f825504ee09d40678435089a127400d803900a200042fb80b1001a011c0208a1d020225f443a88d31092265c26e82ab0017002c3d8401b8012064c1ce855d0a7a48b4033801a808f00348738460803702c400690e7003601160768f2e806f4c740028036808700fc16180f7023500fe00181192b06031c021908929e60c6c18b81ad01820a7c054803e8087001401d4041810628744f189af0716270a01fc4c3223500f6458841d23a9005e81a80171c0100ee87692872b0500de1e780308067000c8fe4031823200e40f291d4805f033c08c90ed061e0aec0034029823255dc125826f04d6560a008c0450021009e022809e801f01140074025808a4132011c0450d1d007e0228790803b0114819401b808a458a00cc0450721005e022818e8007000c0004007827e040a001c007002e000c00f803f0aee15c40f092c30bf2045c2f44017803e00fc001802d0cee19c400b80770032007415192dd00fe006a00ec32301be023413780ca8033000c3388677003e00fc016832500320c5c14f92dd0b2a006e19280310996028200cc019003a005c03b80030cee0a8c00d80c3023e483405b909704be00f200dc0030cee005c03b82a30032007403c83210646006c115802504be093456a80928037000c33b801700ee0a8c00c801d00f2001c01185750ce2007c058802d06420c8c192801b005200f497f82cb217e0dfc938809d004d00a6058832106460c94181825f0b9e009e5a68941137e0cfc1ee807c803704745ba806a8033005c03b8079000e008c2ba80030ce219dc0168321064a00642c281810a5e0a8c26183cf00360094013811d16ea39dc04b80a2804f0c9401e92d32462028c0838e76804b49fc91d401b823e4834397803c8033001c0118575000600b4593826d04f617dc2f4826d04e64c148aa802e802f001c011857500060c84191801b083e009400c801707022b54593849704da17da00dc007004615d4001867706420c949b3805500360a8c0c293090b1616141e74025800e008c2ba84a5083e0c7a011c0030cee007c01f81c303ba076c0128077003600ec2528598803f00b46788007208a0704036805900060c8c043824b004619c4019952c8007001c016832106460c940108003003e00fc036904511c611f40a58a1d1386258c407840300ca1abc8518759004e27c42b589e7061600a4791823f1e8100a6022803727424e6c3c98028806f) (ReplayFast.packedGroup 4 0x660b6800e802f449c1a140158b4600aa006c0ef0245002e05380da800f02440084005800e00f418f80c70016001488d82bb0235002e07b8005800e00f48ea800b063e031c00a8003023201bc9e984c1000a0f3c57f8009060e12ac1ce8029002e10d412f849f0bee019c29d80b1001a020c01180250089005e0148007007a4754005831f098200141e78aff0232005403780030012031c18384ab073a22c499280cf094a129c75682bb27a20134000853b0bee019c00b800d024a0184055801d003e1d3c8378ebb0111005e50e8e0112fa23f40c5891c802b001400391d5073a002c260810f010612ac00c874b208e00f418f83cf15fe00bc21a832f08c1002e004800b000e00f4063831e8017002c88d829b023204fc082400b821e446c14d82990232001c01e8021013601bc000831f054644ec534847f060e127412a80dd04e64c1450e89e311fa21d44698849132e134c15a800a800f004c003830f062606b400b829b27a20be4002924d06220c3c114803a800f046400a8007057a0a7c1e98031073a005408c8007057a0a7c08782810326020c00d84ab2aa500c601880150232000c8ff4031802a046400382bd053e043c14081932aa612ac31b84c10106006c1ce80390062108c2b081ac8037415c70040178986046a00ac1190036))) (q (ReplayFast.packedGroup 2 0x2e2a000c017001a00b40004013803a3962006c009010202c400b8011003a00840118739003e023c2d5800d033a07d400780352326059c02f926700260d2c91e80e08047004405880810042006c38840218132004200ec10f002d004600b801101010026004801701f203fc00b401b8dd21a44a1681f7004d) (q (ReplayFast.packedGroup 1 0x4c00a8c4d0006334a002c001003a45da000c0b1002e00440048019003a0024008808101620084000800b189e02545f4808b003e2f04348800501a2) (ReplayFast.packedGroup 0 0xa00440588009002e0204000801f000e0264007801b02da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38036 : (runProg 6 (evenMask 217) (s38036,get4 s38036 0) p38036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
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
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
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
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h67 h69 h75 h82 h83 h85 h89 h105 h110 h111 h114 h115 h117 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s38036 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4012,(R Z7781 u105 105),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u9 Z1273 9),Z4722,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u48 Z2038 48),(R Z6805 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R (R (R Z7320 u75 75) u83 83) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z403,Z4190,Z403,Z403⟩,⟨Z1466,Z5155,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R Z6934 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7424 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z660,Z4352,Z660,Z660⟩,⟨(R u32 Z1633 32),Z5848,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),(R Z7068 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,(R Z7541 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z1035,Z4536,Z1035,Z1035⟩,⟨Z1865,(R Z6717 u82 82),Z1865,Z1865⟩,⟨(R Z2865 u55 55),(R (R Z7203 u82 82) u85 85),(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3762,(R Z7659 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z247,Z4058,Z7835,Z247⟩,⟨Z1333,Z4797,Z1333,Z1333⟩,⟨(R u112 Z2074 112),(R Z6823 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3104,(R (R Z7342 u75 75) u85 85),Z3104,Z3104⟩⟩,⟨⟨(R u9 Z465 9),Z4234,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5269,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6963 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3359,Z7450,Z3359,Z3359⟩⟩,⟨⟨(R Z719 u110 110),Z4404,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6193,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R Z7096 u83 83) u89 89),Z2645,Z2645⟩,⟨Z3613,(R (R Z7578 u83 83) u89 89),Z3613,Z3613⟩⟩,⟨⟨Z1104,Z4582,Z1104,Z1104⟩,⟨Z1927,Z6739,Z1927,Z1927⟩,⟨(R u49 Z2902 49),(R (R Z7227 u85 85) u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3827,(R Z7692 u89 89),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z308,Z4090,Z308,Z308⟩,⟨Z1377,Z4945,Z1377,Z1377⟩,⟨Z2153,Z6853,Z2153,Z2153⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7363 u75 75) u105 105),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z4272,Z518,Z518⟩,⟨(R u96 Z1549 96),Z5406,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R Z6990 u89 89),Z2341,Z2341⟩,⟨Z3436,(R (R Z7498 u82 82) u83 83),Z3436,Z3436⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4444,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1791 u3 3) u33 33),Z6314,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u49 Z2688 49),(R Z7123 u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3649,(R Z7603 u83 83),Z3649,Z3649⟩⟩,⟨⟨(R u119 Z1194 119),Z4626,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1956,(R Z6757 u105 105),Z1956,Z1956⟩,⟨Z2984,(R Z7250 u105 105),Z2984,Z2984⟩,⟨Z3863,(R (R Z7712 u89 89) u105 105),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z354,Z4136,Z354,Z354⟩,⟨(R u32 Z1425 32),Z5040,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2192,(R Z6889 u85 85),Z2192,Z2192⟩,⟨(R Z3208 u110 110),(R Z7395 u75 75),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z612 u75 75),Z4314,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7039 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3489,(R (R Z7517 u82 82) u89 89),Z3489,Z3489⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4490,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1845,(R (R Z6507 u89 89) u105 105),Z1845,Z1845⟩,⟨(R (R Z2781 u114 114) u117 117),Z7161,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3688,(R (R Z7633 u85 85) u89 89),Z3688,Z3688⟩⟩,⟨⟨(R u96 Z1236 96),Z4674,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2001 u55 55),(R Z6776 u75 75),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3018,(R (R Z7294 u75 75) u83 83),Z3018,Z3018⟩,⟨Z3884,(R Z7734 u105 105),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4022,Z7794,Z160⟩,⟨Z1312,Z4741,Z1312,Z1312⟩,⟨(R u48 Z2045 48),(R Z6810 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3082,(R (R (R Z7325 u75 75) u83 83) u105 105),Z3082,Z3082⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4206,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1483,Z5174,Z1483,Z1483⟩,⟨(R u48 Z2253 48),(R (R Z6947 u82 82) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7429 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4366,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1639 32),(R Z5977 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z7074,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3557,(R (R Z7547 u82 82) u105 105),Z3557,Z3557⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4550,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨(R u119 Z2870 119),(R (R Z7208 u82 82) u105 105),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3767,(R (R Z7670 u85 85) u105 105),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z267,Z4066,Z267,Z267⟩,⟨(R (R Z1355 u82 82) u89 89),Z4860,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u9 Z2090 9),(R Z6831 u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3115,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3115,Z3115⟩⟩,⟨⟨Z475,Z4246,Z475,Z475⟩,⟨(R u32 Z1521 32),Z5321,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,(R (R Z6971 u85 85) u89 89),Z2292,Z2292⟩,⟨Z3384,Z7460,Z3384,Z3384⟩⟩,⟨⟨Z724,Z4414,Z724,Z724⟩,⟨Z1723,(R (R Z6249 u75 75) u89 89),Z1723,Z1723⟩,⟨(R Z2651 u50 50),(R (R Z7107 u85 85) u89 89),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3617,(R (R Z7582 u83 83) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1141,Z4594,Z1141,Z1141⟩,⟨Z1932,Z6743,Z1932,Z1932⟩,⟨(R u49 Z2910 49),(R Z7235 u85 85),(R u49 Z2910 49),(R u49 Z2910 49)⟩,⟨Z3831,(R Z7697 u89 89),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4100,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1385,Z4979,Z1385,Z1385⟩,⟨Z2162,(R Z6863 u105 105),Z2162,Z2162⟩,⟨Z3165,(R Z7369 u75 75),Z3165,Z3165⟩⟩,⟨⟨(R u9 Z525 9),Z4280,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1559 96),Z5440,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6999,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3452,(R (R Z7503 u82 82) u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4452,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6405 u83 83) u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2734,(R Z7130 u105 105),Z2734,Z2734⟩,⟨Z3660,(R Z7609 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R u32 Z1206 32),Z4638,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1963,Z6762,Z1963,Z1963⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7258 u105 105),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z3869,(R (R Z7717 u89 89) u105 105),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z378,Z4150,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5060,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z6899,Z2204,Z2204⟩,⟨(R Z3233 u55 55),(R (R Z7400 u82 82) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z617,Z4324,Z617,Z617⟩,⟨(R u96 Z1600 96),Z5759,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z7050,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3496,(R (R Z7524 u82 82) u105 105),Z3496,Z3496⟩⟩,⟨⟨Z990,Z4502,Z990,Z990⟩,⟨Z1850,(R Z6525 u89 89),Z1850,Z1850⟩,⟨(R u119 Z2821 119),(R (R Z7174 u75 75) u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3708,(R (R Z7638 u85 85) u89 89),Z3708,Z3708⟩⟩,⟨⟨(R u96 Z1244 96),Z4682,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,(R Z6786 u105 105),Z2007,Z2007⟩,⟨Z3025,(R Z7305 u75 75),Z3025,Z3025⟩,⟨Z3976,Z7747,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z4030,Z7809,Z184⟩,⟨Z1316,Z4749,Z1316,Z1316⟩,⟨(R u112 Z2058 112),(R Z6815 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,(R (R Z7331 u75 75) u83 83),Z3092,Z3092⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4216,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1487,Z5188,Z1487,Z1487⟩,⟨(R u48 Z2260 48),(R Z6951 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R Z7436 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z693,Z4382,Z693,Z693⟩,⟨(R u96 Z1644 96),Z6023,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2578 49),(R (R Z7083 u82 82) u85 85),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3566,(R Z7552 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4562,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6729,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2878,(R (R Z7216 u83 83) u89 89),Z2878,Z2878⟩,⟨Z3774,(R Z7676 u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,⟨Z1362,Z4885,Z1362,Z1362⟩,⟨(R u9 Z2102 9),(R Z6836 u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3126,(R (R Z7351 u75 75) u89 89),Z3126,Z3126⟩⟩,⟨⟨Z501,Z4256,Z501,Z501⟩,⟨(R u32 Z1531 32),Z5374,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2305,(R (R Z6975 u85 85) u105 105),Z2305,Z2305⟩,⟨Z3393,Z7477,Z3393,Z3393⟩⟩,⟨⟨Z747,Z4424,Z747,Z747⟩,⟨Z1749,(R Z6258 u75 75),Z1749,Z1749⟩,⟨Z2673,(R Z7113 u85 85),Z2673,Z2673⟩,⟨Z3632,(R Z7589 u83 83),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4602,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1942,(R Z6748 u75 75),Z1942,Z1942⟩,⟨Z2958,(R Z7240 u89 89),Z2958,Z2958⟩,⟨Z3852,(R Z7702 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z335,Z4114,Z335,Z335⟩,⟨(R (R Z1411 u75 75) u83 83),Z5014,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2182,Z6869,Z2182,Z2182⟩,⟨Z3182,(R (R Z7377 u75 75) u105 105),Z3182,Z3182⟩⟩,⟨⟨Z567,Z4290,Z567,Z567⟩,⟨Z1572,Z5492,Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R Z7017 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3458,(R (R Z7507 u82 82) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z894,Z4466,Z894,Z894⟩,⟨Z1821,(R (R Z6421 u83 83) u105 105),Z1821,Z1821⟩,⟨Z2754,Z7140,Z2754,Z2754⟩,⟨Z3668,(R (R Z7615 u83 83) u105 105),Z3668,Z3668⟩⟩,⟨⟨(R u32 Z1215 32),Z4652,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1972 u110 110),(R (R Z6767 u75 75) u85 85),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2999,(R Z7275 u105 105),Z2999,Z2999⟩,⟨Z3876,(R Z7722 u89 89),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z383,Z4164,Z383,Z383⟩,⟨(R u96 Z1446 96),Z5082,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,(R Z6906 u89 89),Z2209,Z2209⟩,⟨(R u119 Z3248 119),(R Z7408 u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u9 Z624 9),Z4334,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1604 96),Z5770,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z7055 u75 75) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3503,(R Z7531 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z995,Z4514,Z995,Z995⟩,⟨Z1854,Z6577,Z1854,Z1854⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7179 u75 75),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩,⟨Z3733,(R (R Z7645 u85 85) u105 105),Z3733,Z3733⟩⟩,⟨⟨Z1255,Z4692,Z1255,Z1255⟩,⟨(R u119 Z2015 119),(R (R Z6795 u82 82) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3044,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3044,Z3044⟩,⟨Z3988,Z7757,Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4046,(R Z7822 u105 105),(R (R Z189 u66 66) u67 67)⟩,⟨Z1327,Z4785,Z1327,Z1327⟩,⟨(R u112 Z2067 112),(R Z6819 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3099,(R (R (R Z7336 u75 75) u85 85) u105 105),Z3099,Z3099⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4226,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1502,Z5236,Z1502,Z1502⟩,⟨(R u112 Z2274 112),(R Z6957 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3339,(R Z7442 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z702,Z4396,Z702,Z702⟩,⟨(R u96 Z1649 96),(R Z6125 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2591 49),(R Z7089 u82 82),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3589,(R Z7564 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1099,Z4570,Z1099,Z1099⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6735 u83 83),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2892,(R Z7221 u83 83),Z2892,Z2892⟩,⟨Z3810,(R Z7688 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4082,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1373,Z4924,Z1373,Z1373⟩,⟨Z2144,Z6842,Z2144,Z2144⟩,⟨Z3147,(R (R Z7355 u75 75) u105 105),Z3147,Z3147⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4264,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5393,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z6984 u89 89),Z2314,Z2314⟩,⟨Z3399,(R (R Z7493 u82 82) u83 83),Z3399,Z3399⟩⟩,⟨⟨(R Z771 u75 75),Z4434,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1765,(R (R Z6268 u75 75) u105 105),Z1765,Z1765⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7119 u89 89),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3641,(R Z7595 u83 83),Z3641,Z3641⟩⟩,⟨⟨Z1159,Z4618,Z1159,Z1159⟩,⟨Z1950,(R Z6752 u85 85),Z1950,Z1950⟩,⟨(R Z2967 u50 50),(R Z7245 u89 89),(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3859,(R Z7706 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4126,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5029,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2187 u105 105) u110 110),Z6881,(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,⟨Z3193,(R (R Z7382 u75 75) u105 105),Z3193,Z3193⟩⟩,⟨⟨Z605,Z4298,Z605,Z605⟩,⟨(R u32 Z1576 32),Z5544,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z7028,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,(R (R Z7513 u82 82) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4478,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R (R Z6449 u85 85) u89 89),Z1834,Z1834⟩,⟨Z2774,Z7151,Z2774,Z2774⟩,⟨Z3680,(R Z7620 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u32 Z1221 32),Z4662,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,(R Z6771 u75 75),Z1977,Z1977⟩,⟨Z3009,Z7281,Z3009,Z3009⟩,⟨Z3880,(R Z7730 u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z392,Z4174,Z392,Z392⟩,⟨(R u96 Z1456 96),Z5149,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R (R Z2238 u75 75) u105 105) u111 111),(R (R Z6921 u75 75) u89 89),(R (R (R Z2238 u75 75) u105 105) u111 111),(R (R (R Z2238 u75 75) u105 105) u111 111)⟩,⟨(R Z3260 u111 111),(R (R Z7416 u83 83) u105 105),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u9 Z637 9),Z4344,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1608 96),Z5800,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R Z7060 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3515,(R Z7536 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z1008,Z4526,Z1008,Z1008⟩,⟨Z1859,Z6665,Z1859,Z1859⟩,⟨Z2840,(R Z7191 u89 89),Z2840,Z2840⟩,⟨Z3758,(R (R Z7653 u85 85) u105 105),Z3758,Z3758⟩⟩,⟨⟨(R u9 Z1264 9),Z4706,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R Z2025 u111 111),(R (R Z6799 u82 82) u105 105),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7315 u75 75) u82 82),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z3998,Z7773,Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4014,Z7782,Z141⟩,⟨(R Z1276 u17 17),Z4726,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u48 Z2039 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R (R (R Z7321 u75 75) u83 83) u89 89),Z3078,Z3078⟩⟩,⟨⟨Z404,Z4194,Z404,Z404⟩,⟨Z1471,Z5158,Z1471,Z1471⟩,⟨(R u48 Z2247 48),(R Z6935 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7425 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4354,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1634 32),Z5858,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2483 112),(R Z7069 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3525,(R Z7544 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4538,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1867,(R Z6718 u83 83),Z1867,Z1867⟩,⟨Z2866,(R (R Z7204 u82 82) u89 89),Z2866,Z2866⟩,⟨Z3763,(R (R Z7660 u85 85) u105 105),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z261,Z4060,Z7846,Z261⟩,⟨Z1349,Z4804,Z1349,Z1349⟩,⟨(R u112 Z2076 112),(R Z6827 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3105,(R (R Z7343 u75 75) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u9 Z469 9),Z4236,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5270,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R Z6965 u83 83),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3375,Z7452,Z3375,Z3375⟩⟩,⟨⟨(R Z720 u110 110),Z4406,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6205 u105 105),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2646,(R Z7099 u83 83),Z2646,Z2646⟩,⟨Z3614,(R (R Z7579 u83 83) u89 89),Z3614,Z3614⟩⟩,⟨⟨Z1105,Z4586,Z1105,Z1105⟩,⟨Z1929,Z6740,Z1929,Z1929⟩,⟨(R u49 Z2904 49),(R Z7228 u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3828,(R Z7694 u89 89),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z309,Z4094,Z309,Z309⟩,⟨Z1378,Z4946,Z1378,Z1378⟩,⟨Z2156,Z6854,Z2156,Z2156⟩,⟨Z3158,(R Z7364 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4274,Z519,Z519⟩,⟨(R u96 Z1556 96),Z5413,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R Z6991 u89 89),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,⟨Z3437,(R (R Z7499 u82 82) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4446,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1796,(R (R Z6357 u82 82) u89 89),Z1796,Z1796⟩,⟨(R u49 Z2698 49),(R Z7125 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3651,(R Z7604 u83 83),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4628,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1957,Z6758,Z1957,Z1957⟩,⟨Z2985,Z7251,Z2985,Z2985⟩,⟨Z3864,(R (R Z7713 u89 89) u105 105),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z374,Z4138,Z374,Z374⟩,⟨(R u32 Z1426 32),Z5043,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,(R Z6890 u89 89),Z2200,Z2200⟩,⟨(R Z3210 u110 110),(R Z7396 u75 75),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z613 u75 75),Z4316,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1581 32),Z5636,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z7040 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3491,(R (R Z7519 u82 82) u89 89),Z3491,Z3491⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4492,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1846,(R (R Z6508 u89 89) u105 105),Z1846,Z1846⟩,⟨(R (R Z2782 u114 114) u117 117),Z7164,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3703,(R (R Z7634 u85 85) u89 89),Z3703,Z3703⟩⟩,⟨⟨(R u96 Z1238 96),Z4676,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),(R Z6777 u75 75),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3019,(R (R Z7295 u75 75) u85 85),Z3019,Z3019⟩,⟨Z3885,Z7739,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4024,(R Z7802 u105 105),Z161⟩,⟨Z1313,Z4743,Z1313,Z1313⟩,⟨(R u48 Z2047 48),(R (R Z6811 u83 83) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3086,(R (R Z7326 u75 75) u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4210,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1484,Z5176,Z1484,Z1484⟩,⟨(R u48 Z2254 48),(R (R Z6948 u82 82) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3320,(R Z7433 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u32 Z1640 32),(R Z5979 u83 83),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2520 113),(R Z7075 u105 105),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3561,(R (R Z7549 u82 82) u105 105),Z3561,Z3561⟩⟩,⟨⟨Z1044,Z4554,Z1044,Z1044⟩,⟨Z1873,(R Z6724 u105 105),Z1873,Z1873⟩,⟨(R u119 Z2872 119),(R Z7209 u82 82),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z3769,(R (R Z7671 u85 85) u105 105),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4068,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4861,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u9 Z2093 9),(R (R Z6832 u89 89) u105 105),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3117,(R (R Z7347 u75 75) u89 89),Z3117,Z3117⟩⟩,⟨⟨Z478,Z4250,Z478,Z478⟩,⟨(R u32 Z1522 32),Z5330,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z6972 u85 85),Z2295,Z2295⟩,⟨Z3385,Z7467,Z3385,Z3385⟩⟩,⟨⟨Z735,Z4416,Z735,Z735⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6250 u75 75) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2652 u50 50),(R Z7109 u85 85),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3618,(R (R Z7585 u83 83) u89 89),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4596,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1933,Z6745,Z1933,Z1933⟩,⟨(R u49 Z2911 49),(R Z7236 u85 85),(R u49 Z2911 49),(R u49 Z2911 49)⟩,⟨Z3832,(R (R Z7698 u89 89) u105 105),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4102,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z4985,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2176,(R Z6866 u105 105),Z2176,Z2176⟩,⟨Z3179,(R (R Z7370 u75 75) u105 105),Z3179,Z3179⟩⟩,⟨⟨(R u9 Z528 9),Z4282,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1560 96),Z5441,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u105 105) u110 110),Z7000,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨Z3454,(R (R Z7504 u82 82) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1818,(R Z6409 u83 83),Z1818,Z1818⟩,⟨Z2748,Z7132,Z2748,Z2748⟩,⟨Z3661,(R Z7610 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u32 Z1209 32),Z4642,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1966,(R Z6764 u75 75),Z1966,Z1966⟩,⟨(R (R Z2994 u114 114) u121 121),Z7262,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z3873,(R Z7718 u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z379,Z4154,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5078,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6903 u82 82),Z2205,Z2205⟩,⟨Z3234,(R Z7403 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z618,Z4326,Z618,Z618⟩,⟨(R u96 Z1601 96),Z5761,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),Z7051,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3498,(R Z7525 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z991,Z4506,Z991,Z991⟩,⟨Z1851,(R Z6541 u105 105),Z1851,Z1851⟩,⟨(R u119 Z2822 119),(R (R Z7175 u75 75) u83 83),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3710,(R (R Z7640 u85 85) u89 89),Z3710,Z3710⟩⟩,⟨⟨(R u96 Z1245 96),Z4686,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2009 119),Z6787,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3031,(R Z7306 u75 75),Z3031,Z3031⟩,⟨Z3978,(R Z7752 u105 105),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z4034,(R Z7818 u105 105),Z186⟩,⟨Z1317,Z4752,Z1317,Z1317⟩,⟨(R u112 Z2061 112),(R Z6816 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,(R (R (R Z7332 u75 75) u85 85) u89 89),Z3093,Z3093⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4218,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1488,Z5225,Z1488,Z1488⟩,⟨(R u48 Z2261 48),(R (R Z6952 u82 82) u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3333,(R (R Z7437 u89 89) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z694,Z4386,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6035,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2579 49),(R (R Z7084 u82 82) u89 89),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3568,(R Z7555 u82 82),Z3568,Z3568⟩⟩,⟨⟨Z1095,Z4564,Z1095,Z1095⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6732 u75 75),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2879,(R Z7217 u83 83),Z2879,Z2879⟩,⟨Z3793,(R Z7679 u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z289,Z4076,Z289,Z289⟩,⟨Z1369,Z4899,Z1369,Z1369⟩,⟨(R Z2104 u33 33),(R Z6837 u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3134,(R (R Z7352 u75 75) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z504,Z4258,Z504,Z504⟩,⟨(R u32 Z1532 32),Z5376,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z6977 u85 85),Z2311,Z2311⟩,⟨Z3394,Z7482,Z3394,Z3394⟩⟩,⟨⟨Z748,Z4426,Z748,Z748⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z6265 u75 75) u105 105),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2674,(R Z7115 u85 85),Z2674,Z2674⟩,⟨Z3633,(R (R Z7590 u83 83) u105 105),Z3633,Z3633⟩⟩,⟨⟨Z1148,Z4606,Z1148,Z1148⟩,⟨Z1943,Z6749,Z1943,Z1943⟩,⟨Z2959,(R (R Z7241 u89 89) u105 105),Z2959,Z2959⟩,⟨Z3854,(R Z7703 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z336,Z4118,Z336,Z336⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5015,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R (R Z2183 u105 105) u110 110),Z6871,(R (R Z2183 u105 105) u110 110),(R (R Z2183 u105 105) u110 110)⟩,⟨Z3184,(R (R Z7378 u75 75) u105 105),Z3184,Z3184⟩⟩,⟨⟨Z588,Z4292,Z588,Z588⟩,⟨(R u32 Z1573 32),Z5506,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R Z7020 u105 105),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R (R Z7509 u82 82) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4470,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R (R Z6422 u83 83) u105 105),Z1822,Z1822⟩,⟨(R Z2756 u50 50),Z7143,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3670,(R (R Z7616 u83 83) u105 105),Z3670,Z3670⟩⟩,⟨⟨(R u32 Z1216 32),Z4654,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1974 u110 110),(R (R Z6768 u75 75) u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3002,(R Z7276 u105 105),Z3002,Z3002⟩,⟨Z3877,(R Z7724 u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z386,Z4166,Z386,Z386⟩,⟨(R u96 Z1450 96),Z5086,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2223,Z6912,Z2223,Z2223⟩,⟨Z3250,(R Z7410 u82 82),Z3250,Z3250⟩⟩,⟨⟨Z628,Z4336,Z628,Z628⟩,⟨(R u96 Z1605 96),Z5772,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z7056 u75 75) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3505,(R (R Z7532 u82 82) u105 105),Z3505,Z3505⟩⟩,⟨⟨Z999,Z4516,Z999,Z999⟩,⟨Z1856,Z6593,Z1856,Z1856⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R Z7181 u75 75) u105 105),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,⟨Z3735,(R Z7647 u85 85),Z3735,Z3735⟩⟩,⟨⟨(R u9 Z1257 9),Z4694,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2016,(R Z6796 u82 82),Z2016,Z2016⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7311 u75 75) u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z3990,Z7760,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4050,(R Z7830 u105 105),(R (R Z190 u66 66) u67 67)⟩,⟨Z1328,Z4789,Z1328,Z1328⟩,⟨(R u112 Z2070 112),(R Z6820 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3100,(R (R Z7338 u75 75) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨Z1508,Z5241,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z6958 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3351,(R Z7443 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z703,Z4398,Z703,Z703⟩,⟨(R u96 Z1652 96),(R Z6127 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,(R Z7090 u82 82),Z2628,Z2628⟩,⟨Z3591,(R Z7565 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z1100,Z4572,Z1100,Z1100⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6736 u85 85),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u49 Z2895 49),(R Z7224 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3813,(R Z7689 u89 89),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4084,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1374,Z4930,Z1374,Z1374⟩,⟨Z2145,Z6843,Z2145,Z2145⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7356 u75 75),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4266,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5395,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R (R Z6985 u89 89) u105 105),Z2315,Z2315⟩,⟨Z3432,(R (R (R Z7494 u82 82) u83 83) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z4436,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1770,(R Z6269 u75 75),Z1770,Z1770⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7120 u89 89),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3642,(R Z7596 u83 83),Z3642,Z3642⟩⟩,⟨⟨Z1160,Z4620,Z1160,Z1160⟩,⟨Z1951,(R Z6753 u89 89),Z1951,Z1951⟩,⟨(R Z2968 u50 50),(R Z7246 u89 89),(R Z2968 u50 50),(R Z2968 u50 50)⟩,⟨Z3860,(R Z7707 u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4128,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5032,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u110 110),Z6883,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3202,(R Z7386 u75 75),Z3202,Z3202⟩⟩,⟨⟨Z606,Z4302,Z606,Z606⟩,⟨(R u32 Z1577 32),Z5547,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z7029,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R (R Z7514 u82 82) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z941,Z4482,Z941,Z941⟩,⟨Z1837,(R Z6503 u89 89),Z1837,Z1837⟩,⟨Z2775,(R Z7156 u105 105),Z2775,Z2775⟩,⟨Z3683,(R Z7621 u83 83),Z3683,Z3683⟩⟩,⟨⟨(R u96 Z1229 96),Z4666,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1978,(R (R Z6772 u75 75) u105 105),Z1978,Z1978⟩,⟨Z3012,Z7284,Z3012,Z3012⟩,⟨Z3881,(R Z7731 u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z398,Z4178,Z398,Z398⟩,⟨(R u96 Z1457 96),Z5150,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2240 u75 75) u111 111),(R (R Z6925 u75 75) u105 105),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7421 u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z647,Z4346,Z647,Z647⟩,⟨Z1624,Z5819,Z1624,Z1624⟩,⟨(R u48 Z2459 48),(R (R Z7061 u75 75) u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3517,(R Z7537 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1014,Z4530,Z1014,Z1014⟩,⟨Z1860,Z6713,Z1860,Z1860⟩,⟨(R Z2861 u55 55),Z7192,(R Z2861 u55 55),(R Z2861 u55 55)⟩,⟨Z3759,(R Z7654 u85 85),Z3759,Z3759⟩⟩,⟨⟨(R u9 Z1266 9),Z4710,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2030,(R Z6800 u82 82),Z2030,Z2030⟩,⟨Z3052,(R (R Z7317 u75 75) u82 82),Z3052,Z3052⟩,⟨Z4002,Z7775,Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4016,Z7785,Z158⟩,⟨Z1307,Z4730,Z1307,Z1307⟩,⟨(R u48 Z2041 48),(R Z6808 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3080,(R (R Z7323 u75 75) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z405,Z4198,Z405,Z405⟩,⟨Z1475,Z5163,Z1475,Z1475⟩,⟨(R u48 Z2248 48),Z6941,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7426 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4358,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1636 32),Z5955,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7070 u85 85),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3536,(R Z7545 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4542,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1868,(R Z6719 u85 85),Z1868,Z1868⟩,⟨(R u119 Z2867 119),(R Z7205 u82 82),(R u119 Z2867 119),(R u119 Z2867 119)⟩,⟨Z3764,(R Z7662 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z262,Z4062,Z7852,Z262⟩,⟨Z1352,Z4816,Z1352,Z1352⟩,⟨Z2079,(R Z6829 u89 89),Z2079,Z2079⟩,⟨Z3108,(R (R Z7344 u75 75) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z471,Z4238,Z471,Z471⟩,⟨Z1519,Z5271,Z1519,Z1519⟩,⟨(R u112 Z2286 112),(R Z6966 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3378,Z7453,Z3378,Z3378⟩⟩,⟨⟨(R Z721 u110 110),Z4408,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6221,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R Z7100 u83 83) u105 105),Z2647,Z2647⟩,⟨Z3615,(R (R Z7580 u83 83) u89 89),Z3615,Z3615⟩⟩,⟨⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z1930,(R Z6741 u105 105),Z1930,Z1930⟩,⟨(R u49 Z2907 49),(R (R Z7231 u85 85) u105 105),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3829,(R Z7695 u89 89),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z310,Z4096,Z310,Z310⟩,⟨Z1380,Z4951,Z1380,Z1380⟩,⟨Z2158,Z6857,Z2158,Z2158⟩,⟨Z3163,(R Z7367 u75 75),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4276,Z522,Z522⟩,⟨(R u96 Z1557 96),Z5416,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R Z6994 u105 105),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,⟨Z3439,(R (R (R Z7501 u82 82) u85 85) u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4448,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6359 u82 82) u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u49 Z2699 49),(R Z7126 u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3654,(R (R Z7605 u83 83) u105 105),Z3654,Z3654⟩⟩,⟨⟨Z1201,Z4630,Z1201,Z1201⟩,⟨Z1960,Z6759,Z1960,Z1960⟩,⟨Z2988,Z7252,Z2988,Z2988⟩,⟨Z3866,(R (R Z7715 u89 89) u105 105),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z375,Z4142,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5052,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z6896,Z2201,Z2201⟩,⟨Z3211,(R Z7397 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z614 u75 75),Z4318,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1582 32),Z5666,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R Z7042 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3493,(R (R Z7520 u82 82) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4494,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1847,(R Z6509 u89 89),Z1847,Z1847⟩,⟨(R (R Z2783 u114 114) u117 117),Z7170,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3704,(R (R Z7635 u85 85) u89 89),Z3704,Z3704⟩⟩,⟨⟨(R u96 Z1241 96),Z4678,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,(R Z6778 u75 75),Z2004,Z2004⟩,⟨Z3020,(R (R Z7296 u75 75) u89 89),Z3020,Z3020⟩,⟨Z3886,Z7740,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4026,Z7803,(R (R Z164 u2 2) u3 3)⟩,⟨Z1314,Z4744,Z1314,Z1314⟩,⟨(R u48 Z2048 48),(R Z6812 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3087,(R (R Z7329 u75 75) u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4212,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1485,Z5179,Z1485,Z1485⟩,⟨(R u48 Z2255 48),(R Z6949 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3322,(R Z7434 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z676,Z4374,Z676,Z676⟩,⟨(R u32 Z1642 32),(R Z5987 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z7081,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,⟨Z3563,(R (R Z7550 u82 82) u105 105),Z3563,Z3563⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4556,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1879,Z6725,Z1879,Z1879⟩,⟨(R u119 Z2873 119),(R Z7210 u82 82),(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z3771,(R (R Z7672 u85 85) u105 105),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4070,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1358 u82 82) u89 89),Z4862,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u9 Z2096 9),(R Z6833 u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3121,(R (R Z7348 u75 75) u89 89),Z3121,Z3121⟩⟩,⟨⟨Z497,Z4252,Z497,Z497⟩,⟨(R u32 Z1523 32),Z5333,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R Z6973 u85 85),Z2300,Z2300⟩,⟨Z3388,(R Z7471 u105 105),Z3388,Z3388⟩⟩,⟨⟨Z745,Z4418,Z745,Z745⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6252 u75 75) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2671,(R Z7110 u85 85),Z2671,Z2671⟩,⟨Z3619,(R (R Z7586 u83 83) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4598,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1934,Z6746,Z1934,Z1934⟩,⟨(R u49 Z2913 49),(R Z7238 u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3843,(R Z7699 u89 89),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4106,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1408 u83 83) u89 89),Z4996,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2177,(R Z6867 u105 105),Z2177,Z2177⟩,⟨Z3180,(R Z7375 u75 75),Z3180,Z3180⟩⟩,⟨⟨Z531,Z4286,Z531,Z531⟩,⟨(R u96 Z1561 96),Z5464,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z7004,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R (R (R Z7505 u82 82) u85 85) u105 105),Z3455,Z3455⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1819,(R Z6413 u83 83),Z1819,Z1819⟩,⟨Z2749,Z7135,Z2749,Z2749⟩,⟨Z3663,(R Z7611 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R u32 Z1210 32),Z4646,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1969,(R (R Z6765 u75 75) u82 82),Z1969,Z1969⟩,⟨(R (R Z2996 u114 114) u121 121),Z7263,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z3874,(R Z7720 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z380,Z4158,Z380,Z380⟩,⟨(R u96 Z1444 96),Z5080,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,(R Z6904 u83 83),Z2206,Z2206⟩,⟨(R Z3235 u55 55),(R (R Z7404 u82 82) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z621,Z4330,Z621,Z621⟩,⟨(R u96 Z1602 96),Z5764,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7053 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3500,(R Z7526 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z992,Z4510,Z992,Z992⟩,⟨Z1852,(R Z6543 u105 105),Z1852,Z1852⟩,⟨(R u119 Z2823 119),(R (R Z7177 u75 75) u89 89),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3713,(R (R Z7641 u85 85) u89 89),Z3713,Z3713⟩⟩,⟨⟨(R u96 Z1247 96),Z4688,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,(R (R Z6793 u82 82) u83 83),Z2010,Z2010⟩,⟨Z3032,(R (R (R Z7307 u75 75) u82 82) u83 83),Z3032,Z3032⟩,⟨Z3982,(R Z7753 u105 105),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z4038,(R Z7820 u105 105),Z187⟩,⟨Z1324,Z4758,Z1324,Z1324⟩,⟨(R u112 Z2064 112),(R Z6817 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3094,(R (R Z7334 u75 75) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4220,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1489,Z5228,Z1489,Z1489⟩,⟨(R u112 Z2269 112),(R Z6954 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3335,(R Z7439 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z695,Z4390,Z695,Z695⟩,⟨(R u96 Z1647 96),(R Z6057 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2589 49),(R Z7085 u82 82),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3572,(R Z7558 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z1096,Z4566,Z1096,Z1096⟩,⟨Z1899,Z6733,Z1899,Z1899⟩,⟨Z2882,(R Z7219 u83 83),Z2882,Z2882⟩,⟨Z3794,(R Z7681 u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,⟨Z1371,Z4911,Z1371,Z1371⟩,⟨Z2136,(R Z6838 u89 89),Z2136,Z2136⟩,⟨Z3135,(R Z7353 u75 75),Z3135,Z3135⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4260,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),Z5378,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z6981 u85 85),Z2312,Z2312⟩,⟨Z3395,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z749,Z4430,Z749,Z749⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z6266 u75 75) u105 105),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7117 u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3635,(R Z7591 u83 83),Z3635,Z3635⟩⟩,⟨⟨Z1149,Z4610,Z1149,Z1149⟩,⟨Z1946,(R Z6750 u82 82),Z1946,Z1946⟩,⟨Z2962,(R Z7242 u89 89),Z2962,Z2962⟩,⟨Z3855,(R Z7704 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z346,Z4120,Z346,Z346⟩,⟨Z1413,Z5017,Z1413,Z1413⟩,⟨(R (R Z2184 u105 105) u110 110),Z6872,(R (R Z2184 u105 105) u110 110),(R (R Z2184 u105 105) u110 110)⟩,⟨Z3189,(R (R Z7380 u75 75) u105 105),Z3189,Z3189⟩⟩,⟨⟨Z590,Z4294,Z590,Z590⟩,⟨(R u32 Z1574 32),Z5525,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R Z7021 u105 105),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R (R Z7510 u82 82) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4474,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,(R (R Z6424 u83 83) u105 105),Z1828,Z1828⟩,⟨(R Z2757 u50 50),(R Z7145 u105 105),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3672,(R (R Z7617 u83 83) u105 105),Z3672,Z3672⟩⟩,⟨⟨(R u32 Z1218 32),Z4656,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1975 u110 110),(R Z6769 u75 75),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3005,(R Z7277 u105 105),Z3005,Z3005⟩,⟨Z3878,(R Z7725 u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z389,Z4168,Z389,Z389⟩,⟨(R u96 Z1451 96),Z5116,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2236 u105 105) u111 111),Z6914,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R u119 Z3252 119),(R (R Z7412 u83 83) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u9 Z630 9),Z4338,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1606 96),Z5775,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3506,(R Z7533 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z1001,Z4518,Z1001,Z1001⟩,⟨Z1857,(R Z6629 u105 105),Z1857,Z1857⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7185 u75 75),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩,⟨Z3741,(R Z7649 u85 85),Z3741,Z3741⟩⟩,⟨⟨Z1258,Z4698,Z1258,Z1258⟩,⟨(R u119 Z2019 119),(R Z6797 u82 82),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7313 u75 75) u82 82) u105 105),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z3994,Z7762,Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4054,(R Z7831 u105 105),(R (R Z191 u66 66) u67 67)⟩,⟨Z1329,Z4791,Z1329,Z1329⟩,⟨(R u112 Z2071 112),(R Z6821 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3101,(R (R Z7340 u75 75) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u9 Z462 9),Z4230,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5242,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3352,Z7445,Z3352,Z3352⟩⟩,⟨⟨Z705,Z4400,Z705,Z705⟩,⟨(R u96 Z1654 96),(R Z6189 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2633,(R Z7092 u82 82),Z2633,Z2633⟩,⟨Z3595,(R Z7566 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z1101,Z4574,Z1101,Z1101⟩,⟨Z1924,(R Z6737 u89 89),Z1924,Z1924⟩,⟨(R u49 Z2898 49),(R Z7225 u83 83),(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3823,(R (R Z7690 u89 89) u105 105),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4086,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1375,Z4938,Z1375,Z1375⟩,⟨Z2146,Z6850,Z2146,Z2146⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7359 u75 75),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u9 Z513 9),Z4268,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1547 96),Z5401,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,(R Z6987 u89 89),Z2318,Z2318⟩,⟨Z3433,(R (R Z7495 u82 82) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4438,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨(R (R Z1788 u3 3) u33 33),(R Z6285 u75 75),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R Z2680 u114 114),(R (R Z7121 u89 89) u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3644,(R (R Z7598 u83 83) u105 105),Z3644,Z3644⟩⟩,⟨⟨(R Z1173 u55 55),Z4622,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1953,Z6754,Z1953,Z1953⟩,⟨(R Z2970 u50 50),(R Z7247 u89 89),(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3861,(R Z7710 u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4130,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),Z5036,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6887 u82 82),Z2189,Z2189⟩,⟨(R Z3205 u110 110),(R Z7390 u75 75),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z607,Z4306,Z607,Z607⟩,⟨(R u32 Z1578 32),Z5582,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),Z7030,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z943,Z4486,Z943,Z943⟩,⟨Z1843,(R (R Z6505 u89 89) u105 105),Z1843,Z1843⟩,⟨Z2776,(R Z7157 u105 105),Z2776,Z2776⟩,⟨Z3684,(R Z7630 u83 83),Z3684,Z3684⟩⟩,⟨⟨(R u96 Z1232 96),Z4670,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R Z6773 u75 75),Z1990,Z1990⟩,⟨Z3015,Z7290,Z3015,Z3015⟩,⟨Z3882,(R Z7732 u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z400,Z4182,Z400,Z400⟩,⟨(R u96 Z1458 96),Z5151,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R Z2241 u75 75) u105 105) u111 111),(R Z6930 u75 75),(R (R (R Z2241 u75 75) u105 105) u111 111),(R (R (R Z2241 u75 75) u105 105) u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7422 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z648,Z4348,Z648,Z648⟩,⟨(R u32 Z1629 32),Z5833,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2460 48),(R Z7066 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3519,(R (R Z7539 u82 82) u105 105),Z3519,Z3519⟩⟩,⟨⟨Z1015,Z4532,Z1015,Z1015⟩,⟨Z1863,Z6714,Z1863,Z1863⟩,⟨(R Z2862 u55 55),Z7199,(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3760,(R Z7655 u85 85),Z3760,Z3760⟩⟩,⟨⟨Z1267,Z4714,Z1267,Z1267⟩,⟨(R u48 Z2032 48),(R Z6803 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3054,(R (R Z7318 u75 75) u82 82),Z3054,Z3054⟩,⟨Z4006,(R Z7776 u105 105),Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4018,Z7789,Z159⟩,⟨Z1309,Z4733,Z1309,Z1309⟩,⟨(R u48 Z2044 48),(R Z6809 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3081,(R (R Z7324 u75 75) u83 83),Z3081,Z3081⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4202,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1477,Z5168,Z1477,Z1477⟩,⟨(R u48 Z2249 48),Z6945,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7427 u85 85) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4362,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1638 32),Z5963,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2499 49),(R Z7071 u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3540,(R (R Z7546 u82 82) u105 105),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4546,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1870,(R Z6720 u89 89),Z1870,Z1870⟩,⟨(R u119 Z2869 119),(R Z7206 u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3765,(R Z7666 u85 85),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z263,Z4064,Z263,Z263⟩,⟨(R (R Z1354 u82 82) u89 89),Z4819,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2084,(R Z6830 u89 89),Z2084,Z2084⟩,⟨Z3109,(R (R Z7345 u75 75) u89 89),Z3109,Z3109⟩⟩,⟨⟨Z472,Z4242,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5273,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6969 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3380,(R Z7454 u105 105),Z3380,Z3380⟩⟩,⟨⟨(R Z723 u110 110),Z4410,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1712,Z6225,Z1712,Z1712⟩,⟨Z2648,(R Z7101 u83 83),Z2648,Z2648⟩,⟨Z3616,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3616,Z3616⟩⟩,⟨⟨Z1137,Z4590,Z1137,Z1137⟩,⟨Z1931,Z6742,Z1931,Z1931⟩,⟨(R u49 Z2908 49),(R Z7233 u85 85),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3830,(R Z7696 u89 89),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z320,Z4098,Z320,Z320⟩,⟨Z1383,Z4972,Z1383,Z1383⟩,⟨Z2159,Z6858,Z2159,Z2159⟩,⟨Z3164,(R Z7368 u75 75),Z3164,Z3164⟩⟩,⟨⟨(R u9 Z524 9),Z4278,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1558 96),Z5436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),Z6996,(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,⟨Z3451,(R (R Z7502 u82 82) u85 85),Z3451,Z3451⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4450,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6393 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u49 Z2700 49),(R Z7127 u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3656,(R Z7607 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R u32 Z1203 32),Z4634,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1962,Z6761,Z1962,Z1962⟩,⟨Z2991,Z7254,Z2991,Z2991⟩,⟨Z3868,(R (R Z7716 u89 89) u105 105),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z377,Z4146,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5055,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z6898,Z2203,Z2203⟩,⟨Z3223,(R (R Z7399 u82 82) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R Z616 u75 75),Z4322,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),Z5757,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7047,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3495,(R (R Z7521 u82 82) u89 89),Z3495,Z3495⟩⟩,⟨⟨Z989,Z4498,Z989,Z989⟩,⟨Z1848,(R Z6511 u89 89),Z1848,Z1848⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7173 u75 75),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3707,(R (R (R Z7636 u85 85) u89 89) u105 105),Z3707,Z3707⟩⟩,⟨⟨(R u96 Z1242 96),Z4680,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),(R Z6780 u83 83),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z3023,(R (R Z7300 u75 75) u105 105),Z3023,Z3023⟩,⟨Z3974,(R Z7741 u105 105),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4028,Z7806,(R (R Z165 u2 2) u3 3)⟩,⟨Z1315,Z4745,Z1315,Z1315⟩,⟨(R u48 Z2050 48),(R Z6813 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3088,(R (R Z7330 u75 75) u83 83),Z3088,Z3088⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4214,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1486,Z5181,Z1486,Z1486⟩,⟨(R u48 Z2259 48),(R Z6950 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3326,(R Z7435 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z692,Z4378,Z692,Z692⟩,⟨(R u96 Z1643 96),Z6005,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 Z2577 49),(R (R Z7082 u82 82) u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,(R (R Z7551 u82 82) u105 105),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4558,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6726,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 Z2876 119),(R Z7212 u82 82),(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z3773,(R Z7673 u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,⟨Z1360,Z4864,Z1360,Z1360⟩,⟨(R u9 Z2099 9),(R Z6834 u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3125,(R (R Z7350 u75 75) u89 89),Z3125,Z3125⟩⟩,⟨⟨Z498,Z4254,Z498,Z498⟩,⟨(R u32 Z1530 32),Z5346,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z6974 u85 85),Z2304,Z2304⟩,⟨Z3392,(R Z7473 u105 105),Z3392,Z3392⟩⟩,⟨⟨Z746,Z4422,Z746,Z746⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6255 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2672,(R Z7112 u85 85),Z2672,Z2672⟩,⟨Z3620,(R Z7588 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4600,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1937,Z6747,Z1937,Z1937⟩,⟨Z2946,(R Z7239 u89 89),Z2946,Z2946⟩,⟨Z3847,(R Z7700 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z334,Z4110,Z334,Z334⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5013,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨Z2178,(R Z6868 u105 105),Z2178,Z2178⟩,⟨Z3181,(R Z7376 u75 75),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4288,Z565,Z565⟩,⟨Z1570,Z5491,Z1570,Z1570⟩,⟨(R u48 Z2350 48),Z7011,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R (R Z7506 u82 82) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1820,(R Z6415 u83 83),Z1820,Z1820⟩,⟨Z2750,Z7137,Z2750,Z2750⟩,⟨Z3665,(R (R Z7612 u83 83) u105 105),Z3665,Z3665⟩⟩,⟨⟨(R u32 Z1212 32),Z4650,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1971 u110 110),(R (R Z6766 u75 75) u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7273 u105 105),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z3875,(R Z7721 u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z382,Z4162,Z382,Z382⟩,⟨(R u96 Z1445 96),Z5081,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,(R Z6905 u85 85),Z2208,Z2208⟩,⟨(R Z3236 u55 55),(R Z7406 u82 82),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z622,Z4332,Z622,Z622⟩,⟨(R u96 Z1603 96),Z5768,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z7054 u75 75) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3501,(R Z7528 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z993,Z4512,Z993,Z993⟩,⟨Z1853,Z6557,Z1853,Z1853⟩,⟨(R u119 Z2833 119),(R Z7178 u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3715,(R Z7643 u85 85),Z3715,Z3715⟩⟩,⟨⟨Z1250,Z4690,Z1250,Z1250⟩,⟨(R u119 Z2013 119),(R (R Z6794 u82 82) u85 85),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3035,(R (R (R Z7308 u75 75) u82 82) u85 85),Z3035,Z3035⟩,⟨Z3986,Z7754,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4042,(R Z7821 u105 105),(R (R Z188 u66 66) u67 67)⟩,⟨Z1325,Z4774,Z1325,Z1325⟩,⟨(R u112 Z2065 112),(R (R Z6818 u85 85) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3098,(R (R Z7335 u75 75) u85 85),Z3098,Z3098⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4222,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R u112 Z2273 112),(R Z6956 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3337,(R Z7441 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z697,Z4394,Z697,Z697⟩,⟨(R u96 Z1648 96),(R Z6059 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2590 49),(R Z7086 u82 82),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,(R Z7560 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z1098,Z4568,Z1098,Z1098⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6734 u82 82),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2885,(R (R Z7220 u83 83) u105 105),Z2885,Z2885⟩,⟨Z3799,(R Z7685 u85 85),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4080,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1372,Z4914,Z1372,Z1372⟩,⟨Z2141,(R Z6841 u105 105),Z2141,Z2141⟩,⟨Z3141,(R Z7354 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4262,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),Z5380,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z6983 u89 89),Z2313,Z2313⟩,⟨Z3397,(R (R Z7491 u82 82) u83 83),Z3397,Z3397⟩⟩,⟨⟨Z764,Z4432,Z764,Z764⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z6267 u75 75) u105 105),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7118 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3639,(R Z7594 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z1151,Z4614,Z1151,Z1151⟩,⟨Z1948,(R Z6751 u83 83),Z1948,Z1948⟩,⟨Z2965,(R Z7243 u89 89),Z2965,Z2965⟩,⟨Z3858,(R (R Z7705 u89 89) u105 105),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4122,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1414 32),Z5019,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2185 u105 105) u110 110),Z6876,(R (R Z2185 u105 105) u110 110),(R (R Z2185 u105 105) u110 110)⟩,⟨Z3191,(R (R Z7381 u75 75) u105 105),Z3191,Z3191⟩⟩,⟨⟨Z591,Z4296,Z591,Z591⟩,⟨(R u32 Z1575 32),Z5543,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z7025,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R (R Z7511 u82 82) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4476,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1831,(R Z6425 u83 83),Z1831,Z1831⟩,⟨(R Z2759 u50 50),Z7147,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3675,(R Z7618 u83 83),Z3675,Z3675⟩⟩,⟨⟨(R u32 Z1219 32),Z4658,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1976 u110 110),(R Z6770 u75 75),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3006,Z7280,Z3006,Z3006⟩,⟨Z3879,(R Z7726 u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z391,Z4172,Z391,Z391⟩,⟨(R u96 Z1452 96),Z5122,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R (R Z2237 u75 75) u105 105) u111 111),Z6915,(R (R (R Z2237 u75 75) u105 105) u111 111),(R (R (R Z2237 u75 75) u105 105) u111 111)⟩,⟨(R u119 Z3255 119),(R Z7415 u83 83),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z634,Z4342,Z634,Z634⟩,⟨(R u96 Z1607 96),Z5784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R Z7059 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3510,(R Z7534 u82 82),Z3510,Z3510⟩⟩,⟨⟨Z1005,Z4522,Z1005,Z1005⟩,⟨Z1858,(R Z6641 u105 105),Z1858,Z1858⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7186 u75 75),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩,⟨Z3756,(R Z7651 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R u9 Z1260 9),Z4702,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u119 Z2022 119),(R Z6798 u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7314 u75 75) u82 82),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z3996,(R Z7769 u105 105),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z4056,(R Z7832 u105 105),(R Z193 u66 66)⟩,⟨Z1330,Z4793,Z1330,Z1330⟩,⟨(R u112 Z2073 112),(R (R Z6822 u85 85) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3103,(R (R Z7341 u75 75) u85 85),Z3103,Z3103⟩⟩,⟨⟨(R u9 Z463 9),Z4232,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5248,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6961 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3357,(R Z7446 u105 105),Z3357,Z3357⟩⟩,⟨⟨Z714,Z4402,Z714,Z714⟩,⟨(R u96 Z1658 96),(R Z6191 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2637,(R Z7093 u82 82),Z2637,Z2637⟩,⟨Z3596,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3596,Z3596⟩⟩,⟨⟨Z1102,Z4578,Z1102,Z1102⟩,⟨Z1925,Z6738,Z1925,Z1925⟩,⟨(R u49 Z2901 49),(R Z7226 u83 83),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3826,(R Z7691 u89 89),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,⟨Z1376,Z4944,Z1376,Z1376⟩,⟨Z2150,Z6851,Z2150,Z2150⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7360 u75 75),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u9 Z516 9),Z4270,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1548 96),Z5404,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2319,(R Z6989 u89 89),Z2319,Z2319⟩,⟨Z3434,(R (R Z7496 u82 82) u83 83),Z3434,Z3434⟩⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4442,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z6298 u83 83),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u49 Z2687 49),(R Z7122 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3647,(R Z7599 u83 83),Z3647,Z3647⟩⟩,⟨⟨(R u119 Z1184 119),Z4624,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1954,Z6755,Z1954,Z1954⟩,⟨(R Z2971 u50 50),Z7248,(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3862,(R Z7711 u89 89),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z353,Z4134,Z353,Z353⟩,⟨(R u32 Z1424 32),Z5038,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2191,(R Z6888 u83 83),Z2191,Z2191⟩,⟨(R Z3207 u110 110),(R Z7391 u75 75),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z611,Z4310,Z611,Z611⟩,⟨(R u32 Z1579 32),Z5592,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z7037 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,(R (R Z7516 u82 82) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z945,Z4488,Z945,Z945⟩,⟨Z1844,(R (R Z6506 u89 89) u105 105),Z1844,Z1844⟩,⟨Z2780,Z7158,Z2780,Z2780⟩,⟨Z3686,(R Z7632 u83 83),Z3686,Z3686⟩⟩,⟨⟨(R u96 Z1235 96),Z4672,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,(R Z6774 u75 75),Z1992,Z1992⟩,⟨Z3016,Z7291,Z3016,Z3016⟩,⟨Z3883,Z7733,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z401,Z4186,Z401,Z401⟩,⟨Z1463,Z5153,Z1463,Z1463⟩,⟨Z2242,(R Z6932 u82 82),Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7423 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z654,Z4350,Z654,Z654⟩,⟨(R u32 Z1632 32),Z5839,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R Z7067 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R Z7540 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z1034,Z4534,Z1034,Z1034⟩,⟨Z1864,(R Z6715 u75 75),Z1864,Z1864⟩,⟨(R Z2864 u55 55),(R (R Z7202 u82 82) u83 83),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3761,(R Z7657 u85 85),Z3761,Z3761⟩⟩,⟨⟨(R u9 Z1270 9),Z4718,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u48 Z2035 48),(R Z6804 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R (R Z7319 u75 75) u82 82),Z3075,Z3075⟩,⟨Z4010,(R Z7780 u105 105),Z4010,Z4010⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38036 ok38036)
